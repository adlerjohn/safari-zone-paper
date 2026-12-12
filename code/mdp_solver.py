"""Exact solver for the full-observation Safari Zone MDP.

The full-observation MDP assumes the player can see the hidden bait/rock
counters.  A real player cannot (the game only shows "eating" / "angry" /
"watching carefully" messages), so the optimum computed here is a rigorous
*upper bound* on the value of any realizable strategy (an information
relaxation: giving a decision maker strictly more information can never
decrease the optimal value).

State (at the start of a turn, before the AI's flee roll):
    b      balls remaining (1..N)
    F      current catch factor
    kind   'none' | 'bait' | 'rock'  (which counter is active)
    v      counter value 1..5 ('none' has v = 0)

Turn dynamics (verified against pret/pokefirered; see exact_model.py):
    1. flee check is rolled with the mode implied by `kind`;
    2. the player acts (ball / bait / rock);
    3. if the flee check succeeded the Pokémon leaves, otherwise the active
       counter is decremented; a rock counter hitting zero RESETS the catch
       factor to the species' base value.

A caught Pokémon ends the game with reward 1; fleeing or running out of balls
ends it with reward 0.

Within a ball level, bait/rock actions form cycles (e.g. alternating
bait/rock), so plain backward induction does not apply; we use policy
iteration with exact rational linear solves, which terminates at the unique
optimal fixed point (every action leaks at least 5% flee probability per
turn, so the within-level operator is a contraction and cycling policies are
strictly suboptimal).
"""
from __future__ import annotations

from fractions import Fraction
from typing import NamedTuple

from exact_model import (
    ANGRY, EATING, WATCHING, ROLL_DIST,
    catch_factor_after_bait, catch_factor_after_rock, catch_factor_init,
    catch_prob, counter_after_throw, escape_factor_init, flee_prob,
    reachable_factors,
)


class S(NamedTuple):
    F: int
    kind: str  # 'none' | 'bait' | 'rock'
    v: int     # counter value (0 iff kind == 'none')


MODE_OF_KIND = {"none": WATCHING, "bait": EATING, "rock": ANGRY}
ACTIONS = ("ball", "bait", "rock")


def enumerate_states(catch_rate: int) -> list[S]:
    states = []
    for F in reachable_factors(catch_rate):
        states.append(S(F, "none", 0))
        for v in range(1, 6):
            states.append(S(F, "bait", v))
            states.append(S(F, "rock", v))
    return states


class FullObsMDP:
    def __init__(self, catch_rate: int, flee_rate: int, n_balls: int = 30):
        self.base_f = catch_factor_init(catch_rate)
        self.esc = escape_factor_init(flee_rate)
        self.n_balls = n_balls
        self.states = enumerate_states(catch_rate)
        self.catch = {F: catch_prob(F) for F in reachable_factors(catch_rate)}
        self.flee = {m: flee_prob(self.esc, m) for m in (WATCHING, EATING, ANGRY)}
        # V[b][state] -> Fraction ; policy[b][state] -> action
        self.V: list[dict[S, Fraction]] = [dict() for _ in range(n_balls + 1)]
        self.policy: list[dict[S, str]] = [dict() for _ in range(n_balls + 1)]
        for s in self.states:
            self.V[0][s] = Fraction(0)

    # -- dynamics ----------------------------------------------------------
    def next_after_survival(self, s: S) -> S:
        """End-of-turn counter decrement (HandleAction_WatchesCarefully)."""
        if s.kind == "rock":
            if s.v == 1:
                return S(self.base_f, "none", 0)  # anger expiry resets F
            return S(s.F, "rock", s.v - 1)
        if s.kind == "bait":
            if s.v == 1:
                return S(s.F, "none", 0)
            return S(s.F, "bait", s.v - 1)
        return s

    def throw_outcomes(self, s: S, action: str) -> list[tuple[Fraction, S]]:
        """Successor distribution WITHIN the level for bait/rock throws.

        Includes the end-of-turn decrement (roll r leaves counter
        min(cur + r, 6) - 1 for the start of the next turn).
        """
        if action == "bait":
            cur = s.v if s.kind == "bait" else 0
            F2 = catch_factor_after_bait(s.F)
            return [(p, S(F2, "bait", counter_after_throw(cur, r) - 1))
                    for r, p in ROLL_DIST.items()]
        cur = s.v if s.kind == "rock" else 0
        F2 = catch_factor_after_rock(s.F)
        return [(p, S(F2, "rock", counter_after_throw(cur, r) - 1))
                for r, p in ROLL_DIST.items()]

    # -- Bellman backup ----------------------------------------------------
    def q_value(self, b: int, s: S, action: str,
                v_level: dict[S, Fraction]) -> Fraction:
        f = self.flee[MODE_OF_KIND[s.kind]]
        if action == "ball":
            c = self.catch[s.F]
            nxt = self.next_after_survival(s)
            return c + (1 - c) * (1 - f) * self.V[b - 1][nxt]
        q = Fraction(0)
        for p, s2 in self.throw_outcomes(s, action):
            q += p * v_level[s2]
        return (1 - f) * q

    # -- exact policy evaluation within a level -----------------------------
    def evaluate_policy(self, b: int, pol: dict[S, str]) -> dict[S, Fraction]:
        # States whose action is ball have constant value.
        vals: dict[S, Fraction] = {}
        unknown = [s for s in self.states if pol[s] != "ball"]
        for s in self.states:
            if pol[s] == "ball":
                c = self.catch[s.F]
                f = self.flee[MODE_OF_KIND[s.kind]]
                nxt = self.next_after_survival(s)
                vals[s] = c + (1 - c) * (1 - f) * self.V[b - 1][nxt]
        if not unknown:
            return vals
        # Linear system A x = rhs over the unknown states.
        idx = {s: i for i, s in enumerate(unknown)}
        n = len(unknown)
        A = [[Fraction(0)] * n for _ in range(n)]
        rhs = [Fraction(0)] * n
        for s in unknown:
            i = idx[s]
            A[i][i] = Fraction(1)
            f = self.flee[MODE_OF_KIND[s.kind]]
            for p, s2 in self.throw_outcomes(s, pol[s]):
                w = (1 - f) * p
                if s2 in idx:
                    A[i][idx[s2]] -= w
                else:
                    rhs[i] += w * vals[s2]
        x = gauss_solve(A, rhs)
        for s, i in idx.items():
            vals[s] = x[i]
        return vals

    def solve_level(self, b: int) -> None:
        pol = {s: "ball" for s in self.states}
        while True:
            vals = self.evaluate_policy(b, pol)
            improved = False
            new_pol = {}
            for s in self.states:
                best_a, best_q = None, None
                for a in ACTIONS:
                    q = self.q_value(b, s, a, vals)
                    if best_q is None or q > best_q:
                        best_a, best_q = a, q
                new_pol[s] = best_a
                if best_a != pol[s] and best_q > vals[s]:
                    improved = True
            if not improved:
                # Bellman-verify: vals must equal the greedy backup exactly.
                for s in self.states:
                    assert vals[s] == max(
                        self.q_value(b, s, a, vals) for a in ACTIONS), s
                self.V[b] = vals
                self.policy[b] = pol
                return
            pol = new_pol

    def solve(self) -> None:
        for b in range(1, self.n_balls + 1):
            self.solve_level(b)

    def start_state(self) -> S:
        return S(self.base_f, "none", 0)


def gauss_solve(A: list[list[Fraction]], rhs: list[Fraction]) -> list[Fraction]:
    """Exact Gaussian elimination with partial (nonzero) pivoting."""
    n = len(A)
    M = [row[:] + [rhs[i]] for i, row in enumerate(A)]
    for col in range(n):
        piv = next(r for r in range(col, n) if M[r][col] != 0)
        M[col], M[piv] = M[piv], M[col]
        inv = 1 / M[col][col]
        M[col] = [x * inv for x in M[col]]
        for r in range(n):
            if r != col and M[r][col] != 0:
                factor = M[r][col]
                M[r] = [x - factor * y for x, y in zip(M[r], M[col])]
    return [M[i][n] for i in range(n)]


if __name__ == "__main__":
    from exact_model import CHANSEY_CATCH_RATE, CHANSEY_FLEE_RATE
    import time
    t0 = time.time()
    mdp = FullObsMDP(CHANSEY_CATCH_RATE, CHANSEY_FLEE_RATE, 30)
    mdp.solve()
    s0 = mdp.start_state()
    print(f"solved in {time.time()-t0:.1f}s")
    print(f"Full-observation optimum (30 balls, fresh Chansey): "
          f"{float(mdp.V[30][s0]):.10f}")
    ABBR = {"ball": "L", "bait": "T", "rock": "R"}
    print("Optimal full-observation actions (L=ball, T=bait, R=rock):")
    header = ["2/w", "3/w"] + [f"3/e{v}" for v in range(1, 6)] + \
             [f"6/a{v}" for v in range(1, 6)]
    print("   b   " + "  ".join(f"{h:>4s}" for h in header))
    for b in range(30, 0, -1):
        row = []
        for s in (S(2, 'none', 0), S(3, 'none', 0),
                  *(S(3, 'bait', v) for v in range(1, 6)),
                  *(S(6, 'rock', v) for v in range(1, 6))):
            row.append(ABBR[mdp.policy[b][s]])
        print(f"  {b:2d}   " + "  ".join(f"{a:>4s}" for a in row))
    print("Values at key states:")
    for b in (1, 2, 3, 5, 10, 20, 30):
        print(f"  b={b:2d}  V(2,watch)={float(mdp.V[b][S(2,'none',0)]):.8f}"
              f"  V(3,watch)={float(mdp.V[b][S(3,'none',0)]):.8f}"
              f"  V(3,eat5)={float(mdp.V[b][S(3,'bait',5)]):.8f}")
