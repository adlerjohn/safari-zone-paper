"""Exact solver for the player-observable Safari Zone POMDP.

The player cannot see the hidden bait/rock counters; only the per-turn
message (watching / eating / angry) and the encounter outcome.  The belief
over the hidden counter is therefore the decision-relevant state.

Structural theorem (used heavily here, and proved in the paper):
    Between two "watching" messages the observation sequence is determined
    by the player's own actions (eating after bait, angry after a rock), so
    an observable policy gains no information until the next "watching".
    At a watching checkpoint the hidden state is fully known, so some
    optimal policy is a family of action strings indexed by the
    (balls, catch factor) context at each checkpoint.  Watching checkpoints can only recur after a
    ball is thrown, so contexts strictly decrease in ball count, giving a
    finite exact DP over contexts with an embedded exact search over
    stretch plans.

The embedded search is an exact branch-and-bound DFS over belief states:
      state  = (balls, catch factor, mode, belief over counter 1..5)
      actions: ball  -> catch / flee / observation branch (level down)
               bait  -> deterministic belief update (same level)
               rock  -> deterministic belief update (same level)
Cycles within a level (e.g. alternating bait/rock) carry no reward and leak
flee probability, so any cyclic line is strictly dominated by some acyclic
one; the DFS cuts them via an on-stack check (Lemma `cycle-cut` in the
paper).  Sibling actions are pruned with an exact upper bound obtained from
the full-observation MDP (information relaxation):
      V(b, F, mode, beta) <= sum_v beta(v) * V_full(b, F, mode-counter v).
All arithmetic is exact (`fractions.Fraction`).
"""
from __future__ import annotations

import time
from fractions import Fraction

from exact_model import (
    ANGRY, EATING, WATCHING, ROLL_DIST,
    catch_factor_after_bait, catch_factor_after_rock, catch_factor_init,
    catch_prob, escape_factor_init, flee_prob, reachable_factors,
)
from mdp_solver import FullObsMDP, S

Belief = tuple[tuple[int, Fraction], ...]  # sorted ((counter, prob), ...)

ZERO: Belief = ((0, Fraction(1)),)


def throw_update(cur: Belief) -> Belief:
    """Belief over the counter after a bait/rock throw and the end-of-turn
    decrement: new = min(v + roll, 6) - 1."""
    out: dict[int, Fraction] = {}
    for v, pv in cur:
        for r, pr in ROLL_DIST.items():
            w = min(v + r, 6) - 1
            out[w] = out.get(w, Fraction(0)) + pv * pr
    return tuple(sorted(out.items()))


def shift_condition(bel: Belief) -> tuple[Fraction, Belief | None]:
    """After a ball turn: decrement and condition on the observation.

    Returns (p_end, shifted) where p_end is the probability the counter hits
    zero (message becomes "watching") and `shifted` the renormalized belief
    over the remaining counter otherwise (None if p_end == 1).
    """
    p_end = dict(bel).get(1, Fraction(0))
    if p_end == 1:
        return p_end, None
    norm = 1 - p_end
    shifted = tuple(sorted((v - 1, p / norm) for v, p in bel if v > 1))
    return p_end, shifted


class BeliefSolver:
    def __init__(self, catch_rate: int, flee_rate: int, n_balls: int = 30,
                 full: FullObsMDP | None = None):
        self.catch_rate = catch_rate
        self.n_balls = n_balls
        self.base_f = catch_factor_init(catch_rate)
        self.esc = escape_factor_init(flee_rate)
        self.factors = reachable_factors(catch_rate)
        self.catch = {F: catch_prob(F) for F in self.factors}
        self.flee = {m: flee_prob(self.esc, m) for m in (WATCHING, EATING, ANGRY)}
        if full is None:
            full = FullObsMDP(catch_rate, flee_rate, n_balls)
            full.solve()
        self.full = full
        # exact value + optimal action per explored belief state
        self.memo: dict[tuple, tuple[Fraction, str]] = {}
        # watching-context values V_watch[(b, F)]
        self.vwatch: dict[tuple[int, int], Fraction] = {}
        self.watch_action: dict[tuple[int, int], str] = {}
        for F in self.factors:
            self.vwatch[(0, F)] = Fraction(0)
        # every action at every expanded state ends up in exactly one of
        # "exact", "pruned", "cycles_cut" or "self_loops"
        self.stats = {"nodes": 0, "exact": 0, "pruned": 0, "cycles_cut": 0,
                      "self_loops": 0}

    # ------------------------------------------------------------------
    # Upper bound from the full-observation MDP (information relaxation)
    # ------------------------------------------------------------------
    def ub(self, b: int, F: int, mode: str, bel: Belief | None) -> Fraction:
        if b <= 0:
            return Fraction(0)
        V = self.full.V[b]
        if mode == WATCHING:
            return V[S(F, "none", 0)]
        kind = "bait" if mode == EATING else "rock"
        return sum((p * V[S(F, kind, v)] for v, p in bel), Fraction(0))

    # ------------------------------------------------------------------
    # Exact value of a belief state via branch-and-bound DFS
    # ------------------------------------------------------------------
    def value(self, b: int, F: int, mode: str, bel: Belief | None,
              stack: frozenset = frozenset()) -> Fraction:
        if b == 0:
            return Fraction(0)
        if mode == WATCHING:
            return self.vwatch[(b, F)]
        key = (b, F, mode, bel)
        if key in self.memo:
            return self.memo[key][0]
        self.stats["nodes"] += 1
        stack = stack | {key}
        f = self.flee[mode]
        c = self.catch[F]

        # --- candidate actions with successors -------------------------
        # ball
        p_end, shifted = shift_condition(bel)
        exit_f = F if mode == EATING else self.base_f  # anger expiry resets F
        cont_watch = self.vwatch[(b - 1, exit_f)] if b > 1 else Fraction(0)

        def q_ball_exact() -> Fraction:
            cont = p_end * cont_watch
            if shifted is not None:
                # a level-down call can never re-enter states of this level,
                # so the cycle-cut stack resets
                cont += (1 - p_end) * self.value(b - 1, F, mode, shifted)
            return c + (1 - c) * (1 - f) * cont

        def q_ball_ub() -> Fraction:
            cont = p_end * cont_watch
            if shifted is not None:
                cont += (1 - p_end) * self.ub(b - 1, F, mode, shifted)
            return c + (1 - c) * (1 - f) * cont

        # bait
        cur_eat = bel if mode == EATING else ZERO
        bait_state = (b, catch_factor_after_bait(F), EATING, throw_update(cur_eat))
        # rock
        cur_rock = bel if mode == ANGRY else ZERO
        rock_state = (b, catch_factor_after_rock(F), ANGRY, throw_update(cur_rock))

        actions: list[tuple[str, object, object]] = [("ball", q_ball_exact, q_ball_ub)]
        for name, st in (("bait", bait_state), ("rock", rock_state)):
            if st == key:
                self.stats["self_loops"] += 1
                continue  # self-loop: pure discount, strictly dominated
            if st in stack:
                self.stats["cycles_cut"] += 1
                continue  # within-level cycle: strictly dominated (paper lemma)
            actions.append(
                (name,
                 (lambda s=st: (1 - f) * self.value(*s, stack)),
                 (lambda s=st: (1 - f) * self.ub(*s))))

        # --- exact max with UB pruning (preference order: ball,bait,rock)
        best_a, best_q = None, None
        for name, q_exact, q_ub in actions:
            if best_q is not None and q_ub() <= best_q:
                self.stats["pruned"] += 1
                continue
            self.stats["exact"] += 1
            q = q_exact()
            if best_q is None or q > best_q:
                best_a, best_q = name, q
        self.memo[key] = (best_q, best_a)
        return best_q

    # ------------------------------------------------------------------
    # Watching-context DP over ball levels
    # ------------------------------------------------------------------
    def solve(self, verbose: bool = False) -> None:
        for b in range(1, self.n_balls + 1):
            t0 = time.time()
            for F in self.factors:
                f = self.flee[WATCHING]
                c = self.catch[F]
                q_ball = c + (1 - c) * (1 - f) * self.vwatch[(b - 1, F)]
                bait_state = (b, catch_factor_after_bait(F), EATING,
                              throw_update(ZERO))
                rock_state = (b, catch_factor_after_rock(F), ANGRY,
                              throw_update(ZERO))
                best_a, best_q = "ball", q_ball
                self.stats["exact"] += 1
                for name, st in (("bait", bait_state), ("rock", rock_state)):
                    if (1 - f) * self.ub(*st) <= best_q:
                        self.stats["pruned"] += 1
                        continue
                    self.stats["exact"] += 1
                    q = (1 - f) * self.value(*st)
                    if q > best_q:
                        best_a, best_q = name, q
                self.vwatch[(b, F)] = best_q
                self.watch_action[(b, F)] = best_a
            if verbose:
                print(f"  level {b:2d}: V(watch,F={self.base_f}) = "
                      f"{float(self.vwatch[(b, self.base_f)]):.10f}  "
                      f"nodes={self.stats['nodes']}  "
                      f"({time.time()-t0:.1f}s)")

    # ------------------------------------------------------------------
    # Exact Bellman verification (soundness certificate)
    # ------------------------------------------------------------------
    def verify(self) -> int:
        """Verify that the memoized values form an exact Bellman fixed point.

        The DFS cuts within-level cycles using the recursion stack; with
        memoization this could in principle under-estimate a state whose
        optimal continuation passes through a former ancestor.  This pass
        certifies the result: for every memoized state s we check
            V(s) == Q_{pi(s)}(s)   and   V(s) >= Q_a(s) for all actions a,
        where successor values use the memo when available and the (valid)
        full-observation upper bound otherwise.  The chosen action must have
        an exactly known successor (memoized, watching, or terminal); a chosen
        action whose successor is only bounded counts as a violation, since
        it would break the V <= V* half of the argument.  A bait or rock that
        returns to s itself is checked like any other action: as an
        alternative it passes trivially, and as the chosen action it would
        force V(s) = (1 - f) V(s) = 0, which the ball check then rejects.  A
        chosen action that is not ball, bait or rock is also a violation.
        If all checks pass,
        (i) V is the exact value of the extracted policy, hence V <= V*, and
        (ii) V >= T'V for the Bellman operator T' that uses V* outside the
        explored set, hence V >= V* (T' is monotone and a contraction: every
        action either ends the game or survives with probability < 1).  So V
        coincides with the optimal value on the explored states.  Returns
        #violations.
        """
        bad = 0
        for (b, F, mode, bel), (v, act) in list(self.memo.items()):
            f = self.flee[mode]
            c = self.catch[F]
            p_end, shifted = shift_condition(bel)
            exit_f = F if mode == EATING else self.base_f
            cont = p_end * (self.vwatch[(b - 1, exit_f)] if b > 1 else Fraction(0))
            if shifted is not None:
                skey = (b - 1, F, mode, shifted)
                sval = self.memo[skey][0] if skey in self.memo else \
                    (self.ub(*skey) if b > 1 else Fraction(0))
                exact_succ = skey in self.memo or b == 1
                cont += (1 - p_end) * sval
            else:
                exact_succ = True
            q_ball = c + (1 - c) * (1 - f) * cont
            qs = {"ball": (q_ball, exact_succ)}
            # a throw that returns to this state is checked like any other:
            # its successor is this memoized state itself
            cur_eat = bel if mode == EATING else ZERO
            st = (b, catch_factor_after_bait(F), EATING, throw_update(cur_eat))
            qs["bait"] = ((1 - f) * (self.memo[st][0] if st in self.memo
                                     else self.ub(*st)), st in self.memo)
            cur_rock = bel if mode == ANGRY else ZERO
            st = (b, catch_factor_after_rock(F), ANGRY, throw_update(cur_rock))
            qs["rock"] = ((1 - f) * (self.memo[st][0] if st in self.memo
                                     else self.ub(*st)), st in self.memo)
            if act not in qs:
                bad += 1
            for a, (q, is_exact) in qs.items():
                if a == act:
                    if not is_exact or q != v:
                        bad += 1
                elif q > v:
                    bad += 1
        # watching contexts
        for (b, F), v in self.vwatch.items():
            if b == 0:
                continue
            f = self.flee[WATCHING]
            c = self.catch[F]
            qs = {"ball": c + (1 - c) * (1 - f) * self.vwatch[(b - 1, F)]}
            st = (b, catch_factor_after_bait(F), EATING, throw_update(ZERO))
            qs["bait"] = (1 - f) * (self.memo[st][0] if st in self.memo
                                    else self.ub(*st))
            st = (b, catch_factor_after_rock(F), ANGRY, throw_update(ZERO))
            qs["rock"] = (1 - f) * (self.memo[st][0] if st in self.memo
                                    else self.ub(*st))
            act = self.watch_action[(b, F)]
            if act not in qs:
                bad += 1
            for a, q in qs.items():
                st_in_memo = a == "ball" or (
                    (b, catch_factor_after_bait(F), EATING, throw_update(ZERO))
                    in self.memo if a == "bait" else
                    (b, catch_factor_after_rock(F), ANGRY, throw_update(ZERO))
                    in self.memo)
                if a == act:
                    if not st_in_memo or q != v:
                        bad += 1
                elif q > v:
                    bad += 1
        return bad

    # ------------------------------------------------------------------
    # Watching contexts reachable under the optimal policy
    # ------------------------------------------------------------------
    def checkpoint_contexts(self, b0: int, F0: int) -> set[tuple[int, int]]:
        """All watching checkpoints (balls, F) that occur with positive
        probability when the optimal policy is played from (b0, F0)."""
        seen: set[tuple[int, int]] = set()
        todo = [(b0, F0)]
        while todo:
            ctx = todo.pop()
            if ctx in seen or ctx[0] == 0:
                continue
            seen.add(ctx)
            b, F = ctx
            a = self.watch_action[(b, F)]
            if a == "ball":
                todo.append((b - 1, F))
                continue
            if a == "bait":
                node = (b, catch_factor_after_bait(F), EATING, throw_update(ZERO))
            else:
                node = (b, catch_factor_after_rock(F), ANGRY, throw_update(ZERO))
            stack, visited = [node], set()
            while stack:
                node = stack.pop()
                if node in visited or node[0] == 0:
                    continue
                visited.add(node)
                nb, nF, mode, bel = node
                act = self.memo[node][1]
                if act == "ball":
                    p_end, shifted = shift_condition(bel)
                    if p_end > 0:
                        exit_f = nF if mode == EATING else self.base_f
                        todo.append((nb - 1, exit_f))
                    if shifted is not None:
                        stack.append((nb - 1, nF, mode, shifted))
                elif act == "bait":
                    cur = bel if mode == EATING else ZERO
                    stack.append((nb, catch_factor_after_bait(nF), EATING,
                                  throw_update(cur)))
                else:
                    cur = bel if mode == ANGRY else ZERO
                    stack.append((nb, catch_factor_after_rock(nF), ANGRY,
                                  throw_update(cur)))
        return seen

    # ------------------------------------------------------------------
    # Policy extraction: optimal action string per watching context
    # ------------------------------------------------------------------
    def stretch_string(self, b: int, F: int, max_len: int = 200) -> str:
        """The optimal action string from a watching context, following the
        argmax while the Pokémon keeps eating (resp. being angry).  The string
        ends when every continuation requires a new observation (watching)
        or the balls run out."""
        out = []
        a = self.watch_action[(b, F)]
        mode: str | None = None
        bel: Belief | None = None
        while len(out) < max_len:
            if mode is None:
                a = self.watch_action.get((b, F))
                if a is None or b == 0:
                    break
            else:
                entry = self.memo.get((b, F, mode, bel))
                if entry is None or b == 0:
                    break
                a = entry[1]
            out.append({"ball": "L", "bait": "T", "rock": "R"}[a])
            if a == "ball":
                if mode is None:
                    b -= 1  # stays watching: same policy family continues
                    continue
                b -= 1
                p_end, shifted = shift_condition(bel)
                if shifted is None:
                    break  # observation necessarily changes to watching
                # continue along the "still eating/angry" branch
                bel = shifted
            elif a == "bait":
                cur = bel if mode == EATING else ZERO
                bel = throw_update(cur)
                F = catch_factor_after_bait(F)
                mode = EATING
            else:
                cur = bel if mode == ANGRY else ZERO
                bel = throw_update(cur)
                F = catch_factor_after_rock(F)
                mode = ANGRY
        return "".join(out)


if __name__ == "__main__":
    from exact_model import CHANSEY_CATCH_RATE, CHANSEY_FLEE_RATE
    t0 = time.time()
    solver = BeliefSolver(CHANSEY_CATCH_RATE, CHANSEY_FLEE_RATE, 30)
    solver.solve(verbose=True)
    print(f"total {time.time()-t0:.1f}s, stats={solver.stats}")
    bad = solver.verify()
    print(f"Bellman verification: {bad} violations "
          f"({len(solver.memo)} belief states)")
    v = solver.vwatch[(30, solver.base_f)]
    print(f"POMDP optimum (30 balls, fresh Chansey): {float(v):.12f}")
    print("Optimal strings per watching context (F=2 unbaited / F=3 baited):")
    for b in range(30, 0, -1):
        s2 = solver.stretch_string(b, 2)
        s3 = solver.stretch_string(b, 3)
        print(f"  b={b:2d}  F2: {s2:45s} F3: {s3}")
