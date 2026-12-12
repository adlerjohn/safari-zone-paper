"""Exact evaluation of fixed action strings / lookup-table policies.

Two dynamics models are supported:

`corrected`  - the true game dynamics as verified against pret/pokefirered:
               the catch factor is a mutable integer (each bait halves it with
               a floor of 3, each rock doubles it with a cap of 20); the rock
               ("anger") counter decrements every turn and, when it expires,
               the catch factor RESETS to the species base value
               (battle_main.c:4344); bait and rock counters zero each other.

`rex`         - the model implemented by Professor Rex's V6 calculator
               (`pattern_odds_catch_deep`), replicated exactly.  Its state is
               (bait pile, baited?, rocked?) with two *boolean* flags and no
               catch-factor variable:
                 * catch probability is a function of the flags only
                   (unbaited / baited / rocked / baited+rocked), so a second
                   bait does not halve again and a second rock does not double
                   again (E3, E5 in the paper);
                 * once rocked the Pokémon stays angry forever: no anger counter,
                   no catch-factor reset (E1, E2);
                 * a rock zeroes the bait pile, but bait does not clear the
                   rocked flag: after the pile is eaten the Pokémon is angry again.

Both are evaluated exactly with `fractions.Fraction`; the difference between
the two on a given policy quantifies the model error in Rex's calculator.

A policy is either
  * a plain string over {L, T, R}, run once with no restarts (Rex's r=0), or
  * a lookup table {(balls, factor): string} with restart-on-watching
    semantics (Rex's r=3 / the paper's watching-context form).
"""
from __future__ import annotations

from fractions import Fraction

from exact_model import (
    ANGRY, EATING, WATCHING,
    catch_factor_after_bait, catch_factor_after_rock, catch_factor_init,
    catch_prob, escape_factor_init, flee_prob,
)
from belief_solver import Belief, ZERO, shift_condition, throw_update


class PatternEvaluator:
    def __init__(self, catch_rate: int, flee_rate: int, model: str = "corrected"):
        assert model in ("corrected", "rex")
        self.model = model
        self.base_f = catch_factor_init(catch_rate)
        self.esc = escape_factor_init(flee_rate)
        self.catch: dict[int, Fraction] = {}
        self.flee = {m: flee_prob(self.esc, m) for m in (WATCHING, EATING, ANGRY)}
        self._memo: dict[tuple, Fraction] = {}
        # Rex-model catch factors (flags -> factor), as in his get_catch_factor
        fb = catch_factor_after_bait(self.base_f)
        self._rex_factor = {
            (False, False): self.base_f,
            (True, False): fb,
            (False, True): catch_factor_after_rock(self.base_f),
            (True, True): catch_factor_after_rock(fb),
        }

    def _c(self, F: int) -> Fraction:
        if F not in self.catch:
            self.catch[F] = catch_prob(F)
        return self.catch[F]

    def _baited_flag(self, F: int | None, baited: bool | None) -> bool:
        if baited is not None:
            return baited
        if F is None or F == self.base_f:
            return False
        if F == catch_factor_after_bait(self.base_f):
            return True
        raise ValueError(f"factor {F} is not representable in Rex's model")

    # ------------------------------------------------------------------
    def eval_string(self, pattern: str, balls: int,
                    F: int | None = None,
                    table: dict[tuple[int, int], str] | None = None,
                    baited: bool | None = None) -> Fraction:
        """Exact success probability of running `pattern` from a fresh
        watching state with `balls` balls and catch factor F (base by
        default).  If `table` is given, hitting a "watching" observation
        mid-run abandons the pattern and restarts with table[(balls, F)]
        (a KeyError is raised for missing table entries).  In the `rex`
        model the start state is described by the `baited` flag (inferred
        from F when omitted)."""
        if self.model == "rex":
            return self._run_rex(tuple(pattern), balls, None,
                                 self._baited_flag(F, baited), False, table,
                                 True)
        if F is None:
            F = self.base_f
        return self._run(tuple(pattern), balls, F, WATCHING, None, table, True)

    def eval_from_eating(self, pattern: str, balls: int, F: int,
                         bel: Belief) -> Fraction:
        """Exact value of a string started while the Pokémon is eating with the
        given belief over the bait counter (used for Brock-strat analyses)."""
        if self.model == "rex":
            return self._run_rex(tuple(pattern), balls, bel, True, False,
                                 None, True)
        return self._run(tuple(pattern), balls, F, EATING, bel, None, True)

    # ------------------------------------------------------------------
    # True (decompiled) dynamics
    # ------------------------------------------------------------------
    def _run(self, pat: tuple, balls: int, F: int, mode: str,
             bel: Belief | None, table, fresh: bool) -> Fraction:
        """`fresh` marks the first turn of a (re)started pattern; a restart
        is triggered whenever the Pokémon is watching on a non-fresh turn and a
        lookup table is provided (Rex's r=3 semantics)."""
        if balls == 0:
            return Fraction(0)
        key = ("c", pat, balls, F, mode, bel, fresh, id(table))
        hit = self._memo.get(key)
        if hit is not None:
            return hit
        self._memo[key] = out = self._run_inner(pat, balls, F, mode, bel,
                                                table, fresh)
        return out

    def _run_inner(self, pat: tuple, balls: int, F: int, mode: str,
                   bel: Belief | None, table, fresh: bool) -> Fraction:
        if mode == WATCHING and table is not None and not fresh:
            pat = tuple(table[(balls, F)])
            fresh = True
        if not pat:
            return Fraction(0)
        a, rest = pat[0], pat[1:]
        f = self.flee[mode]
        c = self._c(F)

        if a == "L":
            # catch now; else flee check applies, then decrement/observation
            val = c
            if balls - 1 == 0:
                return val
            surv = (1 - c) * (1 - f)
            if mode == WATCHING:
                val += surv * self._run(rest, balls - 1, F, WATCHING, None,
                                        table, False)
            else:
                p_end, shifted = shift_condition(bel)
                exit_f = F if mode == EATING else self.base_f
                cont = p_end * self._run(rest, balls - 1, exit_f, WATCHING,
                                         None, table, False)
                if shifted is not None:
                    cont += (1 - p_end) * self._run(rest, balls - 1, F, mode,
                                                    shifted, table, False)
                val += surv * cont
            return val

        if a == "T":
            F2 = catch_factor_after_bait(F)
            cur = bel if mode == EATING else ZERO
            return (1 - f) * self._run(rest, balls, F2, EATING,
                                       throw_update(cur), table, False)

        if a == "R":
            F2 = catch_factor_after_rock(F)
            cur = bel if mode == ANGRY else ZERO
            return (1 - f) * self._run(rest, balls, F2, ANGRY,
                                       throw_update(cur), table, False)

        raise ValueError(f"bad action {a!r}")

    # ------------------------------------------------------------------
    # Rex's V6 model (exact replication of pattern_odds_catch_deep)
    # ------------------------------------------------------------------
    def _run_rex(self, pat: tuple, balls: int, bel: Belief | None,
                 baited: bool, rocked: bool, table, fresh: bool) -> Fraction:
        if balls == 0:
            return Fraction(0)
        key = ("r", pat, balls, bel, baited, rocked, fresh, id(table))
        hit = self._memo.get(key)
        if hit is not None:
            return hit
        self._memo[key] = out = self._run_rex_inner(pat, balls, bel, baited,
                                                    rocked, table, fresh)
        return out

    def _run_rex_inner(self, pat: tuple, balls: int, bel: Belief | None,
                       baited: bool, rocked: bool, table,
                       fresh: bool) -> Fraction:
        eating = bel is not None
        if not eating and not rocked and table is not None and not fresh:
            pat = tuple(table[(balls, self._rex_factor[(baited, False)])])
            fresh = True
        if not pat:
            return Fraction(0)
        a, rest = pat[0], pat[1:]
        if eating:          # V6: eating takes precedence over rocked
            f, F = self.flee[EATING], self._rex_factor[(True, False)]
        elif rocked:
            f, F = self.flee[ANGRY], self._rex_factor[(baited, True)]
        else:
            f, F = self.flee[WATCHING], self._rex_factor[(baited, False)]
        c = self._c(F)

        if a == "L":
            val = c
            if balls - 1 == 0:
                return val
            surv = (1 - c) * (1 - f)
            if eating:
                p_end, shifted = shift_condition(bel)
                cont = p_end * self._run_rex(rest, balls - 1, None, baited,
                                             rocked, table, False)
                if shifted is not None:
                    cont += (1 - p_end) * self._run_rex(
                        rest, balls - 1, shifted, baited, rocked, table, False)
            else:
                cont = self._run_rex(rest, balls - 1, None, baited, rocked,
                                     table, False)
            return val + surv * cont

        if a == "T":
            cur = bel if eating else ZERO
            return (1 - f) * self._run_rex(rest, balls, throw_update(cur),
                                           True, rocked, table, False)

        if a == "R":
            # bait pile zeroed; rocked is a flag: no further doubling
            return (1 - f) * self._run_rex(rest, balls, None, baited, True,
                                           table, False)

        raise ValueError(f"bad action {a!r}")


if __name__ == "__main__":
    from exact_model import CHANSEY_CATCH_RATE, CHANSEY_FLEE_RATE
    ev = PatternEvaluator(CHANSEY_CATCH_RATE, CHANSEY_FLEE_RATE)
    print("balls only  :", float(ev.eval_string("L" * 30, 30)))
    print("one bait    :", float(ev.eval_string("T" + "L" * 30, 30)))
    p = "TTLLLTLLTLLLTLLTLLLTLLTLLLTLLTLLLTLLTLLLLRL"
    print("Rex pattern (no restart):", float(ev.eval_string(p, 30)))
