"""Exact evaluation of fixed action strings / lookup-table policies.

Two dynamics models are supported:

`corrected`  - the true game dynamics as verified against pret/pokefirered:
               the rock ("anger") counter decrements every turn and, when it
               expires, the catch factor RESETS to the species base value
               (battle_main.c:4344); bait and rock counters zero each other.

`rex`         - the model implemented by Professor Rex's V6 calculator:
               once a rock is thrown the mon stays angry forever (flee rate
               stays doubled, catch factor stays boosted, no anger counter,
               no catch-factor reset).

Both are evaluated exactly with `fractions.Fraction`; the difference between
the two on a given policy quantifies the model error in Rex's simulator.

A policy is either
  * a plain string over {L, T, R}, run once with no restarts (Rex's r=0), or
  * a lookup table {(balls, factor): string} with restart-on-watching
    semantics (Rex's r=3 / the paper's watching-context form).
"""
from __future__ import annotations

from fractions import Fraction

from exact_model import (
    ANGRY, EATING, WATCHING, ROLL_DIST,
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

    def _c(self, F: int) -> Fraction:
        if F not in self.catch:
            self.catch[F] = catch_prob(F)
        return self.catch[F]

    # ------------------------------------------------------------------
    def eval_string(self, pattern: str, balls: int,
                    F: int | None = None,
                    table: dict[tuple[int, int], str] | None = None) -> Fraction:
        """Exact success probability of running `pattern` from a fresh
        watching state with `balls` balls and catch factor F (base by
        default).  If `table` is given, hitting a "watching" observation
        mid-run abandons the pattern and restarts with table[(balls, F)]
        (unknown table entries end the attempt with balls-only fallback
        semantics disabled -- a KeyError is raised instead)."""
        if F is None:
            F = self.base_f
        return self._run(tuple(pattern), balls, F, WATCHING, None, table, True)

    # state: remaining pattern, balls, F, mode, belief (None unless needed)
    def _run(self, pat: tuple, balls: int, F: int, mode: str,
             bel: Belief | None, table, fresh: bool) -> Fraction:
        """`fresh` marks the first turn of a (re)started pattern; a restart
        is triggered whenever the mon is watching on a non-fresh turn and a
        lookup table is provided (Rex's r=3 semantics)."""
        if balls == 0:
            return Fraction(0)
        key = (pat, balls, F, mode, bel, fresh, id(table))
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
            if balls == 0:
                return Fraction(0)
            # catch now; else flee check applies, then decrement/observation
            val = c
            if balls - 1 == 0:
                return val
            surv = (1 - c) * (1 - f)
            if mode == WATCHING:
                val += surv * self._run(rest, balls - 1, F, WATCHING, None,
                                        table, False)
            elif mode == ANGRY and self.model == "rex":
                # permanent anger, no counter
                val += surv * self._run(rest, balls - 1, F, ANGRY, None,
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
            nb = throw_update(cur)
            return (1 - f) * self._run(rest, balls, F2, EATING, nb, table, False)

        if a == "R":
            F2 = catch_factor_after_rock(F)
            if self.model == "rex":
                return (1 - f) * self._run(rest, balls, F2, ANGRY, None,
                                           table, False)
            cur = bel if mode == ANGRY else ZERO
            nb = throw_update(cur)
            return (1 - f) * self._run(rest, balls, F2, ANGRY, nb, table, False)

        raise ValueError(f"bad action {a!r}")

    # ------------------------------------------------------------------
    def eval_from_eating(self, pattern: str, balls: int, F: int,
                         bel: Belief) -> Fraction:
        """Exact value of a string started while the mon is eating with the
        given belief over the bait counter (used for Brock-strat analyses)."""
        return self._run(tuple(pattern), balls, F, EATING, bel, None, True)


if __name__ == "__main__":
    from exact_model import CHANSEY_CATCH_RATE, CHANSEY_FLEE_RATE
    ev = PatternEvaluator(CHANSEY_CATCH_RATE, CHANSEY_FLEE_RATE)
    print("balls only  :", float(ev.eval_string("L" * 30, 30)))
    print("one bait    :", float(ev.eval_string("T" + "L" * 30, 30)))
    p = "TTLLLTLLTLLLTLLTLLLTLLTLLLTLLTLLLTLLTLLLLRL"
    print("Rex pattern (no restart):", float(ev.eval_string(p, 30)))
