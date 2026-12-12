"""Solver tests on small ball counts (fast) against Professor Rex's lookup
tables and the Monte Carlo simulator."""
import json
import os
import random
import sys
from fractions import Fraction

sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))

import rex as rex_pkg
from belief_solver import BeliefSolver
from exact_model import CHANSEY_CATCH_RATE, CHANSEY_FLEE_RATE, catch_prob, flee_prob, WATCHING
from faithful_sim import estimate
from mdp_solver import FullObsMDP, S
from pattern_eval import PatternEvaluator

N = 6  # small horizon keeps the test fast


def _solver():
    if not hasattr(_solver, "cached"):
        s = BeliefSolver(CHANSEY_CATCH_RATE, CHANSEY_FLEE_RATE, N)
        s.solve()
        assert s.verify() == 0
        _solver.cached = s
    return _solver.cached


def test_full_obs_level1_matches_hand_computation():
    mdp = FullObsMDP(CHANSEY_CATCH_RATE, CHANSEY_FLEE_RATE, 1)
    mdp.solve()
    c6 = catch_prob(6)
    f_w = flee_prob(9, WATCHING)
    # at (F=3, watching) with 1 ball: rock then ball beats plain ball
    expected = (1 - f_w) * c6
    assert mdp.V[1][S(3, "none", 0)] == expected
    assert mdp.policy[1][S(3, "none", 0)] == "rock"


def test_belief_solver_matches_rex_chansey_early():
    s = _solver()
    early = rex_pkg.load_table("Chansey_Early.txt")
    for b in range(1, N + 1):
        rex_pat, rex_val, _ = early[b - 1]
        assert s.stretch_string(b, 2) == rex_pat, b
        assert abs(float(s.vwatch[(b, 2)]) - rex_val) < 1e-12, b


def test_belief_solver_matches_rex_flee125_table():
    s = _solver()
    table2 = rex_pkg.load_table("0.4503021240234375.txt")
    for b in range(1, N + 1):
        rex_pat, rex_val, _ = table2[b - 1]
        assert s.stretch_string(b, 3) == rex_pat, b
        assert abs(float(s.vwatch[(b, 3)]) - rex_val) < 1e-12, b


def test_pattern_evaluator_reproduces_optimal_value():
    """Evaluating the solver's own lookup table must reproduce vwatch."""
    s = _solver()
    table = {(b, F): s.stretch_string(b, F)
             for b in range(1, N + 1) for F in s.factors}
    ev = PatternEvaluator(CHANSEY_CATCH_RATE, CHANSEY_FLEE_RATE, "corrected")
    got = ev.eval_string(table[(N, 2)], N, F=2, table=table)
    assert got == s.vwatch[(N, 2)]


def test_search_accounts_for_every_action():
    """Every action at every stored state is evaluated exactly, eliminated
    by the upper bound, or eliminated as a cycle or self-loop."""
    s = _solver()
    st = s.stats
    n_watch = sum(1 for (b, _) in s.vwatch if b > 0)
    assert st["nodes"] == len(s.memo)
    assert (st["exact"] + st["pruned"] + st["cycles_cut"] + st["self_loops"]
            == 3 * (len(s.memo) + n_watch))


def test_published_table_attains_committed_optimum():
    """The two-column table of the paper's appendix, evaluated exactly with
    restart-on-watching semantics, gives exactly the committed 30-ball
    optimum.  A checkpoint outside the two columns would raise KeyError."""
    root = os.path.join(os.path.dirname(__file__), "..", "..", "results")
    with open(os.path.join(root, "optimal_policy.json")) as fh:
        raw = json.load(fh)
    table = {}
    for key, string in raw.items():
        b, F = map(int, key.split(","))
        if F in (2, 3):
            table[(b, F)] = string
    with open(os.path.join(root, "optimum_30_exact_rational.txt")) as fh:
        num, _, den = fh.read().split()
    ev = PatternEvaluator(CHANSEY_CATCH_RATE, CHANSEY_FLEE_RATE, "corrected")
    got = ev.eval_string(table[(30, 2)], 30, F=2, table=table)
    assert got == Fraction(int(num), int(den))


def test_monte_carlo_agrees_with_exact_value():
    s = _solver()
    table = {(b, F): s.stretch_string(b, F)
             for b in range(1, N + 1) for F in s.factors}
    exact = float(s.vwatch[(N, 2)])
    n = 400_000
    p, se = estimate(table, CHANSEY_CATCH_RATE, CHANSEY_FLEE_RATE, N, n)
    assert abs(p - exact) < 5 * se, (p, exact, se)
