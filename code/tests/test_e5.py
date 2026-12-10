"""Tests for the E5 analysis, the faithful Rex model, the strict
certificate, the compact catch rule, and Monte Carlo independence."""
import ast
import importlib.util
import os
import random
import sys
from fractions import Fraction

sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))

import rex as rex_pkg
from belief_solver import BeliefSolver, throw_update
from exact_model import EATING, catch_factor_after_bait
from pattern_eval import PatternEvaluator
from run_results import compact_rule

HERE = os.path.dirname(__file__)


def _load_v6():
    spec = importlib.util.spec_from_file_location(
        "rex_v6", os.path.join(HERE, "..", "rex",
                               "frlg_safari_zone_calculator_v6.py"))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


V6 = _load_v6()


def test_rex_model_replicates_v6_on_random_patterns():
    """750 random patterns, including multi-rock and bait-after-rock lines
    and a species with F0 >= 8 (Magikarp), each evaluated baited and
    unbaited (1,500 comparisons)."""
    rng = random.Random(1)
    worst = 0.0
    for cr, fr in ((30, 125), (75, 75), (60, 75), (45, 100), (255, 25)):
        ev = PatternEvaluator(cr, fr, "rex")
        for _ in range(150):
            n_balls = rng.randint(1, 6)
            p = list("L" * n_balls)
            for _ in range(rng.randint(0, 7)):
                p.insert(rng.randint(0, len(p)), rng.choice("TR"))
            p = "".join(p)
            for baited in (False, True):
                a = V6.pattern_odds_catch(p, 0, cr, fr, baited)[0]
                b = float(ev.eval_string(p, n_balls, baited=baited))
                worst = max(worst, abs(a - b))
    assert worst < 1e-14, worst


def test_v6_undervalues_second_rock():
    """E5: V6 treats a second rock as pure cost; the game doubles F again."""
    ev_c = PatternEvaluator(75, 75, "corrected")
    v6_rl = V6.pattern_odds_catch("RL", 0, 75, 75, True)[0]
    v6_rrl = V6.pattern_odds_catch("RRL", 0, 75, 75, True)[0]
    assert v6_rrl < v6_rl
    assert ev_c.eval_string("RRL", 1, F=3) > ev_c.eval_string("RL", 1, F=3)


def test_flee75_endgame_uses_second_rock():
    """Certified optimum for baited Parasect/Venomoth and Seaking with one
    and two balls: RRL and RLRL, strictly better than Rex's RL and RLL.
    The gain is the same for both species: they differ only in the target
    of the E1 reset, and the two strategies differ only while the mon is
    still angry."""
    table = rex_pkg.load_table("0.250244140625.txt")
    gains = {1: set(), 2: set()}
    for cr in (75, 60):
        s = BeliefSolver(cr, 75, 2)
        s.solve()
        assert s.verify() == 0
        assert s.stretch_string(1, 3) == "RRL"
        assert s.stretch_string(2, 3) == "RLRL"
        ev = PatternEvaluator(cr, 75, "corrected")
        rex_policy = {(b, F): table[b - 1][0] for b in (1, 2)
                      for F in s.factors}
        for b in (1, 2):
            rex_true = ev.eval_string(table[b - 1][0], b, F=3,
                                      table=rex_policy)
            assert s.vwatch[(b, 3)] > rex_true
            gains[b].add(s.vwatch[(b, 3)] - rex_true)
    assert all(len(g) == 1 for g in gains.values()), gains


def test_unbaited_parasect_table_throws_rock_too_early():
    """E1/E2: with three balls V6 prefers RLLL (Rex's table for unbaited
    Parasect/Venomoth) to LRLL, but the certified optimum is LRLL; under the
    true dynamics, restarting on 'watching' with his rows RLL and RL, it
    beats RLLL."""
    s = BeliefSolver(75, 75, 3)
    s.solve()
    assert s.verify() == 0
    assert s.stretch_string(3, 5) == "LRLL"
    assert (V6.pattern_odds_catch("RLLL", 0, 75, 75, False)[0]
            > V6.pattern_odds_catch("LRLL", 0, 75, 75, False)[0])
    ev = PatternEvaluator(75, 75, "corrected")
    guide = {(2, 5): "RLL", (1, 5): "RL"}
    assert s.vwatch[(3, 5)] == ev.eval_string("LRLL", 3, F=5, table=guide)
    assert s.vwatch[(3, 5)] > ev.eval_string("RLLL", 3, F=5, table=guide)


def test_certificate_rejects_corrupted_values():
    s = BeliefSolver(30, 125, 4)
    s.solve()
    assert s.verify() == 0
    key = next(iter(s.memo))
    v, a = s.memo[key]
    s.memo[key] = (v + Fraction(1, 10**6), a)
    assert s.verify() > 0
    s.memo[key] = (v - Fraction(1, 10**6), a)
    assert s.verify() > 0


def test_certificate_rejects_self_loop_action():
    """Baiting a saturated pile at F = 3 returns to the same belief state.
    Stored as the chosen action, even with the correct value, it is a
    violation: that strategy would bait forever.  So is an action that is
    not ball, bait or rock."""
    s = BeliefSolver(30, 125, 4)
    s.solve()
    key = (3, 3, EATING, ((5, Fraction(1)),))
    assert catch_factor_after_bait(3) == 3 and throw_update(key[3]) == key[3]
    s.value(*key)
    assert s.verify() == 0
    v, a = s.memo[key]
    assert a != "bait"
    s.memo[key] = (v, "bait")
    assert s.verify() > 0
    s.memo[key] = (v, "run")
    assert s.verify() > 0
    s.memo[key] = (v, a)
    s.watch_action[(3, 2)] = "run"
    assert s.verify() > 0


def test_chansey_checkpoints_use_two_factors():
    s = BeliefSolver(30, 125, 6)
    s.solve()
    assert {F for _, F in s.checkpoint_contexts(6, 2)} == {2, 3}


def test_compact_rule_reproduces_rex_certified_rows():
    """Rex's flee-125 rows are certified optimal; the guide's rule
    regenerates every row with 8 or more balls."""
    table = rex_pkg.load_table("0.4503021240234375.txt")
    for n in range(8, 31):
        assert compact_rule(n) == table[n - 1][0], n
    assert compact_rule(7) != table[6][0]


def test_monte_carlo_simulator_is_independent():
    """faithful_sim must not import any part of the exact pipeline."""
    with open(os.path.join(HERE, "..", "faithful_sim.py")) as fh:
        tree = ast.parse(fh.read())
    imported = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            imported |= {a.name for a in node.names}
        elif isinstance(node, ast.ImportFrom):
            imported.add(node.module)
    assert not imported & {"exact_model", "belief_solver", "pattern_eval",
                           "mdp_solver"}, imported
