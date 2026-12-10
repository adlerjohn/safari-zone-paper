"""Tests for the exact replica of Rex's calculator model (E2-E4), the
strict certificate, the compact catch rule, and Monte Carlo independence."""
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
    """750 random Chansey patterns, including multi-rock and bait-after-rock
    lines, each evaluated baited and unbaited (1,500 comparisons)."""
    rng = random.Random(1)
    worst = 0.0
    ev = PatternEvaluator(30, 125, "rex")
    for _ in range(750):
        n_balls = rng.randint(1, 6)
        p = list("L" * n_balls)
        for _ in range(rng.randint(0, 7)):
            p.insert(rng.randint(0, len(p)), rng.choice("TR"))
        p = "".join(p)
        for baited in (False, True):
            a = V6.pattern_odds_catch(p, 0, 30, 125, baited)[0]
            b = float(ev.eval_string(p, n_balls, baited=baited))
            worst = max(worst, abs(a - b))
    assert worst < 1e-14, worst


def test_v6_ignores_second_rock_doubling():
    """E4: V6 charges a second rock its angry flee roll but does not double
    the catch factor again (6 -> 12), so it undervalues RRL.  For Chansey
    the second rock loses either way, so the error never matters."""
    ev_c = PatternEvaluator(30, 125, "corrected")
    v6_rrl = V6.pattern_odds_catch("RRL", 0, 30, 125, True)[0]
    true_rrl = ev_c.eval_string("RRL", 1, F=3)
    assert v6_rrl < true_rrl
    assert true_rrl < ev_c.eval_string("RL", 1, F=3)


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
