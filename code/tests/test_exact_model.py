"""Unit tests for the exact primitives against every published reference
value: the PDF (KANTO SAFARI ZONE RESEARCH v6.0b), Professor Rex's V6
calculator, and the pret/pokefirered integer formulas."""
import os
import sys
import importlib.util
from fractions import Fraction

sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))

import exact_model as em
from pattern_eval import PatternEvaluator


def _load_rex():
    spec = importlib.util.spec_from_file_location(
        "rex_v6", os.path.join(os.path.dirname(__file__), "..", "rex",
                               "frlg_safari_zone_calculator_v6.py"))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


REX = _load_rex()

# PDF page 2 table: base catch rate -> (catch factor, safari catch rate)
PDF_FACTOR_TABLE = {
    30: (2, 25), 45: (3, 38), 60: (4, 51), 75: (5, 63), 90: (7, 89),
    120: (9, 114), 190: (14, 178), 225: (17, 216), 235: (18, 229),
    255: (20, 255),
}


def test_factor_conversion_table():
    for rate, (factor, safari_rate) in PDF_FACTOR_TABLE.items():
        assert em.catch_factor_init(rate) == factor
        assert em.safari_catch_rate(factor) == safari_rate


def test_nested_floor_equals_single_floor():
    # floor(floor(x*100/255)/5) == floor(x*100/1275) for all byte rates
    for rate in range(256):
        assert em.catch_factor_init(rate) == (rate * 100 // 255) // 5


def test_bait_rock_factor_rules():
    # bait halves down to the floor of 3 (as in the PDF's example):
    # 20 -> 10 -> 5 -> 3 -> 3, then rock -> 6
    f = 20
    chain = []
    for _ in range(4):
        f = em.catch_factor_after_bait(f)
        chain.append(f)
    assert chain == [10, 5, 3, 3]
    assert em.catch_factor_after_rock(3) == 6
    # Chansey's boost: 2 -> 3
    assert em.catch_factor_after_bait(2) == 3
    # cap at 20
    assert em.catch_factor_after_rock(16) == 20
    assert em.catch_factor_after_rock(20) == 20


def test_catch_probabilities_match_pdf():
    # PDF quotes: 4.9%, 8.09%, 10.66%, 12.33%, 16.78%, 23.42%, 50.28%
    assert round(float(em.catch_prob(2)) * 100, 1) == 4.9
    assert round(float(em.catch_prob(3)) * 100, 2) == 8.09
    assert round(float(em.catch_prob(4)) * 100, 2) == 10.66
    assert round(float(em.catch_prob(5)) * 100, 2) == 12.33
    assert round(float(em.catch_prob(20)) * 100, 2) == 50.28
    # exact spreadsheet values from the PDF's Brock-strat page
    assert abs(float(em.catch_prob(3)) - 0.08090370382) < 5e-12
    assert abs(float(em.catch_prob(6)) - 0.1677555206) < 5e-11


def test_flee_probabilities_match_pdf():
    esc = em.escape_factor_init(125)
    assert esc == 9
    assert em.flee_prob(esc, em.WATCHING) == Fraction(29511, 65536)
    assert em.flee_prob(esc, em.EATING) == Fraction(6560, 65536)
    assert em.flee_prob(esc, em.ANGRY) == Fraction(58986, 65536)
    # PDF: 45.0302%, ~10.01%, 90.0055% and the file name constant
    assert float(em.flee_prob(esc, em.WATCHING)) == 0.4503021240234375
    # minimums: escape factor floors at 2 on encounter, 1 while eating
    assert em.escape_factor_init(25) == 2
    assert em.flee_rate_used(2, em.EATING) == 1


def test_roll_distribution_sums_to_one():
    assert sum(em.ROLL_DIST.values()) == 1
    assert em.ROLL_DIST[2] == Fraction(13108, 65536)


def test_primitives_match_rex_simulator():
    assert abs(REX.calculate_catch_rate(30, 0, 0) - float(em.catch_prob(2))) < 1e-15
    assert abs(REX.calculate_catch_rate(30, 0, 1) - float(em.catch_prob(3))) < 1e-15
    assert abs(REX.calculate_flee_rate(125, False, False)
               - float(em.flee_prob(9, em.WATCHING))) < 1e-15
    assert abs(REX.calculate_flee_rate(125, False, True)
               - float(em.flee_prob(9, em.EATING))) < 1e-15
    assert abs(REX.calculate_flee_rate(125, True, False)
               - float(em.flee_prob(9, em.ANGRY))) < 1e-15


def test_closed_forms_match_pattern_evaluator():
    ev = PatternEvaluator(30, 125, "corrected")
    assert em.balls_only_value(30, 2, 9) == ev.eval_string("L" * 30, 30)
    assert em.one_bait_then_balls_value(30, 30, 125) == \
        ev.eval_string("T" + "L" * 30, 30)
    # and the PDF's published per-encounter numbers
    assert round(float(em.balls_only_value(30, 2, 9)) * 100, 2) == 10.28
    assert round(float(em.one_bait_then_balls_value(30, 30, 125)) * 100, 2) == 15.91


def test_pattern_evaluator_matches_rex_simulator_r0():
    ev = PatternEvaluator(30, 125, "corrected")
    for pattern in ("L" * 30, "T" + "L" * 30, "TTLLLTLLTLLLRL", "TLRL",
                    "TTLLLLRL"):
        rex_val = REX.pattern_odds_catch(pattern, 0, 30, 125)[0]
        ours = float(ev.eval_string(pattern, pattern.count("L")))
        assert abs(rex_val - ours) < 1e-12, pattern


def test_rex_model_vs_corrected_differ_only_after_rock_expiry():
    # Patterns ending in R + single ball: models agree exactly.
    ev_c = PatternEvaluator(30, 125, "corrected")
    ev_r = PatternEvaluator(30, 125, "rex")
    agree = "TTLLTLLLRL"
    assert float(ev_c.eval_string(agree, agree.count("L"))) == \
        float(ev_r.eval_string(agree, agree.count("L")))
    # Two balls after the rock: anger can expire -> models must differ.
    differ = "TTLLTLLLRLL"
    assert ev_c.eval_string(differ, differ.count("L")) != \
        ev_r.eval_string(differ, differ.count("L"))
