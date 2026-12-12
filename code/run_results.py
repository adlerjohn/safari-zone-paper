"""Run the complete analysis pipeline and save all paper numbers.

Outputs:
    results/results.json   - every number used in the paper (exact decimals)
    results/optimal_policy.json - the certified optimal lookup table
    results/numbers.tex    - LaTeX macros for the paper

Run from the code/ directory:  python3 run_results.py
"""
from __future__ import annotations

import json
import os
import time
from fractions import Fraction

from exact_model import (
    ANGRY, EATING, WATCHING, CHANSEY_CATCH_RATE, CHANSEY_FLEE_RATE,
    balls_only_value, ball_odds, catch_factor_init, catch_prob,
    escape_factor_init, flee_prob, flee_rate_used, one_bait_then_balls_value,
    reachable_factors, safari_catch_rate, shake_threshold,
)
from mdp_solver import FullObsMDP, S
from belief_solver import BeliefSolver, ZERO, throw_update
from pattern_eval import PatternEvaluator

OUT = os.path.join(os.path.dirname(__file__), "..", "results")
N_BALLS = 30


def dec(x: Fraction, digits: int = 15) -> str:
    """Exact decimal expansion of a Fraction, `digits` places."""
    sign = "-" if x < 0 else ""
    x = abs(x)
    ip = int(x)
    rem = x - ip
    out = []
    for _ in range(digits):
        rem *= 10
        d = int(rem)
        out.append(str(d))
        rem -= d
    return f"{sign}{ip}." + "".join(out)


def compact_rule(n: int) -> str:
    """The practical rule stated in the paper's catch guide: open with two
    baits; then, after each bait, if five or fewer balls remain throw them
    all with the rock just before the last one, otherwise throw the next run
    of balls (three, two, three, two, ...) and bait again."""
    out, left, run = "TT", n, 3
    while left > 5:
        out += "L" * run + "T"
        left -= run
        run = 5 - run
    return out + "L" * (left - 1) + "RL"


def main() -> None:
    os.makedirs(OUT, exist_ok=True)
    res: dict = {}
    t_start = time.time()

    # ------------------------------------------------------------------
    # 1. Primitives
    # ------------------------------------------------------------------
    base_f = catch_factor_init(CHANSEY_CATCH_RATE)
    esc = escape_factor_init(CHANSEY_FLEE_RATE)
    res["primitives"] = {
        "base_catch_factor": base_f,
        "escape_factor": esc,
        "factors": {},
        "flee": {},
    }
    for F in reachable_factors(CHANSEY_CATCH_RATE):
        c = catch_prob(F)
        res["primitives"]["factors"][F] = {
            "safari_catch_rate": safari_catch_rate(F),
            "odds": ball_odds(F),
            "shake_threshold": shake_threshold(ball_odds(F)),
            "catch_prob": dec(c),
            "catch_prob_frac": f"{c.numerator}/{c.denominator}",
        }
    for mode in (WATCHING, EATING, ANGRY):
        f = flee_prob(esc, mode)
        res["primitives"]["flee"][mode] = {
            "nominal_pct": flee_rate_used(esc, mode) * 5,
            "prob": dec(f),
            "prob_frac": f"{f.numerator}/{f.denominator}",
        }

    # ------------------------------------------------------------------
    # 2. Closed-form benchmark policies
    # ------------------------------------------------------------------
    res["closed_form"] = {
        "balls_only_30": dec(balls_only_value(N_BALLS, base_f, esc)),
        "one_bait_then_30_balls": dec(
            one_bait_then_balls_value(N_BALLS, CHANSEY_CATCH_RATE,
                                      CHANSEY_FLEE_RATE)),
    }

    # ------------------------------------------------------------------
    # 3. Full-observation MDP (upper bound)
    # ------------------------------------------------------------------
    print("solving full-observation MDP ...")
    full = FullObsMDP(CHANSEY_CATCH_RATE, CHANSEY_FLEE_RATE, N_BALLS)
    full.solve()
    res["full_obs"] = {
        "optimum_30": dec(full.V[N_BALLS][full.start_state()]),
        "per_balls": {b: dec(full.V[b][full.start_state()])
                      for b in range(1, N_BALLS + 1)},
    }

    # ------------------------------------------------------------------
    # 4. Exact POMDP optimum (the paper's main result)
    # ------------------------------------------------------------------
    print("solving observable POMDP (exact branch-and-bound DP) ...")
    t0 = time.time()
    solver = BeliefSolver(CHANSEY_CATCH_RATE, CHANSEY_FLEE_RATE, N_BALLS,
                          full=full)
    solver.solve(verbose=True)
    t_solve = time.time() - t0
    violations = solver.verify()
    t_verify = time.time() - t0 - t_solve
    v_opt = solver.vwatch[(N_BALLS, base_f)]
    res["pomdp"] = {
        "optimum_30": dec(v_opt, 30),
        "optimum_30_float": float(v_opt),
        "bellman_violations": violations,
        "belief_states": len(solver.memo),
        "solve_seconds": round(t_solve, 1),
        "verify_seconds": round(t_verify, 1),
        "checkpoint_factors": sorted({F for _, F in
                                      solver.checkpoint_contexts(N_BALLS, base_f)}),
        "equal_F2_F3": [b for b in range(1, N_BALLS + 1)
                        if solver.vwatch[(b, 2)] == solver.vwatch[(b, 3)]],
        "vwatch_F2": {b: dec(solver.vwatch[(b, 2)])
                      for b in range(1, N_BALLS + 1)},
        "vwatch_F3": {b: dec(solver.vwatch[(b, 3)])
                      for b in range(1, N_BALLS + 1)},
        "strings_F2": {b: solver.stretch_string(b, 2)
                       for b in range(1, N_BALLS + 1)},
        "strings_F3": {b: solver.stretch_string(b, 3)
                       for b in range(1, N_BALLS + 1)},
    }
    assert violations == 0, "Bellman certificate failed"
    # search accounting: every action at every stored state (belief states
    # and watching contexts) was evaluated exactly or eliminated with proof
    st = solver.stats
    n_watch = sum(1 for (b, _) in solver.vwatch if b > 0)
    assert st["nodes"] == len(solver.memo)
    assert (st["exact"] + st["pruned"] + st["cycles_cut"] + st["self_loops"]
            == 3 * (len(solver.memo) + n_watch)), st
    res["pomdp"].update({
        "watching_contexts": n_watch,
        "actions_total": 3 * (len(solver.memo) + n_watch),
        "actions_exact": st["exact"],
        "actions_pruned": st["pruned"],
        "actions_cycles_cut": st["cycles_cut"],
        "actions_self_loops": st["self_loops"],
    })
    # check the optimal play directly: evaluate the published table (one
    # column per checkpoint factor optimal play reaches) exactly, with
    # restart-on-watching semantics; a missing column raises KeyError
    t1 = time.time()
    pub = {(b, F): solver.stretch_string(b, F)
           for b in range(1, N_BALLS + 1)
           for F in res["pomdp"]["checkpoint_factors"]}
    ev_pub = PatternEvaluator(CHANSEY_CATCH_RATE, CHANSEY_FLEE_RATE,
                              "corrected")
    v_pub = ev_pub.eval_string(pub[(N_BALLS, base_f)], N_BALLS, F=base_f,
                               table=pub)
    t_pub = time.time() - t1
    assert v_pub == v_opt, "published table does not attain the optimum"
    res["pomdp"].update({
        "table_eval_equal": v_pub == v_opt,
        "table_eval_states": len(ev_pub._memo),
        "table_eval_seconds": round(t_pub, 3),
    })
    for F in (2, 3):
        res["pomdp"][f"compact_rule_holds_F{F}"] = [
            b for b in range(1, N_BALLS + 1)
            if compact_rule(b) == res["pomdp"][f"strings_F{F}"][b]]
    # exact rational of the headline number
    with open(os.path.join(OUT, "optimum_30_exact_rational.txt"), "w") as fh:
        fh.write(f"{v_opt.numerator}\n/\n{v_opt.denominator}\n")

    # full optimal lookup table (all factors, in case of odd lines of play)
    table = {}
    for b in range(1, N_BALLS + 1):
        for F in solver.factors:
            table[f"{b},{F}"] = solver.stretch_string(b, F)
    with open(os.path.join(OUT, "optimal_policy.json"), "w") as fh:
        json.dump(table, fh, indent=1)

    # ------------------------------------------------------------------
    # 5. Benchmarks against Professor Rex's V6 calculator and tables
    # ------------------------------------------------------------------
    print("benchmarking against Rex's V6 calculator ...")
    import rex as rex_pkg
    rex_v6 = rex_pkg.load_v6()

    bench: dict = {}
    # 5a. primitive agreement
    bench["rex_catch_unbaited"] = rex_v6.calculate_catch_rate(30, 0, 0)
    bench["rex_catch_baited"] = rex_v6.calculate_catch_rate(30, 0, 1)
    bench["rex_flee_watching"] = rex_v6.calculate_flee_rate(125, False, False)
    bench["rex_flee_eating"] = rex_v6.calculate_flee_rate(125, False, True)
    bench["rex_flee_angry"] = rex_v6.calculate_flee_rate(125, True, False)

    # 5b. whole-pattern agreement, no restarts (r=0)
    ev = PatternEvaluator(CHANSEY_CATCH_RATE, CHANSEY_FLEE_RATE, "corrected")
    ev_rex = PatternEvaluator(CHANSEY_CATCH_RATE, CHANSEY_FLEE_RATE, "rex")
    pats = {
        "balls_only": "L" * 30,
        "one_bait": "T" + "L" * 30,
        "rex_optimal_no_restart": res["pomdp"]["strings_F2"][30],
    }
    bench["patterns_r0"] = {}
    for name, p in pats.items():
        rex_val = rex_v6.pattern_odds_catch(p, 0, 30, 125)[0]
        ours = float(ev.eval_string(p, 30))
        bench["patterns_r0"][name] = {
            "pattern": p, "rex_sim": rex_val, "exact": ours,
            "abs_diff": abs(rex_val - ours),
        }

    # 5c. lookup-table (restart) policy: Rex's r=3 evaluation vs our exact
    cwd = os.getcwd()
    os.chdir(rex_pkg.PATTERN_DIR)
    try:
        rex_full = rex_v6.pattern_odds_catch(
            res["pomdp"]["strings_F2"][30], 3, 30, 125)[0]
    finally:
        os.chdir(cwd)
    bench["rex_sim_full_policy_r3"] = rex_full
    bench["exact_optimum"] = float(v_opt)
    bench["abs_diff_full_policy"] = abs(rex_full - float(v_opt))

    # 5d. string-by-string comparison with Rex's lookup tables
    flee125 = rex_pkg.load_table("0.4503021240234375.txt")
    early = rex_pkg.load_table("Chansey_Early.txt")
    cmp_rows = []
    for b in range(1, N_BALLS + 1):
        rex_pat, rex_val, _ = flee125[b - 1]
        ours_pat = res["pomdp"]["strings_F3"][b]
        ours_val = float(solver.vwatch[(b, 3)])
        cmp_rows.append({
            "balls": b, "rex_pattern": rex_pat, "our_pattern": ours_pat,
            "match": rex_pat == ours_pat,
            "rex_value": rex_val, "exact_value": ours_val,
            "abs_diff": abs(rex_val - ours_val),
        })
    bench["table2_flee125"] = cmp_rows
    cmp_rows = []
    for b in range(1, len(early) + 1):
        rex_pat, rex_val, _ = early[b - 1]
        ours_pat = res["pomdp"]["strings_F2"][b]
        ours_val = float(solver.vwatch[(b, 2)])
        cmp_rows.append({
            "balls": b, "rex_pattern": rex_pat, "our_pattern": ours_pat,
            "match": rex_pat == ours_pat,
            "rex_value": rex_val, "exact_value": ours_val,
            "abs_diff": abs(rex_val - ours_val),
        })
    bench["table1_chansey_early"] = cmp_rows

    # 5e. Brock-strat 3-ball comparison (from a known fully-stocked pile,
    # i.e. eating with counter 5, catch factor 3 -- the closest exact
    # analogue of Rex's "never stops eating" spreadsheet)
    pile5 = ((5, Fraction(1)),)
    brock = {}
    for name, p in (("LLL", "LLL"), ("LLRL", "LLRL"), ("LRLL", "LRLL"),
                    ("RLLL", "RLLL")):
        brock[name] = {
            "corrected": float(ev.eval_from_eating(p, 3, 3, pile5)),
            "rex_model": float(ev_rex.eval_from_eating(p, 3, 3, pile5)),
        }
    bench["brock_3balls_from_eating"] = brock

    res["benchmark"] = bench

    # ------------------------------------------------------------------
    # save
    # ------------------------------------------------------------------
    res["total_seconds"] = round(time.time() - t_start, 1)
    with open(os.path.join(OUT, "results.json"), "w") as fh:
        json.dump(res, fh, indent=1)
    write_tex(res)
    print(f"done in {res['total_seconds']}s -> {OUT}/results.json")


def write_tex(res: dict) -> None:
    """Emit LaTeX macros for the paper."""
    def r6(s: str | float) -> str:
        return f"{float(s)*100:.6f}"

    def r4(s: str | float) -> str:
        return f"{float(s)*100:.4f}"

    m = []
    p = res["primitives"]
    m.append(("BallsOnlyThirty", r4(res["closed_form"]["balls_only_30"])))
    m.append(("OneBaitThirty", r4(res["closed_form"]["one_bait_then_30_balls"])))
    m.append(("FullObsThirty", r4(res["full_obs"]["optimum_30"])))
    m.append(("PomdpThirty", r6(res["pomdp"]["optimum_30_float"])))
    m.append(("PomdpThirtyShort", r4(res["pomdp"]["optimum_30_float"])))
    m.append(("PomdpStates", f"{res['pomdp']['belief_states']:,}"))
    m.append(("CatchTwo", r4(p["factors"]["2"]["catch_prob"]
                             if "2" in p["factors"] else
                             p["factors"][2]["catch_prob"])))
    fac = {int(k): v for k, v in p["factors"].items()}
    m.append(("CatchThree", r4(fac[3]["catch_prob"])))
    m.append(("CatchSix", r4(fac[6]["catch_prob"])))
    flee = p["flee"]
    m.append(("FleeWatch", r4(flee["watching"]["prob"])))
    m.append(("FleeEat", r4(flee["eating"]["prob"])))
    m.append(("FleeAngry", r4(flee["angry"]["prob"])))
    out = os.path.join(OUT, "numbers.tex")
    with open(out, "w") as fh:
        for name, val in m:
            fh.write(f"\\newcommand{{\\num{name}}}{{{val}}}\n")


if __name__ == "__main__":
    import sys
    if "--tex-only" in sys.argv:
        with open(os.path.join(OUT, "results.json")) as fh:
            write_tex(json.load(fh))
        print("numbers.tex regenerated from cached results.json")
    else:
        main()
