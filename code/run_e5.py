"""E5: Professor Rex's tables for the other species, under the true dynamics.

Rex's V6 calculator represents the rock as a boolean flag: a second rock
costs a flee roll but never doubles the catch factor again (and, having no
rock counter, the calculator never lets anger wear off).  This script
re-solves the exact POMDP for the species covered by his non-Chansey tables
(including the five other flee-125 species, for which he prescribes his
Chansey table for baited mons) and

  * compares his tables row by row with the certified optimal strings, up to
    a per-species horizon H (the exact search grows roughly 1.8-2x per ball
    level for the flee-75 and flee-100 species, so the full 30-ball horizon
    is out of reach of this pure-Python solver for them; H keeps each solve
    near Chansey's cost);
  * evaluates *following his table* (re-entering it by ball count on every
    "watching") exactly under the true dynamics;
  * beyond H, for the flee-75 table, evaluates exactly an explicit improved
    strategy -- Rex's string with its final RLL replaced by RLRL, restarting
    into the certified table -- which shows his rows are not optimal there
    either (a lower bound, not a certified optimum);
  * records the certified optimal lookup tables (all checkpoint contexts
    reachable from a fresh encounter with H balls) for the appendix.

Outputs results/e5_<species>.json.
Run from code/:  python3 run_e5.py [parasect] [seaking] [dratini] [dragonair]
(each species is independent, so they can run as parallel processes;
about 10-20 minutes and 2-4 GB each).
"""
from __future__ import annotations

import json
import os
import sys
import time

import importlib.util

import rex as rex_pkg
from belief_solver import BeliefSolver
from exact_model import catch_factor_after_bait, catch_factor_init
from pattern_eval import PatternEvaluator

OUT = os.path.join(os.path.dirname(__file__), "..", "results")
N_TABLE = 30

# key: (display name, catch rate, safari flee rate, Rex table file, horizon)
SPECIES = {
    "parasect": ("Parasect / Venomoth", 75, 75, "0.250244140625.txt", 24),
    "seaking": ("Seaking", 60, 75, "0.250244140625.txt", 24),
    "dratini": ("Dratini", 45, 100, "0.350341796875.txt", 22),
    # Rex's flee-125 table, which he also prescribes for these species
    # (catch 45, so F0 = 3); the search is as cheap as Chansey's
    "dragonair": ("Dragonair, Kangaskhan, Pinsir, Scyther, Tauros", 45, 125,
                  "0.4503021240234375.txt", 30),
}


def _load_v6():
    spec = importlib.util.spec_from_file_location(
        "rex_v6", os.path.join(os.path.dirname(__file__), "rex",
                               "frlg_safari_zone_calculator_v6.py"))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def improve(pattern: str) -> str:
    """Rex's string with a second rock before the final ball."""
    return pattern[:-3] + "RLRL" if pattern.endswith("RLL") else pattern


def analyse(key: str, v6) -> dict:
    name, cr, fr, table_file, H = SPECIES[key]
    t0 = time.time()
    solver = BeliefSolver(cr, fr, H)
    solver.solve()
    t_solve = time.time() - t0
    violations = solver.verify()
    t_verify = time.time() - t0 - t_solve
    assert violations == 0, f"Bellman certificate failed for {name}"

    f0 = catch_factor_init(cr)
    fb = catch_factor_after_bait(f0)
    rex_rows = rex_pkg.load_table(table_file)
    # Rex's guide: the table is indexed by ball count only
    rex_policy = {(b, F): rex_rows[b - 1][0]
                  for b in range(1, N_TABLE + 1) for F in solver.factors}
    ev = PatternEvaluator(cr, fr, "corrected")
    ev_rex = PatternEvaluator(cr, fr, "rex")

    rows = []
    for b in range(1, H + 1):
        rex_pat, rex_pub, _ = rex_rows[b - 1]
        opt_pat = solver.stretch_string(b, fb)
        opt_val = solver.vwatch[(b, fb)]
        rex_true = ev.eval_string(rex_pat, b, F=fb, table=rex_policy)
        rows.append({
            "balls": b,
            "rex_pattern": rex_pat,
            "rex_published": rex_pub,
            "rex_true": float(rex_true),
            # Rex's string played open loop (no restarts), true dynamics
            "rex_true_open_loop": float(ev.eval_string(rex_pat, b, F=fb)),
            "opt_pattern": opt_pat,
            "opt_value": float(opt_val),
            "match": rex_pat == opt_pat,
            "gain_pp": float(opt_val - rex_true) * 100,
            # how Rex's own model values the optimal string (open loop)
            "opt_under_rex_model": float(ev_rex.eval_string(opt_pat, b,
                                                            baited=True)),
        })

    contexts = solver.checkpoint_contexts(H, f0)
    factors = sorted({F for _, F in contexts})
    tables = {str(F): {str(b): {"pattern": solver.stretch_string(b, F),
                                "value": float(solver.vwatch[(b, F)])}
                       for b in range(1, H + 1)}
              for F in factors}
    out = {
        "name": name, "catch_rate": cr, "flee_rate": fr,
        "base_factor": f0, "baited_factor": fb, "rex_table": table_file,
        "horizon": H,
        "belief_states": len(solver.memo), "bellman_violations": violations,
        "solve_seconds": round(t_solve, 1),
        "verify_seconds": round(t_verify, 1),
        "rows": rows,
        "n_match": sum(r["match"] for r in rows),
        "max_gain_pp": max(r["gain_pp"] for r in rows),
        "min_gain_pp": min(r["gain_pp"] for r in rows),
        "max_abs_published_vs_opt": max(abs(r["rex_published"] - r["opt_value"])
                                        for r in rows),
        "fresh_H_opt": float(solver.vwatch[(H, f0)]),
        "fresh_H_rex_true": float(ev.eval_string(rex_rows[H - 1][0], H, F=f0,
                                                 table=rex_policy)),
        "checkpoint_factors": factors,
        "tables": tables,
        "v6_on_opt": {str(b): v6.pattern_odds_catch(
            rows[b - 1]["opt_pattern"], 0, cr, fr, True)[0] for b in (1, 2)},
        "v6_on_rex": {str(b): v6.pattern_odds_catch(
            rows[b - 1]["rex_pattern"], 0, cr, fr, True)[0] for b in (1, 2)},
    }

    # beyond the horizon: explicit improvement of Rex's flee-75 rows
    if any(r[0].endswith("RLL") for r in rex_rows[H:]):
        hybrid = {}
        for b in range(1, N_TABLE + 1):
            for F in solver.factors:
                hybrid[(b, F)] = (solver.stretch_string(b, F) if b <= H
                                  else improve(rex_rows[b - 1][0]))
        ext = []
        for b in range(H + 1, N_TABLE + 1):
            rex_pat = rex_rows[b - 1][0]
            imp = improve(rex_pat)
            v_imp = ev.eval_string(imp, b, F=fb, table=hybrid)
            v_rex = ev.eval_string(rex_pat, b, F=fb, table=rex_policy)
            ext.append({"balls": b, "rex_pattern": rex_pat,
                        "rex_published": rex_rows[b - 1][1],
                        "rex_true": float(v_rex),
                        "improved_pattern": imp,
                        "improved_value": float(v_imp),
                        "gain_pp": float(v_imp - v_rex) * 100})
        out["beyond_horizon"] = ext
        out["beyond_min_gain_pp"] = min(r["gain_pp"] for r in ext)
        out["beyond_max_gain_pp"] = max(r["gain_pp"] for r in ext)
        out["fresh_30_improved"] = float(ev.eval_string(
            hybrid[(N_TABLE, f0)], N_TABLE, F=f0, table=hybrid))
        out["fresh_30_rex_true"] = float(ev.eval_string(
            rex_rows[N_TABLE - 1][0], N_TABLE, F=f0, table=rex_policy))

    print(f"{name}: horizon {H}, {out['n_match']}/{H} rows match, gain "
          f"{out['min_gain_pp']:.4f}..{out['max_gain_pp']:.4f} pp, "
          f"{len(solver.memo):,} states, solve {t_solve:.0f}s, "
          f"verify {t_verify:.0f}s", flush=True)
    return out


def main(keys: list[str]) -> None:
    v6 = _load_v6()
    for key in keys:
        res = analyse(key, v6)
        with open(os.path.join(OUT, f"e5_{key}.json"), "w") as fh:
            json.dump(res, fh, indent=1)


if __name__ == "__main__":
    main(sys.argv[1:] or list(SPECIES))
