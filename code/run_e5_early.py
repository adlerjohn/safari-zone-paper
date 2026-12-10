"""Professor Rex's tables for *unbaited* Seaking and Parasect/Venomoth under
the true dynamics.

His Look-up Tables 4 (Seaking) and 5 (Parasect, Venomoth) in the PDF
(pp. 12-13) have 30 rows each.  Below a switch point the rows are bait-free
strings, transcribed below (they agree with rows 1-8 of
'FRLG OPTIMIZER/Seaking Early.txt' and rows 1-14 of
'FRLG OPTIMIZER/VenoSect_Early.txt' in his repository); from the switch
point on (n >= 9 for Seaking, n >= 15 for Parasect/Venomoth) they repeat
the rows of his flee-75 table (Look-up Table 6, vendored as
rex/patterns/0.250244140625.txt), which open with bait.

His guide restarts on every "watching": with Table 4/5 while the mon has
not been baited, with Table 6 once it has.  We key the restarts by catch
factor (F0 -> Table 4/5, 3 -> Table 6).  This is exactly his guide: the
bait-free strings never leave F0 at a "watching", and a baited line returns
to F0 only when anger wears off, which in his strings happens with one ball
left, where all three tables say RL.

For every n up to the certified horizon of run_e5.py this script evaluates
following his guide exactly and compares it with the certified optimum
V*(n, F0) from results/e5_<species>.json.  It also records how his V6
calculator values his strings and the certified ones (open loop).

Needs results/e5_parasect.json and results/e5_seaking.json (run_e5.py).
Writes results/e5_early.json.
Run from code/:  python3 run_e5_early.py   (about a minute)
"""
from __future__ import annotations

import importlib.util
import json
import os

import rex as rex_pkg
from exact_model import catch_factor_after_bait, catch_factor_init
from pattern_eval import PatternEvaluator

OUT = os.path.join(os.path.dirname(__file__), "..", "results")
N_TABLE = 30

# Bait-free rows of his Look-up Tables 4 and 5 (row n has n balls).
SEAKING_EARLY = ["RL", "RLL"] + ["L" * (n - 2) + "RLL" for n in range(3, 9)]
VENOSECT_EARLY = ["RL", "RLL"] + ["L" * (n - 3) + "RLLL" for n in range(3, 15)]

# key: (results file key, catch rate, safari flee rate, bait-free rows)
SPECIES = {
    "seaking": (60, 75, SEAKING_EARLY),
    "parasect": (75, 75, VENOSECT_EARLY),
}


def _load_v6():
    spec = importlib.util.spec_from_file_location(
        "rex_v6", os.path.join(os.path.dirname(__file__), "rex",
                               "frlg_safari_zone_calculator_v6.py"))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def analyse(key: str, v6) -> dict:
    cr, fr, early = SPECIES[key]
    assert all(p.count("L") == n for n, p in enumerate(early, 1))
    with open(os.path.join(OUT, f"e5_{key}.json")) as fh:
        e5 = json.load(fh)
    f0, fb = catch_factor_init(cr), catch_factor_after_bait(catch_factor_init(cr))
    H = e5["horizon"]
    certified = e5["tables"][str(f0)]

    table6 = [r[0] for r in rex_pkg.load_table("0.250244140625.txt")]
    unbaited = early + table6[len(early):]          # his Table 4 / 5
    guide = {}
    for b in range(1, N_TABLE + 1):
        guide[(b, f0)] = unbaited[b - 1]
        guide[(b, fb)] = table6[b - 1]

    ev = PatternEvaluator(cr, fr, "corrected")
    rows = []
    for b in range(1, H + 1):
        rex_pat = unbaited[b - 1]
        opt = certified[str(b)]
        rex_true = float(ev.eval_string(rex_pat, b, F=f0, table=guide))
        rows.append({
            "balls": b,
            "bait_free": b <= len(early),
            "rex_pattern": rex_pat,
            "rex_true": rex_true,
            "rex_v6": v6.pattern_odds_catch(rex_pat, 0, cr, fr, False)[0],
            "opt_pattern": opt["pattern"],
            "opt_value": opt["value"],
            "opt_v6": v6.pattern_odds_catch(opt["pattern"], 0, cr, fr, False)[0],
            "match": rex_pat == opt["pattern"],
            "loss_pp": (opt["value"] - rex_true) * 100,
        })
    free = [r for r in rows if r["bait_free"]]
    wrong = [r for r in free if not r["match"]]
    opt_switch = next(r["balls"] for r in rows
                      if r["opt_pattern"].startswith("T"))
    assert all(r["opt_pattern"].startswith("T") for r in rows[opt_switch - 1:])
    # below the switch the optimum is RL, then L^(n-2) RLL (paper, Sec. 8)
    assert all(r["opt_pattern"] == ("RL" if r["balls"] == 1 else
                                    "L" * (r["balls"] - 2) + "RLL")
               for r in rows[:opt_switch - 1])
    out = {
        "name": e5["name"], "catch_rate": cr, "flee_rate": fr,
        "base_factor": f0, "horizon": H,
        "bait_free_rows": len(early),
        "rex_switch_to_bait": len(early) + 1,
        "opt_switch_to_bait": opt_switch,
        "bait_free_matches": sum(r["match"] for r in free),
        "bait_free_max_loss_pp": max(r["loss_pp"] for r in free),
        "max_loss_pp": max(r["loss_pp"] for r in rows),
        "rows": rows,
    }
    if wrong:
        hi = max(wrong, key=lambda r: r["loss_pp"])
        lo = min(wrong, key=lambda r: r["loss_pp"])
        out.update({"wrong_first": min(r["balls"] for r in wrong),
                    "wrong_last": max(r["balls"] for r in wrong),
                    "wrong_max_loss_pp": hi["loss_pp"],
                    "wrong_max_loss_balls": hi["balls"],
                    "wrong_min_loss_pp": lo["loss_pp"],
                    "wrong_min_loss_balls": lo["balls"]})
    print(f"{e5['name']}: bait-free rows 1-{len(early)} "
          f"({out['bait_free_matches']} optimal), switch to bait at "
          f"{out['rex_switch_to_bait']} (optimum: {opt_switch}), "
          f"max loss {out['max_loss_pp']:.4f} pp", flush=True)
    return out


def main() -> None:
    v6 = _load_v6()
    res = {key: analyse(key, v6) for key in SPECIES}
    with open(os.path.join(OUT, "e5_early.json"), "w") as fh:
        json.dump(res, fh, indent=1)


if __name__ == "__main__":
    main()
