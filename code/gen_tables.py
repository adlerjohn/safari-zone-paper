"""Generate LaTeX tables and macros for the paper from results/*.json.

Inputs : results/results.json (run_results.py, required)
         results/optimum_30_exact_rational.txt (run_results.py, required)
         results/e5_<species>.json (run_e5.py, required)
         results/e5_early.json (run_e5_early.py, required)
         results/mc_confirmation.json (mc_confirm.py, optional)
         results/lcg_check.json (lcg_check.py, optional)
Outputs: paper/generated/*.tex
"""
import json
import os

OUT = os.path.join(os.path.dirname(__file__), "..", "results")
PAPER = os.path.join(os.path.dirname(__file__), "..", "paper", "generated")

WORDS = {1: "One", 2: "Two", 3: "Three", 4: "Four", 5: "Five", 6: "Six",
         10: "Ten", 20: "Twenty", 30: "Thirty"}


def pct(x, digits=4):
    return f"{float(x)*100:.{digits}f}"


def sci(x: float) -> str:
    """LaTeX scientific notation, e.g. $5.6\\times10^{-17}$."""
    if x == 0:
        return "$0$"
    m, e = f"{x:.1e}".split("e")
    return f"${m}\\times10^{{{int(e)}}}$"


def short(pattern: str, keep: int = 9) -> str:
    """Typeset a pattern, eliding all but its last `keep` actions."""
    if len(pattern) <= keep + 2:
        return f"\\texttt{{{pattern}}}"
    return f"\\ldots\\texttt{{{pattern[-keep:]}}}"


def macro(fh, name: str, value) -> None:
    fh.write(f"\\newcommand{{\\{name}}}{{{value}}}\n")


def first_of_tail(ns: list[int], top: int) -> int:
    """Smallest m such that every n in m..top is in ns."""
    m = top
    while m - 1 in ns:
        m -= 1
    return m


def policy_tables(res: dict) -> None:
    """Chansey appendix: one column where both contexts agree, plus a small
    table for the ball counts where they differ."""
    p = res["pomdp"]
    same, diff = [], []
    for b in range(30, 0, -1):
        s2, s3 = p["strings_F2"][str(b)], p["strings_F3"][str(b)]
        v2, v3 = p["vwatch_F2"][str(b)], p["vwatch_F3"][str(b)]
        (same if (s2 == s3 and v2 == v3) else diff).append(b)
    assert diff == list(range(max(diff), 0, -1)), "contexts differ non-prefix"
    rows = [f"{b} & \\texttt{{{p['strings_F3'][str(b)]}}} & "
            f"{pct(p['vwatch_F3'][str(b)])} \\\\" for b in same]
    with open(os.path.join(PAPER, "table_policy.tex"), "w") as fh:
        fh.write("\\begin{longtable}{r l r}\n\\toprule\n"
                 "$n$ & $\\sigma_{n,2} = \\sigma_{n,3}$ & \\% \\\\\n"
                 "\\midrule\n\\endhead\n" + "\n".join(rows) +
                 "\n\\bottomrule\n\\end{longtable}\n")
    rows = [f"{b} & \\texttt{{{p['strings_F2'][str(b)]}}} & "
            f"{pct(p['vwatch_F2'][str(b)])} & "
            f"\\texttt{{{p['strings_F3'][str(b)]}}} & "
            f"{pct(p['vwatch_F3'][str(b)])} \\\\" for b in diff]
    with open(os.path.join(PAPER, "table_policy_early.tex"), "w") as fh:
        fh.write("\\begin{tabular}{r l r l r}\n\\toprule\n"
                 "$n$ & $\\sigma_{n,2}$ (unbaited) & \\% & "
                 "$\\sigma_{n,3}$ (baited) & \\% \\\\\n\\midrule\n" +
                 "\n".join(rows) + "\n\\bottomrule\n\\end{tabular}\n")
    return max(diff)


def bench_macros(res: dict, split_n: int) -> None:
    b125 = res["benchmark"]["table2_flee125"]
    early = res["benchmark"]["table1_chansey_early"]
    bn = res["benchmark"]
    r0 = bn["patterns_r0"]
    para = bn["parasect_rll"]
    p = res["pomdp"]
    with open(os.path.join(PAPER, "bench_summary.tex"), "w") as fh:
        macro(fh, "tableTwoMatches", sum(1 for r in b125 if r["match"]))
        macro(fh, "tableTwoMaxDiff", sci(max(r["abs_diff"] for r in b125)))
        macro(fh, "tableOneMatches", sum(1 for r in early if r["match"]))
        macro(fh, "tableOneRows", len(early))
        macro(fh, "tableOneMaxDiff", sci(max(r["abs_diff"] for r in early)))
        macro(fh, "rexSimFullPolicy", pct(bn["rex_sim_full_policy_r3"], 6))
        macro(fh, "fullPolicyDiff", sci(bn["abs_diff_full_policy"]))
        macro(fh, "ballsOnlyRexSim", pct(r0["balls_only"]["rex_sim"], 6))
        macro(fh, "maxRZeroDiff",
              sci(max(v["abs_diff"] for v in r0.values())))
        macro(fh, "rexPatNoRestart", pct(r0["rex_optimal_no_restart"]["exact"]))
        macro(fh, "paraRexModel", pct(para["rex_model_exact"]))
        macro(fh, "paraCorrected", pct(para["corrected_exact"]))
        macro(fh, "paraDiffPP",
              f"{(para['rex_model_exact'] - para['corrected_exact'])*100:.4f}")
        macro(fh, "paraSimVsModel",
              sci(abs(para["rex_sim_r0"] - para["rex_model_exact"])))
        for name, vals in bn["brock_3balls_from_eating"].items():
            macro(fh, f"brock{name}Corr", pct(vals["corrected"]))
            macro(fh, f"brock{name}Rex", pct(vals["rex_model"]))
        # solver facts
        macro(fh, "policySplitN", split_n)
        macro(fh, "equalFromN", first_of_tail(p["equal_F2_F3"], 30))
        macro(fh, "ruleFromN", first_of_tail(p["compact_rule_holds_F3"], 30))
        extra = [n for n in p["compact_rule_holds_F2"]
                 if n < first_of_tail(p["compact_rule_holds_F3"], 30)]
        macro(fh, "ruleAlsoUnbaited", ", ".join(map(str, extra)))
        macro(fh, "chanseyCheckpointFactors",
              "\\{" + ", ".join(map(str, p["checkpoint_factors"])) + "\\}")
        macro(fh, "pomdpSolveMinutes", round(p["solve_seconds"] / 60))
        macro(fh, "pomdpVerifyMinutes", round(p["verify_seconds"] / 60))
        macro(fh, "pipelineMinutes", round(res["total_seconds"] / 60))
        # audit E4
        a = res["audit"]
        macro(fh, "eFourRate", a["e4_angry_rate"])
        macro(fh, "eFourFrac", a["e4_angry_flee_frac"])
        macro(fh, "eFourPct", pct(a["e4_angry_flee"]))
        # relative improvement of the optimum over balls only
        rel = float(p["optimum_30_float"]) / float(
            res["closed_form"]["balls_only_30"]) - 1
        macro(fh, "relImprovement", f"{rel*100:.2f}")


def headline_macros(res: dict) -> None:
    with open(os.path.join(OUT, "optimum_30_exact_rational.txt")) as fh:
        num, _, den = fh.read().split("\n")[:3]
    with open(os.path.join(PAPER, "headline.tex"), "w") as fh:
        macro(fh, "optExactDecimal", res["pomdp"]["optimum_30"][:22])
        macro(fh, "optNumDigits", len(num))
        macro(fh, "optDenDigits", len(den))


def mc_macros() -> None:
    path = os.path.join(OUT, "mc_confirmation.json")
    if not os.path.exists(path):
        return
    with open(path) as fh:
        mc = json.load(fh)
    with open(os.path.join(PAPER, "mc.tex"), "w") as fh:
        macro(fh, "mcN", f"{mc['n']:,}")
        macro(fh, "mcEstimate", pct(mc["estimate"], 4))
        macro(fh, "mcSE", f"{mc['stderr']*100:.4f}")
        macro(fh, "mcZ", f"{mc['z']:+.2f}")


def lcg_macros() -> None:
    path = os.path.join(OUT, "lcg_check.json")
    if not os.path.exists(path):
        return
    with open(path) as fh:
        lcg = json.load(fh)
    with open(os.path.join(PAPER, "lcg.tex"), "w") as fh:
        for F, name in (("2", "Two"), ("3", "Three"), ("6", "Six")):
            macro(fh, f"lcgRel{name}", sci(lcg[F]["rel_diff"]))
        macro(fh, "lcgMaxRel", sci(max(abs(v["rel_diff"]) for v in lcg.values())))
        macro(fh, "lcgMaxAbs", sci(max(abs(v["abs_diff"]) for v in lcg.values())))


def e5_outputs() -> None:
    keys = {"parasect": "Parasect", "seaking": "Seaking", "dratini": "Dratini",
            "dragonair": "Dragonair"}
    e5 = {}
    for key in keys:
        with open(os.path.join(OUT, f"e5_{key}.json")) as fh:
            e5[key] = json.load(fh)
    from exact_model import ANGRY, catch_prob, escape_factor_init, flee_prob
    with open(os.path.join(PAPER, "e5.tex"), "w") as fh:
        for key, K in keys.items():
            d = e5[key]
            macro(fh, f"eFive{K}Horizon", d["horizon"])
            macro(fh, f"eFive{K}Match", d["n_match"])
            macro(fh, f"eFive{K}MinGain", f"{d['min_gain_pp']:.4f}")
            macro(fh, f"eFive{K}MaxGain", f"{d['max_gain_pp']:.4f}")
            macro(fh, f"eFive{K}MaxPubDiff", sci(d["max_abs_published_vs_opt"]))
            macro(fh, f"eFive{K}States", f"{d['belief_states']:,}")
            macro(fh, f"eFive{K}BaseF", d["base_factor"])
            macro(fh, f"eFive{K}Factors",
                  ", ".join(f"$\\sigma_{{n,{F}}}$" for F in d["checkpoint_factors"]))
            for b in (1, 2):
                r = d["rows"][b - 1]
                W = WORDS[b]
                macro(fh, f"eFive{K}{W}RexPub", pct(r["rex_published"]))
                macro(fh, f"eFive{K}{W}RexTrue", pct(r["rex_true"]))
                macro(fh, f"eFive{K}{W}RexOpen", pct(r["rex_true_open_loop"]))
                macro(fh, f"eFive{K}{W}Opt", pct(r["opt_value"]))
                macro(fh, f"eFive{K}{W}Gain", f"{r['gain_pp']:.4f}")
                macro(fh, f"eFive{K}{W}VSixOpt", pct(d["v6_on_opt"][str(b)]))
                macro(fh, f"eFive{K}{W}VSixRex", pct(d["v6_on_rex"][str(b)]))
            if "beyond_horizon" in d:
                macro(fh, f"eFive{K}BeyondMin", f"{d['beyond_min_gain_pp']:.5f}")
                macro(fh, f"eFive{K}BeyondMax", f"{d['beyond_max_gain_pp']:.5f}")
                macro(fh, f"eFive{K}FreshImp", pct(d["fresh_30_improved"]))
                macro(fh, f"eFive{K}FreshRex", pct(d["fresh_30_rex_true"]))
        macro(fh, "eFiveMinutes", round(max(
            (d["solve_seconds"] + d["verify_seconds"]) for d in e5.values()) / 60))
        # the second rock for the flee-75 species (E = 5)
        macro(fh, "eFiveCatchSix", pct(catch_prob(6), 1))
        macro(fh, "eFiveCatchTwelve", pct(catch_prob(12), 1))
        macro(fh, "eFiveFleeAngry", pct(flee_prob(escape_factor_init(75), ANGRY), 2))

    # body table: Rex vs optimal, flee-75 species, selected ball counts
    lines = []
    for key in ("parasect", "seaking"):
        d = e5[key]
        H = d["horizon"]
        lines.append(f"\\multicolumn{{6}}{{l}}{{\\emph{{{d['name']}}} "
                     f"(catch {d['catch_rate']}, flee {d['flee_rate']}; "
                     f"$F_0 = {d['base_factor']}$)}} \\\\")
        for b in (1, 2, 3, 4, 5, 6, 10, 20, H):
            r = d["rows"][b - 1]
            lines.append(
                f"{b} & {short(r['rex_pattern'])} "
                f"& {pct(r['rex_published'])} & {pct(r['rex_true'])} & "
                f"{short(r['opt_pattern'])} & {pct(r['opt_value'])} \\\\")
        r = d["beyond_horizon"][-1]
        lines.append(
            f"{r['balls']} & {short(r['rex_pattern'])} "
            f"& {pct(r['rex_published'])} & {pct(r['rex_true'])} & "
            f"{short(r['improved_pattern'])}$^\\dagger$ & "
            f"{pct(r['improved_value'])} \\\\")
        lines.append("\\midrule")
    lines.pop()
    with open(os.path.join(PAPER, "table_e5_compare.tex"), "w") as fh:
        fh.write("\\begin{tabular}{r l r r l r}\n\\toprule\n"
                 "$n$ & Rex's string & Rex (V6) & true & "
                 "certified optimal & true \\\\\n\\midrule\n" +
                 "\n".join(lines) + "\n\\bottomrule\n\\end{tabular}\n")

    # appendix: certified tables (all reachable checkpoint factors), plus
    # the improved (uncertified) rows beyond the horizon
    for key in ("parasect", "seaking"):
        d = e5[key]
        Fs = d["checkpoint_factors"]
        cols = "r" + " l r" * len(Fs)
        head = "$n$" + "".join(f" & $\\sigma_{{n,{F}}}$ & \\%" for F in Fs)
        rows = []
        for b in range(d["horizon"], 0, -1):
            cells = [str(b)]
            for F in Fs:
                t = d["tables"][str(F)][str(b)]
                cells += [f"\\texttt{{{t['pattern']}}}", pct(t["value"])]
            rows.append(" & ".join(cells) + " \\\\")
        with open(os.path.join(PAPER, f"table_e5_{key}.tex"), "w") as fh:
            fh.write(f"\\begin{{longtable}}{{{cols}}}\n\\toprule\n{head} \\\\\n"
                     "\\midrule\n\\endhead\n" + "\n".join(rows) +
                     "\n\\bottomrule\n\\end{longtable}\n")
        rows = [f"{r['balls']} & \\texttt{{{r['improved_pattern']}}} & "
                f"{pct(r['improved_value'])} & {pct(r['rex_true'])} \\\\"
                for r in reversed(d["beyond_horizon"])]
        with open(os.path.join(PAPER, f"table_e5_{key}_beyond.tex"), "w") as fh:
            fh.write("\\begin{tabular}{r l r r}\n\\toprule\n"
                     "$n$ & improved string (baited) & \\% & Rex's table \\% "
                     "\\\\\n\\midrule\n" + "\n".join(rows) +
                     "\n\\bottomrule\n\\end{tabular}\n")


def e5_early_macros() -> None:
    """Rex's tables for unbaited Seaking and Parasect/Venomoth."""
    with open(os.path.join(OUT, "e5_early.json")) as fh:
        early = json.load(fh)
    with open(os.path.join(PAPER, "e5early.tex"), "w") as fh:
        for key, K in (("seaking", "Seaking"), ("parasect", "Parasect")):
            d = early[key]
            macro(fh, f"eFiveEarly{K}Rows", d["bait_free_rows"])
            macro(fh, f"eFiveEarly{K}Matches", d["bait_free_matches"])
            macro(fh, f"eFiveEarly{K}Switch", d["rex_switch_to_bait"])
            macro(fh, f"eFiveEarly{K}OptSwitch", d["opt_switch_to_bait"])
            macro(fh, f"eFiveEarly{K}MaxLoss", f"{d['max_loss_pp']:.4f}")
            if "wrong_first" not in d:
                continue
            macro(fh, f"eFiveEarly{K}WrongFirst", d["wrong_first"])
            macro(fh, f"eFiveEarly{K}WrongLast", d["wrong_last"])
            macro(fh, f"eFiveEarly{K}WrongMaxLoss", f"{d['wrong_max_loss_pp']:.4f}")
            macro(fh, f"eFiveEarly{K}WrongMaxLossN", d["wrong_max_loss_balls"])
            macro(fh, f"eFiveEarly{K}WrongMinLoss", f"{d['wrong_min_loss_pp']:.4f}")
            macro(fh, f"eFiveEarly{K}WrongMinLossN", d["wrong_min_loss_balls"])
            r = d["rows"][d["wrong_max_loss_balls"] - 1]
            macro(fh, f"eFiveEarly{K}WorstRex", f"\\texttt{{{r['rex_pattern']}}}")
            macro(fh, f"eFiveEarly{K}WorstOpt", f"\\texttt{{{r['opt_pattern']}}}")
            macro(fh, f"eFiveEarly{K}WorstRexVSix", pct(r["rex_v6"]))
            macro(fh, f"eFiveEarly{K}WorstOptVSix", pct(r["opt_v6"]))
            macro(fh, f"eFiveEarly{K}WorstRexTrue", pct(r["rex_true"]))
            macro(fh, f"eFiveEarly{K}WorstOptTrue", pct(r["opt_value"]))


def main() -> None:
    os.makedirs(PAPER, exist_ok=True)
    with open(os.path.join(OUT, "results.json")) as fh:
        res = json.load(fh)
    split_n = policy_tables(res)
    bench_macros(res, split_n)
    headline_macros(res)
    mc_macros()
    lcg_macros()
    e5_outputs()
    e5_early_macros()
    print("tables written to", PAPER)


if __name__ == "__main__":
    main()
