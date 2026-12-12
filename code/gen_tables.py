"""Generate LaTeX tables and macros for the paper from results/*.json.

Inputs : results/results.json (run_results.py, required)
         results/optimum_30_exact_rational.txt (run_results.py, required)
         results/mc_confirmation.json (mc_confirm.py, optional)
         results/lcg_check.json (lcg_check.py, optional)
Outputs: paper/generated/*.tex
"""
import json
import os

OUT = os.path.join(os.path.dirname(__file__), "..", "results")
PAPER = os.path.join(os.path.dirname(__file__), "..", "paper", "generated")


def pct(x, digits=4):
    return f"{float(x)*100:.{digits}f}"


def sci(x: float) -> str:
    """LaTeX scientific notation, e.g. $5.6\\times10^{-17}$."""
    if x == 0:
        return "$0$"
    m, e = f"{x:.1e}".split("e")
    return f"${m}\\times10^{{{int(e)}}}$"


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
        # search accounting and the cost of checking (Section 6)
        macro(fh, "watchingContexts", f"{p['watching_contexts']:,}")
        macro(fh, "actionsTotal", f"{p['actions_total']:,}")
        macro(fh, "actionsExact", f"{p['actions_exact']:,}")
        macro(fh, "actionsPruned", f"{p['actions_pruned']:,}")
        macro(fh, "actionsCut", f"{p['actions_cycles_cut'] + p['actions_self_loops']:,}")
        macro(fh, "pomdpSolveSeconds", f"{round(p['solve_seconds']):,}")
        macro(fh, "pomdpVerifySeconds", f"{round(p['verify_seconds']):,}")
        macro(fh, "verifyPercent",
              round(100 * p["verify_seconds"] / p["solve_seconds"]))
        assert p["table_eval_equal"]
        macro(fh, "tableEvalStates", f"{p['table_eval_states']:,}")
        macro(fh, "tableEvalSeconds", f"{p['table_eval_seconds']:.2f}")
        macro(fh, "pipelineMinutes", round(res["total_seconds"] / 60))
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


def main() -> None:
    os.makedirs(PAPER, exist_ok=True)
    with open(os.path.join(OUT, "results.json")) as fh:
        res = json.load(fh)
    split_n = policy_tables(res)
    bench_macros(res, split_n)
    headline_macros(res)
    mc_macros()
    lcg_macros()
    print("tables written to", PAPER)


if __name__ == "__main__":
    main()
