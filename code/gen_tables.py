"""Generate LaTeX tables for the paper from results/results.json."""
import json
import os

OUT = os.path.join(os.path.dirname(__file__), "..", "results")
PAPER = os.path.join(os.path.dirname(__file__), "..", "paper", "generated")


def pct(x, digits=4):
    return f"{float(x)*100:.{digits}f}"


def main() -> None:
    os.makedirs(PAPER, exist_ok=True)
    with open(os.path.join(OUT, "results.json")) as fh:
        res = json.load(fh)

    # ------------------------------------------------------------------
    # Appendix: optimal lookup table, both contexts, all ball counts
    # ------------------------------------------------------------------
    rows = []
    for b in range(30, 0, -1):
        s2 = res["pomdp"]["strings_F2"][str(b)]
        s3 = res["pomdp"]["strings_F3"][str(b)]
        v2 = pct(res["pomdp"]["vwatch_F2"][str(b)])
        v3 = pct(res["pomdp"]["vwatch_F3"][str(b)])
        rows.append(f"{b} & \\texttt{{{s2}}} & {v2} & \\texttt{{{s3}}} & {v3} \\\\")
    with open(os.path.join(PAPER, "table_policy.tex"), "w") as fh:
        fh.write("\n".join(rows) + "\n")

    # ------------------------------------------------------------------
    # Benchmark: string-by-string agreement with Rex's lookup tables
    # ------------------------------------------------------------------
    b125 = res["benchmark"]["table2_flee125"]
    n_match = sum(1 for r in b125 if r["match"])
    max_dv = max(r["abs_diff"] for r in b125)
    early = res["benchmark"]["table1_chansey_early"]
    n_match_e = sum(1 for r in early if r["match"])
    max_dv_e = max(r["abs_diff"] for r in early)
    with open(os.path.join(PAPER, "bench_summary.tex"), "w") as fh:
        fh.write(f"\\newcommand{{\\tableTwoMatches}}{{{n_match}}}\n")
        fh.write(f"\\newcommand{{\\tableTwoMaxDiff}}{{{max_dv:.1e}}}\n")
        fh.write(f"\\newcommand{{\\tableOneMatches}}{{{n_match_e}}}\n")
        fh.write(f"\\newcommand{{\\tableOneMaxDiff}}{{{max_dv_e:.1e}}}\n")
        bn = res["benchmark"]
        fh.write(f"\\newcommand{{\\rexSimFullPolicy}}"
                 f"{{{pct(bn['rex_sim_full_policy_r3'], 6)}}}\n")
        fh.write(f"\\newcommand{{\\fullPolicyDiff}}"
                 f"{{{bn['abs_diff_full_policy']:.1e}}}\n")
        r0 = bn["patterns_r0"]
        fh.write(f"\\newcommand{{\\ballsOnlyRexSim}}"
                 f"{{{pct(r0['balls_only']['rex_sim'], 6)}}}\n")
        fh.write(f"\\newcommand{{\\maxRZeroDiff}}"
                 f"{{{max(v['abs_diff'] for v in r0.values()):.1e}}}\n")
        fh.write(f"\\newcommand{{\\rexPatNoRestart}}"
                 f"{{{pct(r0['rex_optimal_no_restart']['exact'])}}}\n")
        para = bn["parasect_rll"]
        fh.write(f"\\newcommand{{\\paraRexModel}}"
                 f"{{{pct(para['rex_model_exact'])}}}\n")
        fh.write(f"\\newcommand{{\\paraCorrected}}"
                 f"{{{pct(para['corrected_exact'])}}}\n")
        fh.write(f"\\newcommand{{\\paraDiffPP}}"
                 f"{{{(para['rex_model_exact']-para['corrected_exact'])*100:.4f}}}\n")
        fh.write(f"\\newcommand{{\\paraSimVsModel}}"
                 f"{{{abs(para['rex_sim_r0']-para['rex_model_exact']):.1e}}}\n")
        brock = bn["brock_3balls_from_eating"]
        for name, vals in brock.items():
            fh.write(f"\\newcommand{{\\brock{name}Corr}}"
                     f"{{{pct(vals['corrected'])}}}\n")
            fh.write(f"\\newcommand{{\\brock{name}Rex}}"
                     f"{{{pct(vals['rex_model'])}}}\n")

    # ------------------------------------------------------------------
    # Headline decimal (30 digits) + rational size
    # ------------------------------------------------------------------
    with open(os.path.join(OUT, "optimum_30_exact_rational.txt")) as fh:
        num, _, den = fh.read().split("\n")[:3]
    with open(os.path.join(PAPER, "headline.tex"), "w") as fh:
        fh.write(f"\\newcommand{{\\optExactDecimal}}"
                 f"{{{res['pomdp']['optimum_30'][:22]}}}\n")
        fh.write(f"\\newcommand{{\\optNumDigits}}{{{len(num)}}}\n")
        fh.write(f"\\newcommand{{\\optDenDigits}}{{{len(den)}}}\n")

    # MC confirmation, if available
    mc_path = os.path.join(OUT, "mc_confirmation.json")
    if os.path.exists(mc_path):
        with open(mc_path) as fh:
            mc = json.load(fh)
        with open(os.path.join(PAPER, "mc.tex"), "w") as fh:
            fh.write(f"\\newcommand{{\\mcN}}{{{mc['n']:,}}}\n")
            fh.write(f"\\newcommand{{\\mcEstimate}}{{{pct(mc['estimate'], 4)}}}\n")
            fh.write(f"\\newcommand{{\\mcSE}}{{{mc['stderr']*100:.4f}}}\n")
            fh.write(f"\\newcommand{{\\mcZ}}{{{mc['z']:+.2f}}}\n")

    print("tables written to", PAPER)


if __name__ == "__main__":
    main()
