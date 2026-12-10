# Provably Optimal Chansey Capture in the FR/LG Safari Zone

A scientific paper, with fully reproducible exact computations, proving the
optimal strategy for catching Chansey in the Pokémon FireRed/LeafGreen
Safari Zone.

**Headline result.** The maximal capture probability from a fresh
encounter with 30 Safari Balls, over *all* strategies a player can
actually implement, is exactly

> 0.190779349938… (≈ 19.0779 %)

attained by the lookup-table strategy whose opening line is
`TTLLLTLLTLLLTLLTLLLTLLTLLLTLLTLLLTLLTLLLLRL`
(`T` = bait, `L` = ball, `R` = rock). This certifies that Professor Rex's
Chansey tables
([Safari-Zone-Research](https://github.com/ProfessorRex/Safari-Zone-Research))
are exactly optimal. A full-information relaxation gives an exact upper
bound of 21.71 %; the gap of about 2.6 percentage points is the price of the
hidden bait counter. "Exact" means exact under the standard model of i.i.d.
uniform random draws; the game's real generator changes per-ball capture
probabilities by less than 7 × 10⁻⁷ relative, for every catch factor
(`code/lcg_check.py`).

The paper also audits Professor Rex's reading of the decompiled game code
and his V6 calculator: his central discoveries are confirmed and five
errors are identified and quantified. Most notably, the catch factor is
*reset to base* when rock-induced anger expires (`battle_main.c:4344` in
pret/pokefirered, E1), and the calculator treats a rock as a one-time flag
so a second rock can never pay off (E5). Re-solving exactly for the other
species he tabulated: his flee-125 table is also optimal for Dragonair,
Kangaskhan, Pinsir, Scyther and Tauros (certified over all 30 balls), and
his Dratini table is optimal (certified up to 22 balls), but his
Parasect/Venomoth/Seaking tables are not: the optimal endgame throws a
second rock before the final ball (gains of at most 0.047 percentage points
per row), and his table for unbaited Parasect/Venomoth throws its rock one
ball too early (up to 0.26 percentage points). The paper gives corrected
tables.

## Layout

- `paper/main.tex` — the paper (compile with `pdflatex`; see below)
- `code/exact_model.py` — exact-rational game primitives (decomp-verified)
- `code/mdp_solver.py` — exact full-observation MDP (upper bound)
- `code/belief_solver.py` — exact POMDP solver (branch-and-bound DP over
  belief states + a posteriori Bellman certificate)
- `code/pattern_eval.py` — exact evaluator for pattern/lookup-table
  policies under both the true dynamics and an exact replica of Rex's V6
  calculator model
- `code/faithful_sim.py`, `code/mc_confirm.py` — Monte Carlo confirmation
  with an independent transcription of the decompiled turn loop (shares no
  code with the exact pipeline)
- `code/lcg_check.py` — exact check of the i.i.d. idealization against the
  real LCG (optional; needs `numpy`)
- `code/rex/` — vendored, unmodified copy of Professor Rex's V6 calculator
  and his lookup tables (file renamed only for importability). **Note:**
  his repository has no license file; redistribution should be cleared with
  the author.
- `code/run_results.py` — Chansey pipeline producing `results/`
- `code/run_e5.py` — exact re-solves for Dratini, Parasect/Venomoth,
  Seaking and the other flee-125 species (paper §8)
- `code/run_e5_early.py` — Rex's tables for unbaited Parasect/Venomoth and
  Seaking against the certified optimum (paper §8)
- `code/gen_tables.py` — LaTeX tables and macros in `paper/generated/`
- `code/tests/` — unit tests against the PDF's published values, Rex's
  code, and Monte Carlo
- `docs/decomp_citations.md` — every mechanic with its exact
  pret/pokefirered source location (pinned to commit `ce6406d`)
- `results/` — machine-readable outputs (exact values, optimal policy,
  benchmark data)

## Reproduce

```bash
cd code
python3 run_results.py         # ~18 min: Chansey solve + certificate + benchmarks
python3 run_e5.py parasect &   # ~13-17 min each, 3-4 GB each; the four
python3 run_e5.py seaking &    #   runs are independent and can run
python3 run_e5.py dratini &    #   in parallel
python3 run_e5.py dragonair &
wait
python3 run_e5_early.py        # <1 min: Rex's unbaited flee-75 tables
python3 mc_confirm.py          # optional, ~7 min: 10^8-encounter Monte Carlo
python3 lcg_check.py           # optional, ~8 min, needs numpy
python3 gen_tables.py          # LaTeX tables and macros from results/
python3 -m pytest tests/       # unit tests (~5 s)
cd ../paper
pdflatex main.tex && pdflatex main.tex
```

Requirements: Python 3.10+ (standard library only, except `numpy` for the
optional `lcg_check.py` and `pytest` for the tests), a LaTeX distribution
with `pdflatex`. Timings are for one core of a cloud container.
