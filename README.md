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
(`T` = bait, `L` = ball, `R` = rock). This certifies that the pattern
family found empirically by Professor Rex
([Safari-Zone-Research](https://github.com/ProfessorRex/Safari-Zone-Research))
is exactly optimal. A full-information relaxation gives an exact upper
bound of 21.71 %, the price of the hidden bait counter.

The paper also audits Professor Rex's reading of the decompiled game code:
his central discoveries are confirmed; four errors are identified and
quantified (most notably, the catch factor is *reset to base* when
rock-induced anger expires — `battle_main.c:4344` in pret/pokefirered).

## Layout

- `paper/main.tex` — the paper (compile with `pdflatex`; see below)
- `code/exact_model.py` — exact-rational game primitives (decomp-verified)
- `code/mdp_solver.py` — exact full-observation MDP (upper bound)
- `code/belief_solver.py` — exact POMDP solver (branch-and-bound DP over
  belief states + a posteriori Bellman certificate)
- `code/pattern_eval.py` — exact evaluator for pattern/lookup-table
  policies under both the true dynamics and Rex's simulator model
- `code/faithful_sim.py`, `code/mc_confirm.py` — decomp-faithful Monte
  Carlo confirmation
- `code/rex/` — vendored, unmodified copy of Professor Rex's V6 calculator
  and his lookup tables (file renamed only for importability)
- `code/run_results.py` — one-shot pipeline producing `results/`
- `code/tests/` — unit tests against the PDF's published values, Rex's
  code, and Monte Carlo
- `docs/decomp_citations.md` — every mechanic with its exact
  pret/pokefirered source location
- `results/` — machine-readable outputs (exact values, optimal policy,
  benchmark data)

## Reproduce

```bash
cd code
python3 run_results.py        # ~15 min: exact solves + certificate + benchmarks
python3 mc_confirm.py         # optional: Monte Carlo confirmation
python3 gen_tables.py         # LaTeX tables from results.json
python3 -m pytest tests/      # unit tests (~5 s)
cd ../paper
pdflatex main.tex && pdflatex main.tex
```

Requirements: Python 3.10+ (standard library only; `pytest` for the
tests), a LaTeX distribution with `pdflatex`.
