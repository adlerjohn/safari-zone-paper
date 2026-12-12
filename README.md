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
and his V6 calculator: his central discoveries are confirmed and four
errors are identified, none of which affects his Chansey tables. Most
notably, the catch factor is *reset to base* when rock-induced anger
expires (`battle_main.c:4344` in pret/pokefirered, E1).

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
- `code/rex/` — loader for Professor Rex's V6 calculator and his two
  Chansey lookup tables; his repository is the git submodule
  `code/rex/upstream`, pinned to commit `97db3d1` and used unmodified (it
  has no license file, so it is referenced rather than copied)
- `code/run_results.py` — Chansey pipeline producing `results/`
- `code/gen_tables.py` — LaTeX tables and macros in `paper/generated/`
- `code/tests/` — unit tests against the PDF's published values, Rex's
  code, and Monte Carlo; one evaluates the committed optimal table exactly
  and checks that it attains the committed optimum, with no search
- `lean/` — a Lean 4 + Mathlib proof of the main theorem over a
  transcription of the decompiled C routines: the lookup table attains the
  optimum and no observable strategy, deterministic or randomized, beats it,
  from a fresh encounter or from any checkpoint the table covers, however
  that checkpoint was reached (see `lean/README.md` and,
  for what the proof trusts, `lean/TRUST.md`); `tools/gen_lean_table.py`
  generates its table and optimum from `results/`
- `docs/decomp_citations.md` — every mechanic with its exact
  pret/pokefirered source location (pinned to commit `ce6406d`)
- `tools/gen_pret_excerpts.py` — the verbatim pret/pokefirered excerpts
  quoted in Section 2 of the paper (`paper/generated/pret_*.tex`), each
  source file checked against its git blob id at `ce6406d`
- `results/` — machine-readable outputs (exact values, optimal policy,
  benchmark data)

## Reproduce

Clone with the submodule (`git clone --recurse-submodules …`), or fetch it
in an existing clone:

```bash
git submodule update --init
```

```bash
cd code
python3 run_results.py         # ~12 min: Chansey solve + certificate + benchmarks
python3 mc_confirm.py          # optional, ~7 min: 10^8-encounter Monte Carlo
python3 lcg_check.py           # optional, ~8 min, needs numpy
python3 gen_tables.py          # LaTeX tables and macros from results/
python3 ../tools/gen_pret_excerpts.py --check  # optional, needs network: pret excerpts
python3 -m pytest tests/       # unit tests (~5 s)
cd ../paper
pdflatex main.tex && pdflatex main.tex
```

The Lean proof is checked separately (see `lean/README.md` for timings):

```bash
cd lean
lake exe cache get
lake build
```

Requirements: Python 3.10+ (standard library only, except `numpy` for the
optional `lcg_check.py` and `pytest` for the tests), a LaTeX distribution
with `pdflatex`; for the Lean proof, [elan](https://github.com/leanprover/elan)
(it installs the pinned Lean version) and about 6 GB of memory. Timings are
for one core of a cloud container.
