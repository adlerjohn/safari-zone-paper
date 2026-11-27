# Lean formalization: optimal Chansey capture

A Lean 4 + Mathlib proof of the paper's main theorem.

## Status

| Milestone | Content | Status |
|---|---|---|
| A | Theorem over the C-level spec (`MainStatementSpec`) | **proved** (`Safari.main_spec`) |
| B1 | Build FireRed from the decompilation, check the retail SHA1, extract the routines (`tools/build_rom.sh`, `tools/extract_rom.py`) | **done** (`pokefirered.gba: OK`) |
| B2 | Thumb semantics in Lean (`SafariRom/Thumb.lean`), validated against unicorn, objdump and `thumb.gba` | **done** (see `TRUST.md`) |
| B3 | The theorem over the machine code (`MainStatementRom`): symbolic executor, its soundness, per-routine proofs, glue to `main_spec` | **proved** (`Safari.main_rom`; needs the local ROM build) |

## The statement (what to read)

* `SafariCompute/Types.lean` — actions, messages, observations, draws, strategies.
* `SafariCompute/Spec.lean` — one function per decompiled routine of
  `pret/pokefirered` (commit `ce6406d`), with source line citations, composed
  into `specTurn`.
* `Safari/Statement/Game.lean` — `capW`: the probability that a strategy
  captures within `T` turns, an exact average over all `65536^5` draw vectors
  per turn; unmodelled behaviour (`stuck`) counts as a capture.
* `Safari/Statement/Table.lean` — `Vstar` (exact rational) and the lookup
  table (generated from `results/` by `tools/gen_lean_table.py`).
* `Safari/Statement/Main.lean` — the table strategy and `MainStatementSpec`:

```lean
def MainStatementSpec : Prop :=
  ∀ maxHP : Nat, 1 ≤ maxHP → maxHP < 65536 →
    (∀ (σ : Strategy) (T : Nat),
        capW (specTurn chansey maxHP) σ T [] (initState chansey 30) ≤ Vstar) ∧
    (∀ T : Nat, Tmax ≤ T →
        capW (specTurn chansey maxHP) tableStrategy T [] (initState chansey 30) = Vstar)
```

## The proof

* `Safari/Bound/Linear.lean` — generic: any `U ≥ 0` satisfying the Bellman
  inequality on observation contexts bounds every observable strategy at every
  horizon (`J_le`).
* `Safari/Bound/Instance.lean` — contexts for the encounter; closure of
  `specTurn`.
* `Safari/Bound/Kernel.lean` — the closed-form kernel equals the
  draw-counting definition (`rew_eq`, `kern_eq`).
* `SafariCompute/Cert.lean` — certificate data (unverified solvers) and the
  checker `checkCert`.
* `Safari/Bound/Cert.lean` — `upper_of_check`: a passing check implies the
  bound.
* `Safari/Lower/*` — the table strategy's exact value via a checked
  value-and-rank certificate.
* `Safari/Cert30.lean`, `Safari/Lower30.lean` — the two `native_decide`
  instances; `Safari/Main.lean` — `main_spec`.

`#print axioms Safari.main_spec` gives `propext`, `Classical.choice`,
`Quot.sound`, and one auto-generated axiom per `native_decide` use (the
30-ball certificate check, the table-strategy check, and three small
exhaustive counts). There is no `sorry`, no `axiom`, and no `implemented_by`.
See `TRUST.md`.

## The Thumb model (Milestone B)

* `SafariRom/Thumb.lean` — the ARM7TDMI's Thumb instruction set: decoder
  (`decode`), hardware step (`stepHW`), strict step for proofs (`step`), runs
  (`run`). ROM is a separate read-only argument; RAM is EWRAM and IWRAM.
* `SafariRom/ThumbLemmas.lean` — strict steps and runs are hardware steps and
  runs (`step_hw`, `run_strict_hw`); runs compose (`run_add`).
* `SafariRom/Symbols.lean` — addresses of the routines and variables (from
  `tools/extract_rom.py`).
* `ThumbTest.lean` — the `thumbtest` executable the validation tools drive.

Validation (needs `pip install unicorn==2.1.4`, `binutils-arm-none-eabi`, and
`lake build thumbtest`):

```bash
python3 tools/diff_thumb.py              # ~435k cases against unicorn (ARMv4T)
python3 tools/diff_thumb.py --routines rom-build/pokefirered/pokefirered.gba
python3 tools/check_decoder.py           # decoder against objdump
python3 tools/run_gba_tests.py           # jsmolka's thumb.gba
python3 tools/mutants.py                 # broken models must fail a check
```

## The theorem over the machine code (Milestone B3)

`Safari/Statement/Rom.lean` states `MainStatementRom`: both clauses of
`MainStatementSpec`, for every `mul` carry behaviour, every ROM that holds the
cartridge's bytes in the proof footprint (`RomMatches`), and every valid
environment (`Env.Valid`: the wild mon's maximum HP and, for each turn, the
machine states in which the engine calls the routines). A turn is
`turnOf (romRoutines …)`: each routine is the cartridge's machine code run on
`stepHW` and the GBA layer (`SafariRom/Gba.lean`: `Random`, the BIOS square
root and the species query are intercepted). See `TRUST.md` for what is
assumed.

* `SafariRom/Gba.lean`, `SafariCompute/Turn.lean`, `SafariRom/Routines.lean` —
  the trusted definitions.
* `SafariRom/Sym.lean` — a symbolic executor for Thumb code.
* `SafariRom/SymContracts.lean`, `SafariRom/SymCheck.lean` — its runs on the
  division routines and on each Safari routine (the checkers).
* `SafariRom/Proof/` — soundness of the executor (`Run.lean`: `arun_sound`),
  the division contracts (`Contracts.lean`), the start state and result
  decoding (`Routine.lean`), the routine theorems (`Routines.lean`), and the
  turn agreement (`Agree.lean`).
* `Safari/Rom/Glue.lean`, `Safari/Rom/Main.lean` — `main_rom`, from
  `main_spec` and the turn agreement.

The ROM bytes are not in the repository. To check `main_rom`:

```bash
tools/build_rom.sh                 # rebuild FireRed, check the retail SHA1
python3 tools/extract_rom.py       # write lean/SafariRom/Footprint.lean
cd lean && lake build Safari.Rom.Main
```

`#print axioms Safari.main_rom` gives `main_spec`'s axioms, one per
`native_decide` use of the checkers, and one per `bv_decide` use in the
soundness proof (see `TRUST.md`). The build takes about 3 minutes beyond the
Milestone A modules, almost all of it the division-contract check.

`lake build symbench` builds a native benchmark of the checkers
(`.lake/build/bin/symbench [routines] [umod] [div]`).

## Building

```bash
cd lean
lake exe cache get        # Mathlib cache (needs cache.mathlib.org)
lake build                # ~30 min: the 30-ball certificate check dominates
```

The certificate check needs about 6 GB of memory. `lake build certbench` builds
a native benchmark: `.lake/build/bin/certbench N` runs the solver and the
checker for an `N`-ball encounter.
