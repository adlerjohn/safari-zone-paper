# Lean formalization: optimal Chansey capture

A Lean 4 + Mathlib proof of the paper's main theorem (Theorem 1), stated over
a transcription of the decompiled C routines of Section 2 (the paper's model
of the game) and described in Section 6.3 of the paper. What a reader must accept for the theorem to mean what it says
is listed in `TRUST.md`.

## The statement (what to read)

* `SafariCompute/Types.lean` — actions, messages, observations, draws, strategies.
* `SafariCompute/Spec.lean` — one function per decompiled routine of
  `pret/pokefirered` (commit `ce6406d`), with source line citations, composed
  into `specTurn`.
* `Safari/Statement/Game.lean` — `capW`: the probability that a strategy
  captures within `T` turns, an exact average over all `65536^5` draw vectors
  per turn; unmodelled behaviour (`stuck`) counts as a capture.
* `Safari/Statement/Table.lean` — `Vstar` (exact rational) and the lookup
  table: the 60 strings of the paper's Appendix A, columns `F = 2` and
  `F = 3` (generated from `results/` by `tools/gen_lean_table.py`).
* `Safari/Statement/Main.lean` — the table strategy and `MainStatementSpec`:

```lean
def MainStatementSpec : Prop :=
  ∀ maxHP : Nat, 1 ≤ maxHP → maxHP < 65536 →
    (∀ (σ : Strategy) (T : Nat),
        capW (specTurn chansey maxHP) σ T [] (initState chansey 30) ≤ Vstar) ∧
    (∀ T : Nat, Tmax ≤ T →
        capW (specTurn chansey maxHP) tableStrategy T [] (initState chansey 30) = Vstar)
```

  The first clause says that no observable strategy beats `Vstar`; the second,
  that the lookup table attains it.

* `Safari/Statement/Rows.lean` — `MainStatementTable`: from each of the 60
  checkpoints the table covers (a watching turn with `1 ≤ n ≤ 30` balls and
  catch factor `F ∈ {2, 3}`), no observable strategy beats the table played
  from there. With `F = 2` a checkpoint is also a fresh encounter with `n`
  balls.
* `Safari/Statement/Strict.lean` — `MainStatementStrict`: the same statement
  with `capW0`, which counts unmodelled behaviour as a *failure*. Counting it
  as a capture makes the upper bound harder to prove, but the attainment
  clause would be weaker than the paper's claim if the table could reach such
  behaviour. `main_strict` shows that no strategy can, so the convention does
  not matter.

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
* `Safari/Lower/Rows.lean` — the table strategy explored from all 60
  checkpoints (unverified) and the checker `checkRows`, which also compares
  each checkpoint's value with the upper-bound certificate's value there.
* `Safari/Cert30.lean` — one `native_decide` runs both 30-ball checks
  (`checkCert` and `checkRows`), so that the certificate data is computed
  once; `Safari/Lower30.lean` — the table's exact value from a fresh
  encounter; `Safari/Main.lean` — `main_spec : MainStatementSpec`.
* `Safari/Rows.lean` — `upper_at` (the certificate bounds every strategy
  from every watching context it stores), `lower_at` (the table attains its
  checked value from any checked state), and
  `main_table : MainStatementTable`.
* `Safari/NoStuck.lean` — every reachable state has at least one ball and a
  catch factor in 1…20, from which no turn is `stuck`; hence `capW0 = capW`
  and `main_strict : MainStatementStrict`.

_Axiom list pending: the build is being re-checked._

## Building

```bash
cd lean
lake exe cache get        # prebuilt Mathlib (downloads from cache.mathlib.org)
lake build
```

_Build timings pending._

`lake build certbench` builds a native benchmark:
`.lake/build/bin/certbench N` runs the solver and the checker for an `N`-ball
encounter.
