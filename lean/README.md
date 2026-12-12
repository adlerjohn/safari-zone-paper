# Lean formalization: optimal Chansey capture

A Lean 4 + Mathlib proof of the paper's main theorem (Theorem 2), stated over
a transcription of the decompiled C routines of Section 2 (the paper's model
of the game) and described in Section 6.4 of the paper. What a reader must accept for the theorem to mean what it says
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
  behaviour. `MainStatementTableStrict` does the same for
  `MainStatementTable`. `main_strict` and `main_table_strict` show that no
  strategy can reach such behaviour, so the convention does not matter.
* `Safari/Statement/Random.lean` — `MainStatementRandom`: the upper bounds of
  `MainStatementSpec` and `MainStatementTable` for *randomized* strategies
  (`RStrategy`: after each history, each action with a real probability,
  drawn independently of the game's `Random()` outputs; `capR` is the capture
  probability, defined like `capW`).
* `Safari/Statement/History.lean` — `MainStatementHistory`: a checkpoint
  reached partway through an encounter. Whatever the history `h₀` that led
  there (`Reach`), the hidden state is the checkpoint state of the ball count
  and catch factor computed from `h₀`, and no strategy, deterministic or
  randomized, that may use `h₀` beats the table continuing from there.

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
* `Safari/NoStuck.lean` — every state reachable from a fresh encounter or
  from a checkpoint has at least one ball and a catch factor in 1…20, from
  which no turn is `stuck`; hence `capW0 = capW`,
  `main_strict : MainStatementStrict` and
  `main_table_strict : MainStatementTableStrict`.
* `Safari/Bound/LinearR.lean` — `JR_le`: the Bellman-inequality bound of
  `Linear.lean` for randomized strategies. A randomized strategy's value is a
  convex combination of the four actions' values, each of which the
  inequality bounds by `U`.
* `Safari/Random.lean` — `main_random : MainStatementRandom`, from the same
  certificate.
* `Safari/History.lean` — an invariant on every reachable state that ties the
  hidden counters to the last message and the ball count and catch factor to
  what the table player tracks, so that at a checkpoint the hidden state is
  known; shifting a strategy's history (`capW_shift`, `capR_shift`) then
  reduces the statement to `upper_at` and `upper_at_R` at that checkpoint:
  `main_history : MainStatementHistory`.

## Axioms

`#print axioms` gives the same list for `Safari.main_spec`,
`Safari.main_table`, `Safari.main_strict`, `Safari.main_table_strict`,
`Safari.main_random` and `Safari.main_history`:
Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`)
and the axioms `native_decide` adds, one per computation it runs:

* `check30_ok` (`Safari/Cert30.lean`): the upper-bound certificate check
  and the check of every table row, in one run;
* `lower30_ok` (`Safari/Lower30.lean`): the table's exact value from a fresh
  encounter (`main_spec` and `main_strict` only; the others get the table's
  value from `check30_ok`);
* `roll_card` (five cases), `flee_card_all`, `shakeThreshold_le`
  (`Safari/Bound/Kernel.lean`): exhaustive counts over the 65536 values of
  one draw.

There is no `sorry`, no `axiom` declaration, and no `implemented_by` or
`extern`.

## Building

```bash
cd lean
lake exe cache get        # prebuilt Mathlib (downloads from cache.mathlib.org)
lake build
```

On a 4-core cloud container (Lean 4.36.0):

| step | time | peak memory |
|---|---|---|
| Mathlib from source (if `lake exe cache get` cannot download it) | about 40 min (4 cores) | |
| `lake build` once Mathlib is built | about 21 min | about 6 GB |

Nearly all of the second step is `Safari/Cert30.lean` (1223 s in the last
run), which runs on one core. `certbench 30` splits it: about 11 min for the
unverified solvers (2,529,915 stored states: 2,529,615 belief states and 300
watching contexts) and about 9.5 min for `checkCert`. The table check
(`checkRows`, 678 states reached from the 60 checkpoints, at most 56 turns
from any of them) and everything else take seconds.

`lake build certbench` builds a native benchmark:
`.lake/build/bin/certbench N` runs the solver and the checker for an `N`-ball
encounter.
