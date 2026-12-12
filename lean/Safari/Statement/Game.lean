import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.Prod
import SafariCompute.Types

/-!
# Capture probability of an observable strategy (trusted definition)

`capW turn σ T h s` is the probability that strategy `σ`, having observed `h`,
captures the Pokémon within `T` further turns from hidden state `s`, when each
turn's `Random()` outputs are independent and uniform (assumption A1).

The definition is a plain finite average over all `65536^5` draw vectors per
turn; it is never evaluated, only reasoned about.  An unmodelled outcome
(`stuck`) counts as a capture, so a modelling gap can only make an upper bound
harder to prove, never vacuous.  Capture probabilities are non-decreasing in
`T`, so a bound for every `T` bounds the eventual capture probability.
-/

namespace Safari

open BigOperators

/-- Value of a one-turn outcome, given the values of the continuations. -/
def stepVal {S : Type} (k : Obs → S → ℚ) : Step S → ℚ
  | .caught => 1
  | .stuck => 1
  | .over => 0
  | .cont o s => k o s

/-- Probability of capture within `T` turns. -/
def capW {S : Type} (turn : S → Act → Draws → Step S) (σ : Strategy) :
    ℕ → List Obs → S → ℚ
  | 0, _, _ => 0
  | T + 1, h, s =>
    (∑ d : Draws, stepVal (fun o s' => capW turn σ T (h ++ [o]) s') (turn s (σ h) d)) /
      65536 ^ 5

end Safari
