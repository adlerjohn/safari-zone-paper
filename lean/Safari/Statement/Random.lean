import Mathlib.Basic.Real.Basic
import Safari.Statement.Rows

/-!
# Randomized strategies (statement)

A `Strategy` picks its action deterministically from the observations.  A
player may also randomize: after each history, choose each action with some
probability, using a source of randomness of their own (a coin, say) that is
independent of the game's `Random()` outputs.  `RStrategy` is such a
strategy, with arbitrary real probabilities, and `capR` its capture
probability, defined like `capW`.

`MainStatementRandom` says that randomizing does not help: no randomized
strategy beats `Vstar` from a fresh encounter, or the table from any of its
60 checkpoints.  (The table's capture probability within `Tmax` turns is its
eventual capture probability, by `MainStatementTable`.)
-/

namespace Safari

open BigOperators

/-- A randomized observable strategy: after the history `h`, the action `a` is
chosen with probability `prob h a`. -/
structure RStrategy where
  prob : List Obs → Act → ℝ
  prob_nonneg : ∀ h a, 0 ≤ prob h a
  prob_sum : ∀ h, prob h .ball + prob h .bait + prob h .rock + prob h .run = 1

/-- Value of a one-turn outcome, as `stepVal`, with real values. -/
def stepValR {S : Type} (k : Obs → S → ℝ) : Step S → ℝ
  | .caught => 1
  | .stuck => 1
  | .over => 0
  | .cont o s => k o s

/-- Average over the draws of one turn from `s` with action `a`, given the
values `k` of the continuations. -/
noncomputable def turnAvgR {S : Type} (turn : S → Act → Draws → Step S) (k : Obs → S → ℝ) (s : S)
    (a : Act) : ℝ :=
  (∑ d : Draws, stepValR k (turn s a d)) / 65536 ^ 5

/-- Probability that the randomized strategy `σ`, having observed `h`,
captures within `T` further turns from hidden state `s`: as `capW`, with the
turn's value averaged over the player's choice of action as well. -/
noncomputable def capR {S : Type} (turn : S → Act → Draws → Step S) (σ : RStrategy) :
    ℕ → List Obs → S → ℝ
  | 0, _, _ => 0
  | T + 1, h, s =>
    σ.prob h .ball * turnAvgR turn (fun o s' => capR turn σ T (h ++ [o]) s') s .ball +
    σ.prob h .bait * turnAvgR turn (fun o s' => capR turn σ T (h ++ [o]) s') s .bait +
    σ.prob h .rock * turnAvgR turn (fun o s' => capR turn σ T (h ++ [o]) s') s .rock +
    σ.prob h .run * turnAvgR turn (fun o s' => capR turn σ T (h ++ [o]) s') s .run

/-- **Randomizing does not help.** -/
def MainStatementRandom : Prop :=
  ∀ maxHP : Nat, 1 ≤ maxHP → maxHP < 65536 →
    (∀ (σ : RStrategy) (T : Nat),
        capR (specTurn chansey maxHP) σ T [] (initState chansey 30) ≤ (Vstar : ℝ)) ∧
    (∀ n F : Nat, 1 ≤ n → n ≤ 30 → (F = 2 ∨ F = 3) → ∀ (σ : RStrategy) (T : Nat),
        capR (specTurn chansey maxHP) σ T [] (checkpoint n F) ≤
          ((capW (specTurn chansey maxHP) (tableStrategyAt n F) Tmax [] (checkpoint n F) : ℚ) : ℝ))

end Safari
