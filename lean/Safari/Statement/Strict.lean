import Safari.Statement.Main

/-!
# The main statement with unmodelled behaviour counted as failure

`capW` (in `Game.lean`) counts an unmodelled outcome (`stuck`) as a capture.
That can only make the upper bound of `MainStatementSpec` harder to prove, but
it would make the attainment half weaker than the paper's claim if the table
strategy could reach such an outcome.  `MainStatementStrict` is
`MainStatementSpec` with `stuck` counted as a failure instead.
`Safari.main_strict` (in `Safari/NoStuck.lean`) proves it, by showing that no
strategy can reach `stuck` from a fresh encounter.
-/

namespace Safari

open BigOperators

/-- Value of a one-turn outcome, with unmodelled behaviour counted as failure. -/
def stepVal0 {S : Type} (k : Obs → S → ℚ) : Step S → ℚ
  | .caught => 1
  | .stuck => 0
  | .over => 0
  | .cont o s => k o s

/-- Probability of capture within `T` turns, as `capW` but with unmodelled
behaviour counted as failure. -/
def capW0 {S : Type} (turn : S → Act → Draws → Step S) (σ : Strategy) :
    ℕ → List Obs → S → ℚ
  | 0, _, _ => 0
  | T + 1, h, s =>
    (∑ d : Draws, stepVal0 (fun o s' => capW0 turn σ T (h ++ [o]) s') (turn s (σ h) d)) /
      65536 ^ 5

/-- **Main statement, unmodelled behaviour counted as failure.** -/
def MainStatementStrict : Prop :=
  ∀ maxHP : Nat, 1 ≤ maxHP → maxHP < 65536 →
    (∀ (σ : Strategy) (T : Nat),
        capW0 (specTurn chansey maxHP) σ T [] (initState chansey 30) ≤ Vstar) ∧
    (∀ T : Nat, Tmax ≤ T →
        capW0 (specTurn chansey maxHP) tableStrategy T [] (initState chansey 30) = Vstar)

end Safari
