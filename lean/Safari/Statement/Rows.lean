import Safari.Statement.Main

/-!
# Every row of the lookup table is optimal (statement)

`MainStatementSpec` is about a fresh encounter with 30 balls.  The lookup
table is also meant to be optimal from every *checkpoint* it covers: a turn
that begins with Chansey watching (no active counter), with `n` balls and
catch factor `F`, where `F = 2` means no bait since the encounter began or
since anger last wore off, and `F = 3` means after bait.  With `F = 2` the
checkpoint is also a fresh encounter with `n` balls.

`MainStatementTable` says that from each of the 60 checkpoints `1 ≤ n ≤ 30`,
`F ∈ {2, 3}`, no observable strategy captures with probability above some
`v`, and the table, played from there, captures with probability exactly `v`.
The future from a checkpoint depends only on its hidden state, so a strategy
started there with an empty history loses nothing against one that also knows
how the checkpoint was reached.
-/

namespace Safari

/-- The hidden state at the checkpoint `(n, F)`: `n` balls, catch factor `F`,
Chansey's escape factor, no active counter. -/
def checkpoint (n F : Nat) : SafariState := ⟨n, F, escapeFactorInit chansey, 0, 0⟩

/-- What a table player keeps track of at the checkpoint `(n, F)`. -/
def ctrlAt (n F : Nat) : Ctrl := ⟨n, F, .watching, table n F⟩

/-- The lookup-table strategy started at the checkpoint `(n, F)`: play the
string `table n F`, and re-enter the table on every "watching" message. -/
def tableStrategyAt (n F : Nat) : Strategy := fun h =>
  ((h.foldl ctrlStep (ctrlAt n F)).pat.head?).getD .run

/-- **Every row of the table is optimal.** -/
def MainStatementTable : Prop :=
  ∀ n F : Nat, 1 ≤ n → n ≤ 30 → (F = 2 ∨ F = 3) →
    ∃ v : ℚ, ∀ maxHP : Nat, 1 ≤ maxHP → maxHP < 65536 →
      (∀ (σ : Strategy) (T : Nat),
          capW (specTurn chansey maxHP) σ T [] (checkpoint n F) ≤ v) ∧
      (∀ T : Nat, Tmax ≤ T →
          capW (specTurn chansey maxHP) (tableStrategyAt n F) T [] (checkpoint n F) = v)

end Safari
