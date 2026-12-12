import Safari.Lower.Cert
import Safari.Statement.Rows

/-!
# Every row of the table: generator (unverified) and checker

`genLowerRows N` explores, with the generator of `Safari.Lower.Cert`, every
state the table strategy reaches from each checkpoint `1 ≤ n ≤ N`,
`F ∈ {2, 3}`.  `checkRows` verifies every explored state's one-step equation
and rank (the same per-state check as `checkLower`) and that each checkpoint's
value equals the value the upper-bound certificate `M` stores there; the proof
(`Safari.Rows`) turns this into `MainStatementTable`.
-/

namespace Safari

/-- The checkpoints the table covers: `1 ≤ n ≤ N`, `F ∈ {2, 3}`. -/
def tableRoots (N : Nat) : List (Nat × Nat) :=
  (List.range N).flatMap fun i => [(i + 1, 2), (i + 1, 3)]

/-- Memoised exploration from every checkpoint of the table (unverified). -/
def genLowerRows (N : Nat) : LMemo :=
  ((tableRoots N).foldlM (fun (_ : Unit) (p : Nat × Nat) => do
      let _ ← genL 400 (ctrlAt p.1 p.2) ⟨p.1, p.2, .bt⟩ rootBel
      pure ()) () |>.run {}).2

/-- The value and rank the table certificate `D` stores for a checkpoint, and
the value the upper-bound certificate `M` stores for it, agree. -/
def checkRoot (D : LMemo) (M : Memo) (bnd : Nat) (p : Nat × Nat) : Bool :=
  match D.get? (ctrlAt p.1 p.2, ⟨p.1, p.2, .bt⟩, rootBel), M.get? (⟨p.1, p.2, .bt⟩, rootBel) with
  | some (x, r), some y => decide (x = y) && decide (r ≤ bnd)
  | _, _ => false

/-- The full check: every state of `D`, and every checkpoint of the table. -/
def checkRows (N : Nat) (D : LMemo) (M : Memo) (bnd : Nat) : Bool :=
  D.toList.all (fun e => checkLEntry D e.1.1 e.1.2.1 e.1.2.2 e.2.1 e.2.2) &&
    (tableRoots N).all (checkRoot D M bnd)

end Safari
