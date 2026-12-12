import Safari.Statement.Main
import SafariCompute.Cert

/-!
# Exact value of the table strategy: generator (unverified) and checker

A state of the table strategy is (controller, context, normalised belief).  The
generator explores every state reachable with positive probability, computing
its exact value and a *rank* bounding the number of turns left.  The checker
verifies, for every state, the exact one-step equation and that ranks strictly
decrease along transitions; the proof (`Safari.Lower.Proof`) turns this into
the exact capture probability of the table strategy for every horizon at least
the root's rank.
-/

namespace Safari

/-- The table strategy's action in controller state `k`. -/
def actK (k : Ctrl) : Act := (k.pat.head?).getD .run

abbrev LKey := Ctrl × Ctx × Bel
abbrev LMemo := Std.HashMap LKey (Rat × Nat)

/-- Successors with positive mass: (mass, successor state). -/
def succsL (k : Ctrl) (c : Ctx) (β : Bel) : List (Rat × LKey) :=
  (relObs (actK k)).filterMap fun o =>
    let w := postL kernF c (actK k) o β
    let t := w.sum
    if t = 0 then none else some (t, (ctrlStep k o, next c (actK k) o, normL w))

/-- Memoised exploration (unverified). -/
def genL : Nat → Ctrl → Ctx → Bel → StateM LMemo (Rat × Nat)
  | 0, _, _, _ => return (0, 0)
  | fuel + 1, k, c, β => do
    if let some x := (← get).get? (k, c, β) then return x
    let mut val := rwL c (actK k) β
    let mut rank := 0
    for (t, (k', c', β')) in succsL k c β do
      let (v', r') ← genL fuel k' c' β'
      val := val + t * v'
      rank := max rank r'
    let res := (val, rank + 1)
    modify fun m => m.insert (k, c, β) res
    return res

def rootCtxL : Ctx := ⟨30, chanseyF0, .bt⟩

def genLower : LMemo := ((genL 400 ctrlStart rootCtxL rootBel).run {}).2

/-- One state's checks. -/
def checkLEntry (D : LMemo) (k : Ctrl) (c : Ctx) (β : Bel) (x : Rat) (r : Nat) : Bool :=
  decide (β.length = 6) && β.all (fun q => decide (0 ≤ q)) && decide (1 ≤ r) &&
    (let ss := succsL k c β
     ss.all (fun s => match D.get? s.2 with
       | some (_, r') => decide (r' < r)
       | none => false) &&
     decide (x = rwL c (actK k) β + (ss.map fun s => s.1 * ((D.get? s.2).map Prod.fst).getD 0).sum))

/-- The full lower-bound check: all states, and the root has value `Vstar` and
rank at most `bnd`. -/
def checkLower (D : LMemo) (bnd : Nat) : Bool :=
  D.toList.all (fun e => checkLEntry D e.1.1 e.1.2.1 e.1.2.2 e.2.1 e.2.2) &&
    match D.get? (ctrlStart, rootCtxL, rootBel) with
    | some (x, r) => decide (x = Vstar) && decide (r ≤ bnd)
    | none => false

end Safari
