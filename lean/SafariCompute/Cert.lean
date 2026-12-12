import SafariCompute.Kernel
import Std.Data.HashMap

/-!
# Certificate generation (unverified) and checking (verified on the proof side)

Beliefs are lists of six rationals (weights on counter values 0…5).  The
certificate is a map from (context, normalised belief) to a value; together
with a full-information value table it defines a function `Uval` on
(context, unnormalised weights).  `checkCert` verifies, by exact arithmetic,
everything the soundness proof (`Safari.Bound.Cert`) needs:

* the full-information table is a non-negative super-solution on all
  contexts in scope;
* every certificate entry lies in scope, is a normalised non-negative belief,
  has a value between 0 and the full-information bound, and dominates the
  one-step backup of every action;
* the root entry's value is at most `Vstar`-to-be (passed in).

The two solvers that *produce* the data are unverified: they only need to
produce data that the checker accepts.  All functions are total (fuel-bounded).
-/

namespace Safari

instance : Hashable Rat := ⟨fun q => mixHash (hash q.num) (hash q.den)⟩

/-- Catch factors reachable by Chansey. -/
def factorSet : List Nat := [2, 3, 4, 5, 6, 8, 10, 12, 16, 20]

/-- Contexts in scope: at most `N` balls, a reachable catch factor. -/
def inScope (N : Nat) (c : Ctx) : Bool := decide (c.n ≤ N) && factorSet.contains c.F

def allMsg : List Msg := [.watching, .eating, .angry]

def fins6 : List (Fin 6) := List.finRange 6

/-- Observations that can follow each action. -/
def relObs : Act → List Obs
  | .ball => (List.finRange 4).flatMap fun j => allMsg.map fun m => ⟨.ball, some j, m⟩
  | .bait => allMsg.map fun m => ⟨.bait, none, m⟩
  | .rock => allMsg.map fun m => ⟨.rock, none, m⟩
  | .run => []

def allActs : List Act := [.ball, .bait, .rock, .run]

/-- All contexts in scope, by level. -/
def ctxsAt (n : Nat) : List Ctx :=
  factorSet.flatMap fun F => [⟨n, F, .bt⟩, ⟨n, F, .rk⟩]

def allCtx (N : Nat) : List Ctx := (List.range (N + 1)).flatMap ctxsAt

/-! ### Beliefs -/

abbrev Bel := List Rat

def belAt (β : Bel) (v : Fin 6) : Rat := β.getD v.val 0

/-- A transition kernel, as used by the checker (the closed form `kernF`, or a
validated table of its values). -/
abbrev Kern := Ctx → Fin 6 → Act → Obs → Fin 6 → Rat

/-- Immediate capture mass of action `a` against weights `β`. -/
def rwL (c : Ctx) (a : Act) (β : Bel) : Rat :=
  (fins6.map fun v => belAt β v * rewF c v a).sum

/-- Weight vector after action `a` and observation `o`. -/
def postL (K : Kern) (c : Ctx) (a : Act) (o : Obs) (β : Bel) : Bel :=
  fins6.map fun v' => (fins6.map fun v =>
    let k := K c v a o v'
    if k = 0 then 0 else belAt β v * k).sum

/-- Shake-independent ball kernel (see `kernQ`). -/
abbrev KernQ := Ctx → Fin 6 → Msg → Fin 6 → Rat

/-- Unnormalised weights after a ball and message `m`, without the shake factor. -/
def postQ (KQ : KernQ) (c : Ctx) (m : Msg) (β : Bel) : Bel :=
  fins6.map fun v' => (fins6.map fun v =>
    let k := KQ c v m v'
    if k = 0 then 0 else belAt β v * k).sum

/-! ### Validated kernel tables -/

def msgIdx : Msg → Nat
  | .watching => 0
  | .eating => 1
  | .angry => 2

/-- Dense kernel values per context: bait at `0 * 108 + …`, rock at `1 * 108 + …`,
merged ball at `2 * 108 + …`, each block indexed `msg * 36 + v * 6 + v'`. -/
abbrev KTab := Std.HashMap Ctx (Array Rat)

/-- Table entries for one context. -/
def ktabRow (c : Ctx) : Array Rat :=
  let throws := [Act.bait, .rock].flatMap fun a => allMsg.flatMap fun m =>
    fins6.flatMap fun v => fins6.map fun v' => kernF c v a ⟨a, none, m⟩ v'
  let balls := allMsg.flatMap fun m => fins6.flatMap fun v => fins6.map fun v' =>
    kernQ c v m v'
  (throws ++ balls).toArray

def buildKTab (N : Nat) : KTab :=
  (allCtx N).foldl (fun T c => T.insert c (ktabRow c)) {}

def actBlock : Act → Nat
  | .bait => 0
  | .rock => 1
  | _ => 2

def kernT (T : KTab) : Kern := fun c v a o v' =>
  match T.get? c with
  | some arr => arr.getD (actBlock a * 108 + msgIdx o.msg * 36 + v.val * 6 + v'.val) 0
  | none => kernF c v a o v'

def kernQT (T : KTab) : KernQ := fun c v m v' =>
  match T.get? c with
  | some arr => arr.getD (2 * 108 + msgIdx m * 36 + v.val * 6 + v'.val) 0
  | none => kernQ c v m v'

/-- The tables agree with the closed forms on every in-scope context. -/
def checkKern (N : Nat) (T : KTab) : Bool :=
  (allCtx N).all fun c =>
    ([Act.bait, .rock].all fun a => (relObs a).all fun o => fins6.all fun v => fins6.all fun v' =>
      decide (kernT T c v a o v' = kernF c v a o v')) &&
    allMsg.all fun m => fins6.all fun v => fins6.all fun v' =>
      decide (kernQT T c v m v' = kernQ c v m v')

/-! ### Value functions defined by the certificate -/

abbrev VTab := Std.HashMap (Ctx × Nat) Rat
abbrev Memo := Std.HashMap (Ctx × Bel) Rat

def vfL (V : VTab) (c : Ctx) (v : Fin 6) : Rat := V.getD (c, v.val) 0

/-- Full-information bound, linear in the weights. -/
def ubL (V : VTab) (c : Ctx) (β : Bel) : Rat :=
  (fins6.map fun v => belAt β v * vfL V c v).sum

def normL (w : Bel) : Bel := let t := w.sum; w.map (· / t)

def Uhat (M : Memo) (V : VTab) (c : Ctx) (β : Bel) : Rat :=
  match M.get? (c, β) with
  | some x => x
  | none => ubL V c β

/-- The certificate's value on unnormalised weights (homogeneous of degree 1). -/
def Uval (M : Memo) (V : VTab) (c : Ctx) (w : Bel) : Rat :=
  let t := w.sum
  if t = 0 then 0 else t * Uhat M V c (normL w)

/-- One-step backup of action `a` from weights `β`, valuing successors by
`Uval`.  For a ball the four shake outcomes lead to the same context with
proportional weights, so they are merged (`Uval` is homogeneous). -/
def backup (K : Kern) (KQ : KernQ) (M : Memo) (V : VTab) (c : Ctx) (a : Act) (β : Bel) : Rat :=
  match a with
  | .ball => rwL c .ball β + (1 - pCatch (thr c.F)) *
      (allMsg.map fun m => Uval M V (next c .ball ⟨.ball, some 0, m⟩) (postQ KQ c m β)).sum
  | .run => 0
  | a => rwL c a β + ((relObs a).map fun o => Uval M V (next c a o) (postL K c a o β)).sum

/-- Full-information backup of action `a` from value `v`. -/
def qFull (K : Kern) (V : VTab) (c : Ctx) (v : Fin 6) (a : Act) : Rat :=
  rewF c v a + ((relObs a).map fun o => (fins6.map fun v' =>
    K c v a o v' * vfL V (next c a o) v').sum).sum

/-! ### The checker -/

def checkFull (N : Nat) (K : Kern) (V : VTab) : Bool :=
  (allCtx N).all fun c => fins6.all fun v =>
    decide (0 ≤ vfL V c v) && allActs.all fun a => decide (qFull K V c v a ≤ vfL V c v)

def checkEntry (N : Nat) (K : Kern) (KQ : KernQ) (M : Memo) (V : VTab) (c : Ctx) (β : Bel)
    (x : Rat) : Bool :=
  inScope N c && decide (β.length = 6) && β.all (fun q => decide (0 ≤ q)) &&
    decide (β.sum = 1) && decide (0 ≤ x) && decide (x ≤ ubL V c β) &&
    allActs.all fun a => decide (backup K KQ M V c a β ≤ x)

def rootBel : Bel := [1, 0, 0, 0, 0, 0]

/-- The full check, given a kernel table `T`, full-information table `V`, and
certificate `M`. -/
def checkCert (N : Nat) (T : KTab) (M : Memo) (V : VTab) (bound : Rat) : Bool :=
  checkKern N T && checkFull N kernF V &&
    M.toList.all (fun e => checkEntry N (kernT T) (kernQT T) M V e.1.1 e.1.2 e.2) &&
    match M.get? (⟨N, chanseyF0, .bt⟩, rootBel) with
    | some x => decide (x ≤ bound)
    | none => false

/-! ### Full-information solver (unverified): exact policy iteration per level -/

/-- Exact Gaussian elimination; returns `none` on a singular system. -/
def gaussSolve (A : Array (Array Rat)) (b : Array Rat) : Option (Array Rat) := Id.run do
  let n := b.size
  let mut M : Array (Array Rat) := (List.range n).toArray.map fun i => (A[i]!).push b[i]!
  for col in [0:n] do
    let mut piv := n
    for r in [col:n] do
      if piv == n && M[r]![col]! != 0 then piv := r
    if piv == n then return none
    let rowP := M[piv]!
    M := (M.set! piv M[col]!).set! col rowP
    let inv := 1 / M[col]![col]!
    M := M.set! col (M[col]!.map (· * inv))
    for r in [0:n] do
      if r != col then
        let f := M[r]![col]!
        if f != 0 then
          let rc := M[col]!
          M := M.set! r ((M[r]!.zip rc).map fun (x, y) => x - f * y)
  return some ((List.range n).toArray.map fun i => M[i]![n]!)

/-- States of one level: (context, value). -/
def levelStates (n : Nat) : Array (Ctx × Fin 6) :=
  ((ctxsAt n).flatMap fun c => fins6.map fun v => (c, v)).toArray

/-- Evaluate a policy on one level exactly, given lower levels in `V`. -/
def evalLevel (K : Kern) (V : VTab) (st : Array (Ctx × Fin 6)) (pol : Array Act) :
    Option VTab := Id.run do
  let n := st.size
  let idxOf : Std.HashMap (Ctx × Nat) Nat :=
    (List.range n).foldl (fun m i => m.insert (st[i]!.1, st[i]!.2.val) i) {}
  -- unknowns: every state of the level; equations x_i - Σ_j K_ij x_j = r_i
  let mut A : Array (Array Rat) := Array.replicate n (Array.replicate n 0)
  let mut b : Array Rat := Array.replicate n 0
  for i in [0:n] do
    let (c, v) := st[i]!
    let a := pol[i]!
    A := A.set! i (A[i]!.set! i 1)
    let mut r := rewF c v a
    for o in relObs a do
      let c' := next c a o
      for v' in fins6 do
        let k := K c v a o v'
        if k != 0 then
          match idxOf.get? (c', v'.val) with
          | some j => A := A.set! i (A[i]!.set! j (A[i]![j]! - k))
          | none => r := r + k * vfL V c' v'
    b := b.set! i r
  match gaussSolve A b with
  | none => return none
  | some x => return some ((List.range n).foldl (fun m i => m.insert (st[i]!.1, st[i]!.2.val) x[i]!) V)

def solveLevel (K : Kern) (V : VTab) (n : Nat) : VTab := Id.run do
  let st := levelStates n
  let mut pol : Array Act := Array.replicate st.size .ball
  let mut V' := V
  for _ in [0:60] do
    match evalLevel K V st pol with
    | none => return V'
    | some W =>
      V' := W
      let mut changed := false
      let mut newPol := pol
      for i in [0:st.size] do
        let (c, v) := st[i]!
        let cur := vfL W c v
        let mut bestA := pol[i]!
        let mut bestQ := cur
        for a in allActs do
          let q := qFull K W c v a
          if q > bestQ then
            bestQ := q; bestA := a
        if bestA != pol[i]! then
          changed := true
          newPol := newPol.set! i bestA
      if !changed then return V'
      pol := newPol
  return V'

def solveFull (N : Nat) (K : Kern) : VTab :=
  (List.range (N + 1)).foldl (solveLevel K) {}

/-! ### Belief-space branch and bound (unverified) -/

structure BB where
  memo : Memo := {}

/-- Value of the normalised belief `β` in context `c`; memoised; within-level
cycles are cut via the `stack` of ancestors; sibling actions are pruned with
the full-information bound.  Uses the same merged backups as the checker. -/
def bbValue (K : Kern) (KQ : KernQ) (V : VTab) :
    Nat → Ctx → Bel → List (Ctx × Bel) → StateM BB Rat
  | 0, c, β, _ => return ubL V c β
  | fuel + 1, c, β, stack => do
    if let some x := (← get).memo.get? (c, β) then return x
    if c.n = 0 then return ubL V c β
    let key := (c, β)
    let stack := key :: stack
    -- successors of each action: (scale, context, unnormalised weights)
    let succs (a : Act) : Rat × List (Ctx × Bel) :=
      match a with
      | .ball => (1 - pCatch (thr c.F),
          allMsg.map fun m => (next c .ball ⟨.ball, some 0, m⟩, postQ KQ c m β))
      | a => (1, (relObs a).map fun o => (next c a o, postL K c a o β))
    let mut best : Rat := 0
    for a in [Act.ball, .bait, .rock] do
      let (scale, ss) := succs a
      -- bound with the full-information values
      let ub := rwL c a β + scale * (ss.map fun (c', w) =>
        let t := w.sum; if t = 0 then 0 else t * ubL V c' (normL w)).sum
      if ub ≤ best then continue
      let mut acc : Rat := 0
      let mut ok := true
      for (c', w) in ss do
        let t := w.sum
        if t ≠ 0 then
          let β' := normL w
          if a != .ball && stack.contains (c', β') then ok := false
          else
            let x ← bbValue K KQ V fuel c' β' stack
            acc := acc + t * x
      let q := rwL c a β + scale * acc
      if ok && q > best then best := q
    modify fun s => { s with memo := s.memo.insert key best }
    return best

/-- Run the branch and bound from the root of a fresh `N`-ball encounter. -/
def bbSolve (N : Nat) (K : Kern) (KQ : KernQ) (V : VTab) : Memo :=
  -- bottom-up over levels, as in the Python solver, to keep recursion shallow
  let st : BB := (List.range (N + 1)).foldl (fun st n =>
    (ctxsAt n).foldl (fun st c =>
      if c.k = .bt then ((bbValue K KQ V (64 * (n + 1)) c rootBel []).run st).2 else st) st) {}
  st.memo

/-- The certificate data for an `N`-ball encounter. -/
structure CertData where
  T : KTab
  V : VTab
  M : Memo

def certData (N : Nat) : CertData :=
  let T := buildKTab N
  let V := solveFull N kernF
  ⟨T, V, bbSolve N (kernT T) (kernQT T) V⟩

end Safari
