import SafariCompute.Spec

/-!
# Observation contexts for the Chansey encounter

A context is what the player knows after any history: the ball count, the
catch factor, and whether the active counter (if any) is the bait counter
(`bt`) or the rock counter (`rk`).  The hidden value is the counter itself,
`0 … 5`.  The "watching" state (no active counter) is context kind `bt` with
value 0.  For kind `rk` the value 0 is never reached; it is mapped to rock
counter 1 so that every value denotes a genuine game state.
-/

namespace Safari

inductive Kind
  | bt
  | rk
  deriving DecidableEq, Repr, Hashable, Inhabited

structure Ctx where
  n : Nat
  F : Nat
  k : Kind
  deriving DecidableEq, Repr, Hashable, Inhabited

/-- Chansey's escape factor (constant during an encounter). -/
def chanseyE : Nat := escapeFactorInit chansey

/-- Chansey's base catch factor. -/
def chanseyF0 : Nat := catchFactorInit chansey

/-- The hidden state with counter value `v` in context `c`. -/
def emb (c : Ctx) (v : Fin 6) : SafariState :=
  match c.k with
  | .bt => ⟨c.n, c.F, chanseyE, v.val, 0⟩
  | .rk => ⟨c.n, c.F, chanseyE, 0, max v.val 1⟩

/-- The counter value of a state, read in context `c`. -/
def idx (c : Ctx) (s : SafariState) : Fin 6 :=
  match c.k with
  | .bt => ⟨min s.bait 5, by omega⟩
  | .rk => ⟨min s.rock 5, by omega⟩

/-- The context after action `a` and observation `o`.  The catch factor
follows the routines: bait and rocks update it, and anger expiring after a
ball (rock context, message "watching") resets it to the base value. -/
def next (c : Ctx) (a : Act) (o : Obs) : Ctx :=
  let n := if a = .ball then c.n - 1 else c.n
  let F :=
    match a with
    | .bait => baitFactor c.F
    | .rock => rockFactor c.F
    | _ => if c.k = .rk ∧ o.msg = .watching then chanseyF0 else c.F
  let k := if o.msg = .angry then Kind.rk else Kind.bt
  ⟨n, F, k⟩

/-- The start of a fresh encounter with 30 balls: watching, base factor. -/
def rootCtx : Ctx := ⟨30, chanseyF0, .bt⟩

theorem emb_root : emb rootCtx 0 = initState chansey 30 := by decide

end Safari
