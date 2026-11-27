import SafariCompute.Spec

/-!
# One turn, parameterized by the routines (trusted)

`turnOf R` is `specTurn` with each routine of `SafariCompute/Spec.lean` replaced
by a parameter: the order in which the battle engine runs the routines, and what
it does between them, is fixed here (assumption A3); what each routine computes
comes from `R`. A routine that returns `none` makes the turn `stuck`.

`specRoutines` are the C-level routines; `turnOf_spec` shows that
`turnOf (specRoutines maxHP)` is `specTurn chansey maxHP`. The ROM-level
routines (`SafariRom/Routines.lean`) run the machine code instead.
-/

namespace Safari

/-- Result of `Cmd_handleballthrow`: the mon is caught, or breaks free after
`j` shakes. -/
inductive BallRes
  | caught
  | shakes (j : Fin 4)
  deriving DecidableEq, Repr

/-- The routines one turn uses; the `Nat` arguments are `Random()` outputs. -/
structure Routines where
  /-- `Cmd_if_random_safari_flee`: does the mon flee? -/
  flee : SafariState → Nat → Option Bool
  /-- `HandleAction_ThrowBait`. -/
  bait : SafariState → Nat → Option SafariState
  /-- `HandleAction_ThrowRock`. -/
  rock : SafariState → Nat → Option SafariState
  /-- `HandleAction_WatchesCarefully`: new state and end-of-turn message. -/
  watch : SafariState → Option (SafariState × Msg)
  /-- `HandleAction_SafariZoneBallThrow`. -/
  ballThrow : SafariState → Option SafariState
  /-- `Cmd_handleballthrow`, with the four shake draws. -/
  ball : SafariState → Nat → Nat → Nat → Nat → Option BallRes

/-- A bait or rock turn: the mon flees (flee roll on the state at the start of
the turn), or the throw resolves and `HandleAction_WatchesCarefully` runs. -/
def throwTurn (R : Routines) (a : Act) (thr : SafariState → Nat → Option SafariState)
    (s : SafariState) (d : Draws) : Step SafariState :=
  match R.flee s d.1.val with
  | some true => .over
  | some false =>
    match thr s d.2.1.val with
    | some s₁ =>
      match R.watch s₁ with
      | some (s₂, m) => .cont ⟨a, none, m⟩ s₂
      | none => .stuck
    | none => .stuck
  | none => .stuck

/-- A ball turn: the ball resolves first; failing with the last ball ends the
encounter (`battle_scripts_2.s:105-114`); otherwise the flee roll, then
`HandleAction_WatchesCarefully`. -/
def ballTurnOf (R : Routines) (s : SafariState) (d : Draws) : Step SafariState :=
  if s.balls = 0 then .stuck else
  match R.ballThrow s, R.ball s d.2.1.val d.2.2.1.val d.2.2.2.1.val d.2.2.2.2.val with
  | some _, some .caught => .caught
  | some s₁, some (.shakes j) =>
    if s₁.balls = 0 then .over else
    match R.flee s d.1.val with
    | some true => .over
    | some false =>
      match R.watch s₁ with
      | some (s₂, m) => .cont ⟨.ball, some j, m⟩ s₂
      | none => .stuck
    | none => .stuck
  | _, _ => .stuck

/-- One turn of the encounter, from the routines `R` (assumption A3). -/
def turnOf (R : Routines) (s : SafariState) (a : Act) (d : Draws) : Step SafariState :=
  match a with
  | .run => .over
  | .ball => ballTurnOf R s d
  | .bait => throwTurn R .bait R.bait s d
  | .rock => throwTurn R .rock R.rock s d

/-- The C-level ball routine (`ballTurn`'s computation). -/
def specBall (maxHP : Nat) (s : SafariState) (r₁ r₂ r₃ r₄ : Nat) : Option BallRes :=
  let odds := ballOdds s.factor maxHP
  if odds > 254 then some .caught
  else if odds = 0 ∨ shakeRoot odds = 0 then none
  else if h : shakeCount (shakeThreshold odds) r₁ r₂ r₃ r₄ < 4 then some (.shakes ⟨_, h⟩)
  else some .caught

/-- The routines of `SafariCompute/Spec.lean`. -/
def specRoutines (maxHP : Nat) : Routines where
  flee s r := some (fleeCheck s r)
  bait s r := some (throwBait s r)
  rock s r := some (throwRock s r)
  watch s := some (watchesCarefully chansey s)
  ballThrow s := some { s with balls := s.balls - 1 }
  ball := specBall maxHP

theorem turnOf_spec (maxHP : Nat) :
    turnOf (specRoutines maxHP) = specTurn chansey maxHP := by
  funext s a d
  cases a with
  | run => rfl
  | bait =>
    simp only [turnOf, throwTurn, specRoutines, specTurn, baitTurn]
    cases fleeCheck s d.1.val <;> rfl
  | rock =>
    simp only [turnOf, throwTurn, specRoutines, specTurn, rockTurn]
    cases fleeCheck s d.1.val <;> rfl
  | ball =>
    simp only [turnOf, ballTurnOf, specRoutines, specTurn, ballTurn, specBall]
    by_cases h0 : s.balls = 0
    · simp [h0]
    by_cases h1 : ballOdds s.factor maxHP > 254
    · simp [h0, h1]
    by_cases h2 : ballOdds s.factor maxHP = 0 ∨ shakeRoot (ballOdds s.factor maxHP) = 0
    · simp [h0, h1, h2]
    generalize hc : shakeCount (shakeThreshold (ballOdds s.factor maxHP)) d.2.1.val
      d.2.2.1.val d.2.2.2.1.val d.2.2.2.2.val = k
    by_cases hk : k < 4
    · by_cases h3 : s.balls - 1 = 0
      · simp [h0, h1, h2, hk, h3]
      · simp only [h0, h1, h2, hk, h3, dite_true, ite_false]
        cases fleeCheck s d.1.val <;> simp_all
    · simp [h0, h1, h2, hk]

/-- Map the state of a non-terminal step. -/
def Step.map {S T : Type} (f : S → T) : Step S → Step T
  | .caught => .caught
  | .over => .over
  | .stuck => .stuck
  | .cont o s => .cont o (f s)

end Safari
