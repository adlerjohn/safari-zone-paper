import Safari.Statement.Game
import Safari.Statement.Table
import SafariCompute.Spec

/-!
# The main statement (spec level)

For every Chansey HP stat, no observable strategy captures a fresh Chansey
with 30 Safari Balls with probability above `Vstar`, and the certified lookup
table (Professor Rex's guide) attains `Vstar` exactly.

The game is `specTurn`, the composition of the C-level routine specifications
in `SafariCompute/Spec.lean`; Milestone B proves those match the ROM's machine
code.
-/

namespace Safari

/-- What a player following the lookup table keeps track of: ball count,
catch factor (a deterministic function of the observations), the last
message, and the rest of the current action string. -/
structure Ctrl where
  balls : Nat
  factor : Nat
  mode : Msg
  pat : List Act
  deriving DecidableEq, Hashable

/-- Start of the encounter: 30 balls, base catch factor, string `table 30 F₀`. -/
def ctrlStart : Ctrl :=
  ⟨30, catchFactorInit chansey, .watching, table 30 (catchFactorInit chansey)⟩

/-- Update after observing a turn.  The catch factor follows the game: a bait
or rock updates it; anger expiring (angry → watching) resets it to the base
value.  On every "watching" message the player re-enters the table at the
current ball count and catch factor; otherwise the current string continues. -/
def ctrlStep (c : Ctrl) (o : Obs) : Ctrl :=
  let balls := if o.act = .ball then c.balls - 1 else c.balls
  let factor :=
    match o.act with
    | .bait => baitFactor c.factor
    | .rock => rockFactor c.factor
    | _ => if c.mode = .angry ∧ o.msg = .watching then catchFactorInit chansey else c.factor
  if o.msg = .watching then ⟨balls, factor, .watching, table balls factor⟩
  else ⟨balls, factor, o.msg, c.pat.tail⟩

/-- The lookup-table strategy: play the next action of the current string, and
run if the string is exhausted. -/
def tableStrategy : Strategy := fun h =>
  ((h.foldl ctrlStep ctrlStart).pat.head?).getD .run

/-- A turn bound beyond which the table strategy's encounter is always over
(at most three turns per ball, plus a final run). -/
def Tmax : Nat := 100

/-- **Main statement (spec level).** -/
def MainStatementSpec : Prop :=
  ∀ maxHP : Nat, 1 ≤ maxHP → maxHP < 65536 →
    (∀ (σ : Strategy) (T : Nat),
        capW (specTurn chansey maxHP) σ T [] (initState chansey 30) ≤ Vstar) ∧
    (∀ T : Nat, Tmax ≤ T →
        capW (specTurn chansey maxHP) tableStrategy T [] (initState chansey 30) = Vstar)

end Safari
