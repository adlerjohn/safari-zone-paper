import SafariCompute.Types

/-!
# C-level specification of the Safari routines

One function per decompiled routine of `pret/pokefirered` (commit `ce6406d`),
transcribed with C's integer semantics: `Nat` division is C division of
non-negative operands, and every store into a `u8` field is truncated with
`u8`.  Milestone B proves that the ROM's machine code implements these
functions; Milestone A proves the optimality theorem about the game they define.
-/

namespace Safari

/-- Truncation of a store into a `u8` variable. -/
def u8 (x : Nat) : Nat := x % 256

/-- Species data read by the Safari code: `gSpeciesInfo[].catchRate` and
`gSpeciesInfo[].safariZoneFleeRate`. -/
structure Species where
  catchRate : Nat
  fleeRate : Nat
  deriving DecidableEq, Repr

/-- Chansey (`species_info.h:3286`): catch rate 30, Safari flee rate 125. -/
def chansey : Species := ⟨30, 125⟩

/-- `battle_main.c:2284` (and the reset at `:4344`):
`safariCatchFactor = catchRate * 100 / 1275`. -/
def catchFactorInit (sp : Species) : Nat := u8 (sp.catchRate * 100 / 1275)

/-- `battle_main.c:2285-2287`: escape factor, raised to 2 if it is at most 1. -/
def escapeFactorInit (sp : Species) : Nat :=
  let e := u8 (sp.fleeRate * 100 / 1275)
  if e ≤ 1 then 2 else e

/-- The Safari fields of the battle state that the encounter depends on. -/
structure SafariState where
  /-- `gNumSafariBalls` -/
  balls : Nat
  /-- `gBattleStruct->safariCatchFactor` -/
  factor : Nat
  /-- `gBattleStruct->safariEscapeFactor` -/
  escape : Nat
  /-- `gBattleStruct->safariBaitThrowCounter` -/
  bait : Nat
  /-- `gBattleStruct->safariRockThrowCounter` -/
  rock : Nat
  deriving DecidableEq, Repr, Hashable

/-- State at the start of an encounter (`BattleStartClearSetData`). -/
def initState (sp : Species) (balls : Nat) : SafariState :=
  ⟨balls, catchFactorInit sp, escapeFactorInit sp, 0, 0⟩

/-- `Cmd_if_random_safari_flee` (`battle_ai_script_commands.c:1804-1827`):
the flee level `safariFleeRate` (a `u8`) before the final multiplication by 5. -/
def fleeLevel (s : SafariState) : Nat :=
  if s.rock ≠ 0 then
    let x := u8 (s.escape * 2)
    if x > 20 then 20 else x
  else if s.bait ≠ 0 then
    let x := u8 (s.escape / 4)
    if x = 0 then 1 else x
  else
    s.escape

/-- The flee check: the Pokémon flees iff `(u8)(Random() % 100) < safariFleeRate * 5`. -/
def fleeCheck (s : SafariState) (r : Nat) : Bool :=
  decide (u8 (r % 100) < u8 (fleeLevel s * 5))

/-- Catch factor after a bait: `safariCatchFactor >>= 1; if (<= 2) = 3`. -/
def baitFactor (f : Nat) : Nat :=
  let g := u8 (f / 2)
  if g ≤ 2 then 3 else g

/-- Catch factor after a rock: `safariCatchFactor <<= 1; if (> 20) = 20`. -/
def rockFactor (f : Nat) : Nat :=
  let g := u8 (f * 2)
  if g > 20 then 20 else g

/-- `HandleAction_ThrowBait` (`battle_main.c:4382-4396`); `r` is the `Random()`
output. -/
def throwBait (s : SafariState) (r : Nat) : SafariState :=
  let b := u8 (s.bait + (r % 5 + 2))
  let b := if b > 6 then 6 else b
  { s with bait := b, rock := 0, factor := baitFactor s.factor }

/-- `HandleAction_ThrowRock` (`battle_main.c:4398-4412`). -/
def throwRock (s : SafariState) (r : Nat) : SafariState :=
  let k := u8 (s.rock + (r % 5 + 2))
  let k := if k > 6 then 6 else k
  { s with rock := k, bait := 0, factor := rockFactor s.factor }

/-- `HandleAction_WatchesCarefully` (`battle_main.c:4334-4369`): counter
decrement, the catch-factor reset when anger expires (line 4344), and the
message shown to the player. -/
def watchesCarefully (sp : Species) (s : SafariState) : SafariState × Msg :=
  if s.rock ≠ 0 then
    let k := s.rock - 1
    if k = 0 then ({ s with rock := 0, factor := catchFactorInit sp }, .watching)
    else ({ s with rock := k }, .angry)
  else if s.bait ≠ 0 then
    let b := s.bait - 1
    ({ s with bait := b }, if b = 0 then .watching else .eating)
  else
    (s, .watching)

/-- `Cmd_handleballthrow`, Safari path (`battle_script_commands.c:9496-9549`):
`catchRate = safariCatchFactor * 1275 / 100` (a `u8`), Safari Ball multiplier 15
(`sBallCatchBonuses`, line 813), full HP (`hp = maxHP`), no status. -/
def ballOdds (factor maxHP : Nat) : Nat :=
  let catchRate := u8 (factor * 1275 / 100)
  (catchRate * 15 / 10) * (maxHP * 3 - maxHP * 2) / (3 * maxHP)

/-- The inner square roots `Sqrt(Sqrt(16711680 / odds))` (lines 9587); `Sqrt`
is the BIOS call `svc 0x8`, modelled as the floor square root (assumption A2). -/
def shakeRoot (odds : Nat) : Nat := Nat.sqrt (Nat.sqrt (16711680 / odds))

/-- The shake threshold `1048560 / Sqrt(Sqrt(16711680 / odds))` (line 9588). -/
def shakeThreshold (odds : Nat) : Nat := 1048560 / shakeRoot odds

/-- `for (shakes = 0; shakes < 4 && Random() < odds; shakes++);` -/
def shakeCount (b r1 r2 r3 r4 : Nat) : Nat :=
  if r1 < b then
    if r2 < b then
      if r3 < b then
        if r4 < b then 4 else 3
      else 2
    else 1
  else 0

theorem shakeCount_le (b r1 r2 r3 r4 : Nat) : shakeCount b r1 r2 r3 r4 ≤ 4 := by
  unfold shakeCount
  split <;> (try split) <;> (try split) <;> (try split) <;> omega

/-- A ball turn (`HandleAction_SafariZoneBallThrow` then `Cmd_handleballthrow`):
the ball resolves first, so it can capture even if the flee roll succeeded;
failing with the last ball ends the game (`battle_scripts_2.s:105-114`);
otherwise the Pokémon flees, or `HandleAction_WatchesCarefully` runs. -/
def ballTurn (sp : Species) (maxHP : Nat) (s : SafariState) (d : Draws) :
    Step SafariState :=
  if s.balls = 0 then .stuck
  else if ballOdds s.factor maxHP > 254 then .caught
  else if ballOdds s.factor maxHP = 0 ∨ shakeRoot (ballOdds s.factor maxHP) = 0 then .stuck
  else if hk : shakeCount (shakeThreshold (ballOdds s.factor maxHP))
      d.2.1.val d.2.2.1.val d.2.2.2.1.val d.2.2.2.2.val < 4 then
    if s.balls - 1 = 0 then .over
    else if fleeCheck s d.1.val then .over
    else
      .cont ⟨.ball, some ⟨_, hk⟩,
          (watchesCarefully sp { s with balls := s.balls - 1 }).2⟩
        (watchesCarefully sp { s with balls := s.balls - 1 }).1
  else .caught

/-- A bait turn: the Pokémon flees, or eats (`HandleAction_WatchesCarefully`). -/
def baitTurn (sp : Species) (s : SafariState) (d : Draws) : Step SafariState :=
  if fleeCheck s d.1.val then .over
  else
    .cont ⟨.bait, none, (watchesCarefully sp (throwBait s d.2.1.val)).2⟩
      (watchesCarefully sp (throwBait s d.2.1.val)).1

/-- A rock turn. -/
def rockTurn (sp : Species) (s : SafariState) (d : Draws) : Step SafariState :=
  if fleeCheck s d.1.val then .over
  else
    .cont ⟨.rock, none, (watchesCarefully sp (throwRock s d.2.1.val)).2⟩
      (watchesCarefully sp (throwRock s d.2.1.val)).1

/-- One turn of a Safari encounter, composed from the routines in the order the
battle engine runs them (assumption A3).  The wild Pokémon's flee roll (draw 0) is
made during action selection with the counters as they stand at the start of
the turn; the player's action then resolves; then the Pokémon flees or
`HandleAction_WatchesCarefully` runs.  Running ends the encounter. -/
def specTurn (sp : Species) (maxHP : Nat) (s : SafariState) (a : Act) (d : Draws) :
    Step SafariState :=
  match a with
  | .run => .over
  | .ball => ballTurn sp maxHP s d
  | .bait => baitTurn sp s d
  | .rock => rockTurn sp s d

end Safari
