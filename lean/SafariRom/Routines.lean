import SafariRom.Gba
import SafariCompute.Turn

/-!
# The routines of a turn, computed by the ROM's machine code (trusted)

Each routine of `Safari.Routines` is obtained by running the cartridge's machine
code on the GBA layer (`Gba.gbaStep`): the `SafariState` is written into the
RAM of a *call context* (the machine state in which the battle engine calls
the routine), the routine runs from its entry until it returns, and the result
is read back from RAM. Anything unexpected (a fault, running out of fuel, a
value outside the expected ones) gives `none`, which makes the turn `stuck`.

The call contexts come from the environment and are arbitrary except for the
conditions in `CallsValid` (assumption A3′: what the unverified battle engine
guarantees when it calls these routines).

Variables (`include/battle.h:384-419`): the Safari counters are the bytes
`safariRockThrowCounter`, `safariBaitThrowCounter`, `safariEscapeFactor`,
`safariCatchFactor` at offsets `0x79…0x7c` of `*gBattleStruct`; the ball count
is `gNumSafariBalls`; messages and shake counts go to
`gBattleCommunication[MULTISTRING_CHOOSER]` (index 5).
-/

namespace SafariRom

open Thumb Gba Safari

/-! ## Reading and writing RAM -/

def b8 (m : Mem) (a : Nat) : Nat := (m (BitVec.ofNat 32 a)).toNat
def w16 (m : Mem) (a : Nat) : Nat := (rd16 m (BitVec.ofNat 32 a)).toNat
def w32 (m : Mem) (a : Nat) : Nat := (rd32 m (BitVec.ofNat 32 a)).toNat

def setB8 (m : Mem) (a v : Nat) : Mem := upd m (BitVec.ofNat 32 a) (BitVec.ofNat 8 v)

/-- Address of the battle struct. -/
def structPtr (m : Mem) : Nat := w32 m sym_gBattleStruct

def offRock : Nat := 0x79
def offBait : Nat := 0x7a
def offEscape : Nat := 0x7b
def offFactor : Nat := 0x7c
/-- `MULTISTRING_CHOOSER` (`include/constants/battle_script_commands.h:38`). -/
def MULTISTRING_CHOOSER : Nat := 5
/-- `ITEM_SAFARI_BALL` (`include/constants/items.h:9`). -/
def ITEM_SAFARI_BALL : Nat := 5
/-- Size of `struct BattlePokemon` (`gBattleMons` element). -/
def battleMonSize : Nat := 88

/-- The Safari variables in RAM. -/
def safariOf (m : Mem) : SafariState :=
  let P := structPtr m
  ⟨b8 m sym_gNumSafariBalls, b8 m (P + offFactor), b8 m (P + offEscape),
   b8 m (P + offBait), b8 m (P + offRock)⟩

/-- Write a `SafariState` into RAM (each field as a byte). -/
def withSafari (m : Mem) (s : SafariState) : Mem :=
  let P := structPtr m
  setB8 (setB8 (setB8 (setB8 (setB8 m (P + offRock) s.rock) (P + offBait) s.bait)
    (P + offEscape) s.escape) (P + offFactor) s.factor) sym_gNumSafariBalls s.balls

/-! ## Call contexts -/

/-- The machine state at a call, and the junk oracle for its intercepts. -/
structure Call where
  st : State
  junk : Nat → Junk

/-- The return address of a call (its `lr` without the Thumb bit). -/
def retAddr (s : State) : W := s.r 14 &&& ~~~1

/-- The return address is a Thumb address outside the verified code and the
intercepted or stop-point routines. -/
def RetOK (s : State) : Prop :=
  (s.r 14).getLsbD 0 = true ∧
  let R := (retAddr s).toNat
  (∀ p ∈ codeRegions, ¬ (p.1 ≤ R ∧ R < p.1 + p.2)) ∧
  R ≠ sym_Random ∧ R ≠ sym_GetMonData2 ∧ R ≠ sym_SetMonData

/-- Conditions every call satisfies (A3′). -/
def CallOK (entry : Nat) (s : State) : Prop :=
  s.pc = BitVec.ofNat 32 entry ∧ RetOK s ∧
  -- the stack pointer is word aligned in the user stack, above IWRAM's statics
  (s.r 13).toNat % 4 = 0 ∧ 0x030074C0 ≤ (s.r 13).toNat ∧ (s.r 13).toNat ≤ 0x03007E40 ∧
  -- gBattleStruct is word aligned in the heap `gHeap` (`include/malloc.h:6`)
  structPtr s.ram % 4 = 0 ∧ sym_gHeap ≤ structPtr s.ram ∧
    structPtr s.ram + 0x100 ≤ sym_gHeap + 0x1C000 ∧
  -- not a link, trainer, ghost, old-man or Poké Dude battle (`constants/battle.h:48-64`)
  w32 s.ram sym_gBattleTypeFlags &&& 0x1820A = 0

/-- The flee command runs from the Safari AI script (`battle_ai_scripts.s:3242`). -/
def FleeOK (s : State) : Prop :=
  CallOK sym_Cmd_if_random_safari_flee s ∧ w32 s.ram sym_sAIScriptPtr = sym_AI_Safari

/-- `Cmd_handleballthrow` runs once the controllers are idle, after
`HandleAction_SafariZoneBallThrow` (player = battler 0, Safari Ball), against
the wild mon (battler 1) at full HP with no status (A7). -/
def BallOK (maxHP : Nat) (s : State) : Prop :=
  CallOK sym_Cmd_handleballthrow s ∧
  w32 s.ram sym_gBattleControllerExecFlags = 0 ∧
  w16 s.ram sym_gLastUsedItem = ITEM_SAFARI_BALL ∧
  b8 s.ram sym_gBattlerAttacker = 0 ∧
  w16 s.ram (sym_gBattleMons + battleMonSize + 0x28) = maxHP ∧    -- hp
  w16 s.ram (sym_gBattleMons + battleMonSize + 0x2c) = maxHP ∧    -- maxHP
  w32 s.ram (sym_gBattleMons + battleMonSize + 0x4c) = 0          -- status1

/-- The call contexts of one turn. -/
structure Calls where
  flee : Call
  bait : Call
  rock : Call
  watch : Call
  ballThrow : Call
  ball : Call

def CallsValid (maxHP : Nat) (c : Calls) : Prop :=
  FleeOK c.flee.st ∧
  CallOK sym_HandleAction_ThrowBait c.bait.st ∧
  CallOK sym_HandleAction_ThrowRock c.rock.st ∧
  CallOK sym_HandleAction_WatchesCarefully c.watch.st ∧
  CallOK sym_HandleAction_SafariZoneBallThrow c.ballThrow.st ∧
  BallOK maxHP c.ball.st

/-! ## Running a routine -/

/-- Enough for every routine (the longest Safari path takes about 2000 steps). -/
def fuel : Nat := 100000

/-- Run the routine of call `c` on state `s` with the given draws. -/
def runCall (cfg : Cfg) (rom : Mem) (c : Call) (s : SafariState) (draws : List Nat)
    (stop : W → Bool) : GRun :=
  grun cfg rom c.junk stop fuel ⟨{ c.st with ram := withSafari c.st.ram s }, draws, 0⟩

def atRet (c : Call) (pc : W) : Bool := pc = retAddr c.st

def romFlee (cfg : Cfg) (rom : Mem) (c : Call) (s : SafariState) (r : Nat) : Option Bool :=
  match runCall cfg rom c s [r] (atRet c) with
  | .stopped g =>
    let p := w32 g.cpu.ram sym_sAIScriptPtr
    if p = sym_AI_Safari_Flee then some true
    else if p = sym_AI_Safari + 5 then some false
    else none
  | _ => none

/-- A routine whose result is the new Safari state. -/
def romState (cfg : Cfg) (rom : Mem) (c : Call) (s : SafariState) (draws : List Nat) :
    Option SafariState :=
  match runCall cfg rom c s draws (atRet c) with
  | .stopped g => some (safariOf g.cpu.ram)
  | _ => none

def msgOf : Nat → Option Msg
  | 0 => some .watching   -- B_MSG_MON_WATCHING (`battle_string_ids.h:555`)
  | 1 => some .angry      -- B_MSG_MON_ANGRY
  | 2 => some .eating     -- B_MSG_MON_EATING
  | _ => none

def romWatch (cfg : Cfg) (rom : Mem) (c : Call) (s : SafariState) :
    Option (SafariState × Msg) :=
  match runCall cfg rom c s [] (atRet c) with
  | .stopped g =>
    (msgOf (b8 g.cpu.ram (sym_gBattleCommunication + MULTISTRING_CHOOSER))).map
      fun m => (safariOf g.cpu.ram, m)
  | _ => none

/-- `Cmd_handleballthrow`: a capture is committed when the routine calls
`SetMonData` (after setting the success script); otherwise it returns with the
shake script and the shake count. -/
def romBall (cfg : Cfg) (rom : Mem) (c : Call) (s : SafariState) (r₁ r₂ r₃ r₄ : Nat) :
    Option BallRes :=
  match runCall cfg rom c s [r₁, r₂, r₃, r₄]
      (fun pc => atRet c pc || pc = BitVec.ofNat 32 sym_SetMonData) with
  | .stopped g =>
    let script := w32 g.cpu.ram sym_gBattlescriptCurrInstr
    if g.cpu.pc = BitVec.ofNat 32 sym_SetMonData then
      if script = sym_BattleScript_SuccessBallThrow then some .caught else none
    else
      let k := b8 g.cpu.ram (sym_gBattleCommunication + MULTISTRING_CHOOSER)
      if h : script = sym_BattleScript_ShakeBallThrow ∧ k < 4 then some (.shakes ⟨k, h.2⟩)
      else none
  | _ => none

def romRoutines (cfg : Cfg) (rom : Mem) (c : Calls) : Routines where
  flee := romFlee cfg rom c.flee
  bait s r := romState cfg rom c.bait s [r]
  rock s r := romState cfg rom c.rock s [r]
  watch := romWatch cfg rom c.watch
  ballThrow s := romState cfg rom c.ballThrow s []
  ball := romBall cfg rom c.ball

/-! ## The environment -/

/-- The encounter's environment: the wild mon's maximum HP, and the call
contexts of each turn as a function of the actions and draws so far. -/
structure Env where
  maxHP : Nat
  calls : List (Act × Draws) → Calls

def Env.Valid (e : Env) : Prop :=
  1 ≤ e.maxHP ∧ e.maxHP < 65536 ∧ ∀ h, CallsValid e.maxHP (e.calls h)

/-- The ROM-level turn; the hidden state carries the history so that the call
contexts may differ from turn to turn. -/
def romTurn (cfg : Cfg) (rom : Mem) (e : Env) :
    SafariState × List (Act × Draws) → Act → Draws → Step (SafariState × List (Act × Draws)) :=
  fun p a d => (turnOf (romRoutines cfg rom (e.calls p.2)) p.1 a d).map fun s => (s, p.2 ++ [(a, d)])

end SafariRom
