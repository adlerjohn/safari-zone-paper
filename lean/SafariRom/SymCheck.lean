import SafariRom.Sym
import SafariRom.Routines
import SafariRom.Footprint
import SafariCompute.Cert

/-!
# Symbolic runs of the Safari routines (not trusted)

For each routine, the abstract call states (one per relevant input value and
draw class) and the checkers that `native_decide` evaluates: the executor
reaches the routine's return (or `SetMonData`) and the decoded RAM is what
`SafariCompute/Spec.lean` says.
-/

namespace SafariRom.Sym

open Thumb Safari

/-! ## Symbols -/

def sP : Nat := 0       -- *gBattleStruct
def sS : Nat := 1       -- stack pointer
def sR : Nat := 2       -- return address
def sF : Nat := 3       -- gBattleTypeFlags
def sB : Nat := 4       -- gNumSafariBalls
def sFa : Nat := 5      -- safariCatchFactor
def sE : Nat := 6       -- safariEscapeFactor
def sBt : Nat := 7      -- safariBaitThrowCounter
def sRk : Nat := 8      -- safariRockThrowCounter
def sM : Nat := 9       -- maxHP
def sD : Nat := 10      -- first draw

def byteSym : SymInfo := { lo := 0, hi := 255 }

def baseSyms : List SymInfo :=
  [ { lo := sym_gHeap, hi := sym_gHeap + 0x1C000 - 0x100, align := 4 },
    { lo := 0x030074C0, hi := 0x03007E40, align := 4 },
    { lo := 0, hi := 2 ^ 32 - 2, align := 2 },
    { lo := 0, hi := 2 ^ 32 - 1, zmask := 0x1820A },
    byteSym, byteSym, byteSym, byteSym, byteSym,
    { lo := 1, hi := 65535 } ]

def footprintArr : List (Nat × Array UInt8) := footprint.map fun p => (p.1, p.2.toArray)

def mkCtx (draws : List SymInfo) (stops : List Nat) (contracts : Bool) : ExCtx where
  syms := baseSyms ++ draws
  rom := footprintArr
  code := codeRegions
  ret := sR
  stops := stops
  contracts := contracts
  divA := factorSet.map fun F => u8 (F * 1275 / 100) * 15 / 10

/-- A field: concrete, or the symbol standing for its value. -/
def fieldAV (v : Option Nat) (sym : Nat) : AV :=
  match v with
  | some n => .val (BitVec.ofNat 32 n)
  | none => .lin sym 1 0

/-- The abstract state at a call of `entry`: unknown registers, symbolic stack
and return address, the Safari fields (each concrete or symbolic), the
battle-type flags symbolic, plus `extra` cells. -/
def callState (entry : Nat) (balls factor escape bait rock : Option Nat) (extra : List Cell)
    (ndraws : Nat) : AState where
  regs := fun j => if j = 13 then .lin sS 1 0 else if j = 14 then .lin sR 1 1 else .top
  pc := .val (BitVec.ofNat 32 entry)
  n := none
  z := none
  c := none
  v := none
  cells :=
    [ ⟨.abs sym_gBattleStruct, 4, .lin sP 1 0⟩,
      ⟨.abs sym_gBattleTypeFlags, 4, .lin sF 1 0⟩,
      ⟨.base sP 0x79, 1, fieldAV rock sRk⟩,
      ⟨.base sP 0x7a, 1, fieldAV bait sBt⟩,
      ⟨.base sP 0x7b, 1, fieldAV escape sE⟩,
      ⟨.base sP 0x7c, 1, fieldAV factor sFa⟩,
      ⟨.abs sym_gNumSafariBalls, 1, fieldAV balls sB⟩ ] ++ extra
  ws := []
  draws := (List.range ndraws).map (sD + ·)

def cellOf (A : AState) (a : Addr) (n : Nat) : Option AV :=
  (A.cells.find? fun c => c.addr = a ∧ c.size = n).map (·.val)

def fuelA : Nat := 5000

/-! ## Call states of each routine -/

def anyDraw (res : Option (Nat × Nat)) : SymInfo := { lo := 0, hi := 65535, res := res }

def fleeCall (rock bait k : Nat) : ExCtx × AState :=
  (mkCtx [anyDraw (some (100, k))] [] true,
   callState sym_Cmd_if_random_safari_flee none none (some 9) (some bait) (some rock)
     [⟨.abs sym_sAIScriptPtr, 4, .val (BitVec.ofNat 32 sym_AI_Safari)⟩] 1)

def baitCall (bait F k : Nat) : ExCtx × AState :=
  (mkCtx [anyDraw (some (5, k))] [] true,
   callState sym_HandleAction_ThrowBait none (some F) none (some bait) none [] 1)

def rockCall (rock F k : Nat) : ExCtx × AState :=
  (mkCtx [anyDraw (some (5, k))] [] true,
   callState sym_HandleAction_ThrowRock none (some F) none none (some rock) [] 1)

def watchCall (rock bait F : Nat) : ExCtx × AState :=
  (mkCtx [] [] true,
   callState sym_HandleAction_WatchesCarefully none (some F) none (some bait) (some rock) [] 0)

def throwCall (balls : Nat) : ExCtx × AState :=
  (mkCtx [] [] true, callState sym_HandleAction_SafariZoneBallThrow (some balls) none none none none [] 0)

def ballCells : List Cell :=
  [ ⟨.abs sym_gBattleControllerExecFlags, 4, .val 0⟩,
    ⟨.abs sym_gLastUsedItem, 2, .val (BitVec.ofNat 32 ITEM_SAFARI_BALL)⟩,
    ⟨.abs sym_gBattlerAttacker, 1, .val 0⟩,
    ⟨.abs (sym_gBattleMons + battleMonSize + 0x28), 2, .lin sM 1 0⟩,
    ⟨.abs (sym_gBattleMons + battleMonSize + 0x2c), 2, .lin sM 1 0⟩,
    ⟨.abs (sym_gBattleMons + battleMonSize + 0x4c), 4, .val 0⟩ ]

/-- The shake threshold for catch factor `F` (it does not depend on maxHP). -/
def thrOf (F : Nat) : Nat := shakeThreshold (ballOdds F 1)

/-- Draw classes of the shake-loop path with `j` shakes: the first `j` draws
are below the threshold, the next one (if any) is not. -/
def shakeClasses (t j : Nat) : List SymInfo :=
  (List.range 4).map fun i =>
    if i < j then { lo := 0, hi := t - 1 } else if i = j then { lo := t, hi := 65535 } else anyDraw none

def ballCall (F j : Nat) : ExCtx × AState :=
  (mkCtx (shakeClasses (thrOf F) j) [sym_SetMonData] true,
   callState sym_Cmd_handleballthrow none (some F) none none none ballCells 4)

/-! ## Checkers -/

def ofN (n : Nat) : AV := .val (BitVec.ofNat 32 n)

def runOK (p : ExCtx × AState) (check : AState → Bool) : Bool :=
  match arun p.1 fuelA p.2 with
  | some (B, n) => decide (n < fuel) && check B
  | none => false

def atRetA (B : AState) : Bool := B.pc = .lin sR 1 0

def safariIs (B : AState) (balls factor escape bait rock : AV) : Bool :=
  cellOf B (.abs sym_gNumSafariBalls) 1 = some balls &&
  cellOf B (.base sP 0x7c) 1 = some factor &&
  cellOf B (.base sP 0x7b) 1 = some escape &&
  cellOf B (.base sP 0x7a) 1 = some bait &&
  cellOf B (.base sP 0x79) 1 = some rock &&
  cellOf B (.abs sym_gBattleStruct) 4 = some (.lin sP 1 0)

def bytes7 : List Nat := List.range 7

def fleeOK (rock bait k : Nat) : Bool :=
  runOK (fleeCall rock bait k) fun B => atRetA B &&
    cellOf B (.abs sym_sAIScriptPtr) 4 =
      some (ofN (if fleeCheck ⟨0, 0, 9, bait, rock⟩ k then sym_AI_Safari_Flee else sym_AI_Safari + 5))

def checkFlee : Bool :=
  bytes7.all fun rock => bytes7.all fun bait => (List.range 100).all fun k => fleeOK rock bait k

def baitOK (bait F k : Nat) : Bool :=
  let s' := throwBait ⟨0, F, 9, bait, 0⟩ k
  runOK (baitCall bait F k) fun B => atRetA B &&
    safariIs B (.lin sB 1 0) (ofN s'.factor) (.lin sE 1 0) (ofN s'.bait) (ofN s'.rock)

def checkBait : Bool :=
  bytes7.all fun bait => factorSet.all fun F => (List.range 5).all fun k => baitOK bait F k

def rockOK (rock F k : Nat) : Bool :=
  let s' := throwRock ⟨0, F, 9, 0, rock⟩ k
  runOK (rockCall rock F k) fun B => atRetA B &&
    safariIs B (.lin sB 1 0) (ofN s'.factor) (.lin sE 1 0) (ofN s'.bait) (ofN s'.rock)

def checkRock : Bool :=
  bytes7.all fun rock => factorSet.all fun F => (List.range 5).all fun k => rockOK rock F k

def msgCode : Msg → Nat
  | .watching => 0
  | .angry => 1
  | .eating => 2

def watchOK (rock bait F : Nat) : Bool :=
  let (s', m) := watchesCarefully chansey ⟨0, F, 9, bait, rock⟩
  runOK (watchCall rock bait F) fun B => atRetA B &&
    safariIs B (.lin sB 1 0) (ofN s'.factor) (.lin sE 1 0) (ofN s'.bait) (ofN s'.rock) &&
    cellOf B (.abs (sym_gBattleCommunication + MULTISTRING_CHOOSER)) 1 = some (ofN (msgCode m))

def checkWatch : Bool :=
  bytes7.all fun rock => bytes7.all fun bait => factorSet.all fun F => watchOK rock bait F

def throwOK (balls : Nat) : Bool :=
  runOK (throwCall balls) fun B => atRetA B &&
    safariIs B (ofN (balls - 1)) (.lin sFa 1 0) (.lin sE 1 0) (.lin sBt 1 0) (.lin sRk 1 0)

def checkThrow : Bool := (List.range 30).all fun b => throwOK (b + 1)

def ballOK (F j : Nat) : Bool :=
  runOK (ballCall F j) fun B =>
    if j < 4 then atRetA B &&
      cellOf B (.abs sym_gBattlescriptCurrInstr) 4 = some (ofN sym_BattleScript_ShakeBallThrow) &&
      cellOf B (.abs (sym_gBattleCommunication + MULTISTRING_CHOOSER)) 1 = some (ofN j)
    else B.pc = ofN sym_SetMonData &&
      cellOf B (.abs sym_gBattlescriptCurrInstr) 4 = some (ofN sym_BattleScript_SuccessBallThrow)

def checkBall : Bool :=
  factorSet.all fun F => decide (ballOdds F 1 ≤ 254) && decide (0 < shakeRoot (ballOdds F 1)) &&
    decide (0 < ballOdds F 1) && (List.range 5).all fun j => ballOK F j

/-! ## Contracts: the division routines on the inputs the callers use -/

/-- Callee symbols: stack pointer, return address, r4–r11 at entry. -/
def calleeSyms : List SymInfo :=
  [{ lo := 0x03007000, hi := 0x03007E40, align := 4 }, { lo := 0, hi := 2 ^ 32 - 2, align := 2 }] ++
    List.replicate 8 SymInfo.any

def calleeCtx : ExCtx where
  syms := calleeSyms
  rom := footprintArr
  code := codeRegions
  ret := 1
  stops := []
  contracts := false
  divA := []

def calleeState (entry r0 r1 : Nat) : AState where
  regs := fun j =>
    if j = 0 then ofN r0 else if j = 1 then ofN r1
    else if 4 ≤ j.val ∧ j.val ≤ 11 then .lin (j.val - 2) 1 0
    else if j = 13 then .lin 0 1 0 else if j = 14 then .lin 1 1 1 else .top
  pc := ofN entry
  n := none
  z := none
  c := none
  v := none
  cells := []
  ws := []
  draws := []

def stackScratch : Win → Bool
  | .base 0 lo hi => decide (-4 ≤ lo ∧ hi ≤ 0)
  | _ => false

def calleeOK (entry r0 r1 res : Nat) : Bool :=
  match arun calleeCtx 2000 (calleeState entry r0 r1) with
  | some (B, n) =>
    decide (n ≤ contractSteps) && B.pc = .lin 1 1 0 && B.regs 0 = ofN res &&
      (List.range 8).all (fun j => B.regs (reg (j + 4)) = .lin (j + 2) 1 0) &&
      B.regs 13 = .lin 0 1 0 && B.regs 14 = .lin 1 1 1 && B.ws.all stackScratch && B.draws.isEmpty
  | none => false

def checkUmod : Bool :=
  [5, 100].all fun m => (List.range 65536).all fun x => calleeOK umodEntry x m (x % m)

def divAs : List Nat := factorSet.map fun F => u8 (F * 1275 / 100) * 15 / 10

def checkDiv : Bool :=
  divAs.all fun a => (List.range 65535).all fun m =>
    calleeOK divEntry (a * (m + 1)) (3 * (m + 1)) (a / 3)

/-! ## Debug driver -/

def avStr : AV → String
  | .val w => s!"{w.toNat}"
  | .lin i k o => s!"{k.toNat}·x{i}+{o.toNat}"
  | .rng lo len => s!"[{lo},+{len})"
  | .top => "⊤"

/-- Run and report where it stopped (or the pc where it failed). -/
def debugRun (cx : ExCtx) (A : AState) : String :=
  let rec go : Nat → AState → Nat → String
    | 0, _, _ => "fuel"
    | f + 1, A, n =>
      if stopped cx A.pc then s!"stopped pc={avStr A.pc} after {n}" else
      match astep cx A with
      | some (B, k) => go f B (n + k)
      | none => s!"FAILED at pc={avStr A.pc}"
  go fuelA A 0

end SafariRom.Sym
