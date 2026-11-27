import SafariRom.Gba

/-!
# A symbolic executor for the Thumb model (not trusted)

`arun` executes Thumb code abstractly: register and memory values are concrete
words, affine expressions `k·x + off` in one symbol `x`, intervals, or unknown.
Symbols stand for what a call context leaves open (the struct pointer, the
stack pointer, the return address, maxHP, the draws, the battle-type flags),
each with a range and optionally an alignment, a residue, and known-zero bits.

It is designed to be proved sound (`SafariRomProof/SymSound.lean`): every
abstract step corresponds to concrete steps of `Gba.gbaStep`. Whatever it
cannot decide makes it fail (`none`), which is always sound.

Non-memory instructions whose register inputs are concrete reuse the concrete
`Thumb.exec` (once per completion of the unknown flags); otherwise a few
symbolic rules apply, and the written registers become unknown.
-/

namespace SafariRom.Sym

open Thumb

/-! ## Symbols and abstract values -/

structure SymInfo where
  lo : Nat
  hi : Nat
  align : Nat := 1
  res : Option (Nat × Nat) := none
  zmask : W := 0
  deriving Repr, Inhabited

def SymInfo.any : SymInfo := { lo := 0, hi := 2 ^ 32 - 1 }

inductive AV where
  | val (w : W)
  | lin (i : Nat) (k off : W)
  | rng (lo len : Nat)
  | top
  deriving Repr, DecidableEq, Inhabited

inductive Addr where
  | abs (a : Nat)
  | base (i : Nat) (off : Int)
  deriving DecidableEq, Repr

structure Cell where
  addr : Addr
  size : Nat
  val : AV
  deriving Repr

/-- A window of written addresses: `[lo, hi)`, absolute or relative to a symbol. -/
inductive Win where
  | abs (lo hi : Nat)
  | base (i : Nat) (lo hi : Int)
  deriving Repr

structure AState where
  regs : Fin 16 → AV
  pc : AV
  n : Option Bool
  z : Option Bool
  c : Option Bool
  v : Option Bool
  cells : List Cell
  ws : List Win
  draws : List Nat

/-- The executor's static context. -/
structure ExCtx where
  syms : List SymInfo
  /-- ROM bytes known (the footprint). -/
  rom : List (Nat × Array UInt8)
  /-- Ranges instructions may be fetched from. -/
  code : List (Nat × Nat)
  /-- Symbol of the return address (stop when `pc = x_ret`). -/
  ret : Nat
  /-- Concrete stop addresses. -/
  stops : List Nat
  /-- Use the division contracts. -/
  contracts : Bool
  /-- Multipliers `a` of the maxHP division contract. -/
  divA : List Nat

def ExCtx.sym (cx : ExCtx) (i : Nat) : SymInfo := cx.syms.getD i SymInfo.any

/-! ## Arithmetic on abstract values -/

def two32 : Nat := 2 ^ 32

/-- Range `[lo, hi]` of the concrete values (when it is known without wrap). -/
def AV.range (cx : ExCtx) : AV → Option (Nat × Nat)
  | .val w => some (w.toNat, w.toNat)
  | .rng lo len => if 1 ≤ len ∧ lo + len ≤ two32 then some (lo, lo + len - 1) else none
  | .lin i k off =>
    let s := cx.sym i
    if k = 1 ∧ s.hi + off.toNat < two32 then some (s.lo + off.toNat, s.hi + off.toNat) else none
  | .top => none

def mkLin (i : Nat) (k off : W) : AV := if k = 0 then .val off else .lin i k off

def avAdd : AV → AV → AV
  | .val a, .val b => .val (a + b)
  | .lin i k o, .val b => .lin i k (o + b)
  | .val a, .lin i k o => .lin i k (a + o)
  | .lin i k₁ o₁, .lin j k₂ o₂ => if i = j then mkLin i (k₁ + k₂) (o₁ + o₂) else .top
  | .rng lo len, .val b => if lo + b.toNat + len ≤ two32 then .rng (lo + b.toNat) len else .top
  | .val a, .rng lo len => if lo + a.toNat + len ≤ two32 then .rng (lo + a.toNat) len else .top
  | _, _ => .top

def avSub : AV → AV → AV
  | .val a, .val b => .val (a - b)
  | .lin i k o, .val b => .lin i k (o - b)
  | .val a, .lin i k o => mkLin i (0 - k) (a - o)
  | .lin i k₁ o₁, .lin j k₂ o₂ => if i = j then mkLin i (k₁ - k₂) (o₁ - o₂) else .top
  | _, _ => .top

def avMul : AV → AV → AV
  | .val a, .val b => .val (a * b)
  | .lin i k o, .val b => mkLin i (k * b) (o * b)
  | .val a, .lin i k o => mkLin i (a * k) (a * o)
  | _, _ => .top

def avShl (a : AV) (n : Nat) : AV :=
  match a with
  | .val w => .val (w <<< n)
  | .lin i k o => mkLin i (k <<< n) (o <<< n)
  | _ => .top

/-- `lsr #n` of `k·x` where `k = k'·2ⁿ` and `k'·x < 2^(32-n)`: `k'·x`. -/
def avShr (cx : ExCtx) (a : AV) (n : Nat) : AV :=
  match a with
  | .val w => .val (w >>> n)
  | .lin i k o =>
    let k' := k >>> n
    if o = 0 ∧ k' <<< n = k ∧ k'.toNat * (cx.sym i).hi < 2 ^ (32 - n) then .lin i k' 0 else .top
  | _ => .top

/-- Truncate a stored value to `n` bytes. -/
def avTrunc (a : AV) (n : Nat) : AV :=
  if n = 4 then a else
  match a with
  | .val w => .val (w &&& BitVec.ofNat 32 (2 ^ (8 * n) - 1))
  | _ => .rng 0 (2 ^ (8 * n))

/-- Flags of `cmp x, y` from the ranges of `x` and `y`. -/
def cmpFlags (cx : ExCtx) (x y : AV) : Option Bool × Option Bool × Option Bool × Option Bool :=
  match x.range cx, y.range cx with
  | some (xl, xh), some (yl, yh) =>
    let c : Option Bool := if yh ≤ xl then some true else if xh < yl then some false else none
    let z : Option Bool := if xl = xh ∧ yl = yh ∧ xl = yl then some true
      else if xh < yl ∨ yh < xl then some false else none
    let small := xh < 2 ^ 31 ∧ yh < 2 ^ 31
    let n : Option Bool := if small then c.map (!·) else none
    let v : Option Bool := if small then some false else none
    (n, z, c, v)
  | _, _ => (none, none, none, none)

/-! ## Memory -/

def ewram : Nat × Nat := (0x02000000, 0x02040000)
def iwram : Nat × Nat := (0x03000000, 0x03008000)
def romR : Nat × Nat := (0x08000000, 0x09000000)

def inR (r : Nat × Nat) (lo hi : Int) : Bool := decide ((r.1 : Int) ≤ lo ∧ hi ≤ r.2)

/-- Concrete over-approximation `[lo, hi)` of an access. -/
def Addr.span (cx : ExCtx) (n : Nat) : Addr → Int × Int
  | .abs a => (a, a + n)
  | .base i off => ((cx.sym i).lo + off, (cx.sym i).hi + off + n)

def Addr.aligned (cx : ExCtx) (n : Nat) : Addr → Bool
  | .abs a => a % n = 0
  | .base i off => (cx.sym i).align % n = 0 ∧ off % n = 0

/-- The access lies in RAM (one region) and is aligned. -/
def ramOK (cx : ExCtx) (a : Addr) (n : Nat) : Bool :=
  let (lo, hi) := a.span cx n
  a.aligned cx n && (inR ewram lo hi || inR iwram lo hi)

def romOK (cx : ExCtx) (a : Addr) (n : Nat) : Bool :=
  match a with
  | .abs x => a.aligned cx n && inR romR x (x + n)
  | _ => false

def disjoint (cx : ExCtx) (a : Addr) (n : Nat) (b : Addr) (m : Nat) : Bool :=
  match a, b with
  | .base i o₁, .base j o₂ => if i = j then decide (o₁ + n ≤ o₂ ∨ o₂ + m ≤ o₁)
    else let (l₁, h₁) := a.span cx n; let (l₂, h₂) := b.span cx m; decide (h₁ ≤ l₂ ∨ h₂ ≤ l₁)
  | _, _ => let (l₁, h₁) := a.span cx n; let (l₂, h₂) := b.span cx m; decide (h₁ ≤ l₂ ∨ h₂ ≤ l₁)

def Win.ofAddr (a : Addr) (n : Nat) : Win :=
  match a with
  | .abs x => .abs x (x + n)
  | .base i o => .base i o (o + n)

/-- A cell disjoint from a window. -/
def disjWin (cx : ExCtx) (c : Cell) : Win → Bool
  | .abs lo hi =>
    let (l, h) := c.addr.span cx c.size; decide (h ≤ lo ∨ (hi : Int) ≤ l)
  | .base i lo hi =>
    match c.addr with
    | .base j o => if i = j then decide (o + c.size ≤ lo ∨ hi ≤ o) else
      let (l, h) := c.addr.span cx c.size
      decide (h ≤ (cx.sym i).lo + lo ∨ (cx.sym i).hi + hi ≤ l)
    | .abs _ =>
      let (l, h) := c.addr.span cx c.size
      decide (h ≤ (cx.sym i).lo + lo ∨ (cx.sym i).hi + hi ≤ l)

def fpByte (cx : ExCtx) (a : Nat) : Option UInt8 :=
  cx.rom.findSome? fun p => if p.1 ≤ a then p.2[a - p.1]? else none

/-- The footprint as a memory (0 where unknown). -/
def fpMem (cx : ExCtx) : Mem := fun a =>
  match fpByte cx a.toNat with
  | some b => b.toBitVec
  | none => 0

/-- All `n` bytes from `a` are in the footprint. -/
def fpHas (cx : ExCtx) (a n : Nat) : Bool := (List.range n).all fun i => (fpByte cx (a + i)).isSome

/-- The zero-extended value of `n` bytes at `a`. -/
def readN (m : Mem) (a : W) : Nat → W
  | 1 => (m a).setWidth 32
  | 2 => (rd16 m a).setWidth 32
  | _ => rd32 m a

/-- Read `n` bytes (zero-extended). -/
def aread (cx : ExCtx) (A : AState) (a : Addr) (n : Nat) : AV :=
  match A.cells.find? (fun c => c.addr = a ∧ c.size = n) with
  | some c => c.val
  | none =>
    match a with
    | .abs x =>
      if romOK cx a n then
        if fpHas cx x n then .val (readN (fpMem cx) (BitVec.ofNat 32 x) n) else .rng 0 (2 ^ (8 * n))
      else .rng 0 (2 ^ (8 * n))
    | _ => .rng 0 (2 ^ (8 * n))

def awrite (cx : ExCtx) (A : AState) (a : Addr) (n : Nat) (v : AV) : AState :=
  { A with
    cells := (A.cells.filter fun c => disjoint cx c.addr c.size a n) ++ [⟨a, n, avTrunc v n⟩]
    ws := A.ws ++ [Win.ofAddr a n] }

/-- Forget the cells in a window and record it as written. -/
def aforget (cx : ExCtx) (A : AState) (w : Win) : AState :=
  { A with cells := A.cells.filter (disjWin cx · w), ws := A.ws ++ [w] }

def addrOf : AV → Option Addr
  | .val w => some (.abs w.toNat)
  | .lin i k off => if k = 1 then some (.base i off.toInt) else none
  | _ => none

/-- A load of `n` bytes at an abstract address: the value, or `none` if the
access might fault. -/
def aload (cx : ExCtx) (A : AState) (av : AV) (n : Nat) : Option AV :=
  match addrOf av with
  | some a => if ramOK cx a n || romOK cx a n then some (aread cx A a n) else none
  | none =>
    match av with
    | .rng lo len =>
      if n = 1 ∧ 1 ≤ len ∧ (inR ewram lo (lo + len) || inR iwram lo (lo + len) ||
          inR romR lo (lo + len)) then some (.rng 0 256) else none
    | _ => none

def astore (cx : ExCtx) (A : AState) (av : AV) (n : Nat) (v : AV) : Option AState :=
  match addrOf av with
  | some a => if ramOK cx a n then some (awrite cx A a n v) else none
  | none => none

/-! ## Registers and flags -/

def AState.get (A : AState) (i : Fin 16) : AV :=
  if i = 15 then (match A.pc with | .val a => .val (a + 4) | _ => .top) else A.regs i

def AState.set (A : AState) (i : Fin 16) (v : AV) : AState :=
  { A with regs := fun j => if j = i then v else A.regs j }

def AState.noFlags (A : AState) : AState := { A with n := none, z := none, c := none, v := none }

def AState.next (A : AState) (a : W) : AState := { A with pc := .val (a + 2) }

/-! ## Non-memory instructions -/

/-- Registers a non-memory instruction reads (besides `pc`). -/
def regsRead : Instr → List (Fin 16)
  | .shiftImm _ _ rs _ => [rs]
  | .addSub _ _ rs (.reg ro) => [rs, ro]
  | .addSub _ _ rs (.imm _) => [rs]
  | .imm8 0 _ _ => []
  | .imm8 _ rd _ => [rd]
  | .alu .neg _ rs => [rs]
  | .alu .mvn _ rs => [rs]
  | .alu _ rd rs => [rd, rs]
  | .hiAdd rd rs => [rd, rs]
  | .hiCmp rd rs => [rd, rs]
  | .hiMov _ rs => [rs]
  | .bx rs => [rs]
  | .addr true _ _ => [13]
  | .addSp _ _ => [13]
  | .blLo _ => [14]
  | _ => []

/-- Registers it may write (besides `pc`). -/
def regsWritten : Instr → List (Fin 16)
  | .shiftImm _ rd _ _ => [rd]
  | .addSub _ rd _ _ => [rd]
  | .imm8 1 _ _ => []
  | .imm8 _ rd _ => [rd]
  | .alu .tst _ _ => []
  | .alu .cmp _ _ => []
  | .alu .cmn _ _ => []
  | .alu _ rd _ => [rd]
  | .hiAdd rd _ => [rd]
  | .hiMov rd _ => [rd]
  | .addr _ rd _ => [rd]
  | .addSp _ _ => [13]
  | .blHi _ => [14]
  | .blLo _ => [14]
  | _ => []

/-- Instructions handled by `aNonMem`. -/
def nonMem : Instr → Bool
  | .ldrLit .. | .load .. | .store .. | .push .. | .pop .. | .stmia .. | .ldmia .. | .swi _ => false
  | _ => true

/-- Instructions that may change `pc` other than to the next instruction. -/
def branchy : Instr → Bool
  | .bx _ | .bcond .. | .b _ | .blLo _ => true
  | .hiAdd rd _ | .hiMov rd _ => rd = 15
  | _ => false

def isMul : Instr → Bool
  | .alu .mul _ _ => true
  | _ => false

def cfg0 : Cfg := ⟨fun _ _ c => c⟩

/-- The concrete state the fallback runs `exec` on. -/
def mkState (vals : Fin 16 → W) (pc : W) (n z c v : Bool) : State :=
  ⟨fun j => if j = 15 then pc else vals j, n, z, c, v, fun _ => 0⟩

def opts (o : Option Bool) : List Bool := match o with | some b => [b] | none => [false, true]

def completions (A : AState) : List (Bool × Bool × Bool × Bool) :=
  (opts A.n).flatMap fun n => (opts A.z).flatMap fun z =>
    (opts A.c).flatMap fun c => (opts A.v).map fun v => (n, z, c, v)

def joinB (bs : List Bool) : Option Bool :=
  match bs with
  | b :: rest => if rest.all (· = b) then some b else none
  | [] => none

def joinW (ws : List W) : AV :=
  match ws with
  | w :: rest => if rest.all (· = w) then .val w else .top
  | [] => .top

def valOf : AV → Option W
  | .val w => some w
  | _ => none

/-- Concrete fallback: all read registers known; one `exec` per flag completion. -/
def concreteStep (A : AState) (a : W) (i : Instr) : Option AState := do
  let vals ← (regsRead i).mapM fun j => (valOf (A.get j)).map (j, ·)
  let regf : Fin 16 → W := fun j => (vals.find? (·.1 = j)).map (·.2) |>.getD 0
  let outs ← (completions A).mapM fun (n, z, c, v) =>
    match exec cfg0 (fun _ => 0) (mkState regf a n z c v) i with
    | .ok s' => some s'
    | _ => none
  let s₀ ← outs.head?
  if !(outs.all (·.r 15 = s₀.r 15)) then none else
  let A' := (regsWritten i).foldl (fun B j => B.set j (joinW (outs.map (·.r j)))) A
  return { A' with
    pc := .val (s₀.r 15)
    n := joinB (outs.map (·.n))
    z := joinB (outs.map (·.z))
    c := if isMul i then none else joinB (outs.map (·.c))
    v := joinB (outs.map (·.v)) }

def offAV (A : AState) : Off → AV
  | .reg ro => A.get ro
  | .imm n => .val (BitVec.ofNat 32 n)

/-- A mask inside a symbol's known-zero bits: the `and` is 0. -/
def maskZero (cx : ExCtx) (m : W) (x : AV) : Bool :=
  match x with
  | .lin j k o => decide (k = 1 ∧ o = 0 ∧ m &&& ~~~(cx.sym j).zmask = 0)
  | _ => false

def andZero (cx : ExCtx) (a b : AV) : Bool :=
  match a, b with
  | .val m, x => maskZero cx m x
  | x, .val m => maskZero cx m x
  | _, _ => false

/-- Symbolic rules for non-memory instructions with a non-concrete input. -/
def symbolicStep (cx : ExCtx) (A : AState) (a : W) (i : Instr) : Option AState :=
  let nx (B : AState) := B.next a
  match i with
  | .shiftImm .lsl rd rs n => some (nx ((A.set rd (avShl (A.get rs) n)).noFlags))
  | .shiftImm .lsr rd rs n =>
    some (nx ((A.set rd (if n = 0 ∨ 32 ≤ n then .top else avShr cx (A.get rs) n)).noFlags))
  | .addSub sub rd rs op2 =>
    let r := if sub then avSub (A.get rs) (offAV A op2) else avAdd (A.get rs) (offAV A op2)
    some (nx ((A.set rd r).noFlags))
  | .imm8 1 rd imm =>
    let (n, z, c, v) := cmpFlags cx (A.get rd) (.val (BitVec.ofNat 32 imm))
    some (nx { A with n := n, z := z, c := c, v := v })
  | .imm8 2 rd imm => some (nx ((A.set rd (avAdd (A.get rd) (.val (BitVec.ofNat 32 imm)))).noFlags))
  | .imm8 3 rd imm => some (nx ((A.set rd (avSub (A.get rd) (.val (BitVec.ofNat 32 imm)))).noFlags))
  | .alu .cmp rd rs =>
    let (n, z, c, v) := cmpFlags cx (A.get rd) (A.get rs)
    some (nx { A with n := n, z := z, c := c, v := v })
  | .alu .mul rd rs => some (nx ((A.set rd (avMul (A.get rd) (A.get rs))).noFlags))
  | .alu .and rd rs =>
    if andZero cx (A.get rd) (A.get rs) then
      some (nx { A.set rd (.val 0) with n := some false, z := some true })
    else some (nx ((A.set rd .top).noFlags))
  | .hiAdd rd rs => if rd = 15 then none else some (nx (A.set rd (avAdd (A.get rd) (A.get rs))))
  | .hiMov rd rs =>
    if rd = 15 then
      -- return through the symbolic return address `x_ret + 1`
      match A.get rs with
      | .lin j 1 1 => if j = cx.ret ∧ (cx.sym j).align % 2 = 0 then some { A with pc := .lin j 1 0 }
        else none
      | _ => none
    else some (nx (A.set rd (A.get rs)))
  | .bx rs =>
    match A.get rs with
    | .lin j 1 1 => if j = cx.ret ∧ (cx.sym j).align % 2 = 0 then some { A with pc := .lin j 1 0 }
      else none
    | _ => none
  | .addr true rd off => some (nx (A.set rd (avAdd (A.get 13) (.val (BitVec.ofNat 32 off)))))
  | .addSp neg off =>
    let o := AV.val (BitVec.ofNat 32 off)
    some (nx (A.set 13 (if neg then avSub (A.get 13) o else avAdd (A.get 13) o)))
  | _ =>
    if branchy i then none
    else some (nx ((regsWritten i).foldl (fun B j => B.set j .top) A).noFlags)

def aNonMem (cx : ExCtx) (A : AState) (a : W) (i : Instr) : Option AState :=
  if (regsRead i).all fun j => (valOf (A.get j)).isSome then concreteStep A a i
  else symbolicStep cx A a i

/-! ## Memory instructions -/

def ldSz : Ld → Nat
  | .w => 4 | .h => 2 | .sh => 2 | .b => 1 | .sb => 1

def stSz : St → Nat
  | .w => 4 | .h => 2 | .b => 1

/-- The loaded register value from the zero-extended `n`-byte value. -/
def ldExt (k : Ld) (v : AV) : AV :=
  match k, v with
  | .sb, .val w => .val ((w.setWidth 8).signExtend 32)
  | .sh, .val w => .val ((w.setWidth 16).signExtend 32)
  | .sb, _ => .top
  | .sh, _ => .top
  | _, v => v

def regList (list : Nat) : List (Fin 16) := regsOf list

def aMem (cx : ExCtx) (A : AState) (a : W) (i : Instr) : Option AState :=
  match i with
  | .ldrLit rd off =>
    let ad := ((a + 4) &&& ~~~3) + BitVec.ofNat 32 off
    (aload cx A (.val ad) 4).map fun v => (A.set rd v).next a
  | .load k rd rb off =>
    if k = .sh then none else   -- odd addresses would need the quirk
    (aload cx A (avAdd (A.get rb) (offAV A off)) (ldSz k)).map fun v => (A.set rd (ldExt k v)).next a
  | .store k rd rb off =>
    (astore cx A (avAdd (A.get rb) (offAV A off)) (stSz k) (A.get rd)).map (·.next a)
  | .push lr list =>
    let regs := regList list ++ (if lr then [14] else [])
    if regs = [] then none else
    let sp := A.get 13
    let base := avSub sp (.val (BitVec.ofNat 32 (4 * regs.length)))
    let B? := (regs.zip (List.range regs.length)).foldl (fun B? (r, k) => B?.bind fun B =>
      astore cx B (avAdd base (.val (BitVec.ofNat 32 (4 * k)))) 4 (A.get r)) (some A)
    B?.map fun B => (B.set 13 base).next a
  | .pop pc list =>
    if pc then none else
    let regs := regList list
    if regs = [] then none else
    let sp := A.get 13
    let vs? := (List.range regs.length).mapM fun k => aload cx A (avAdd sp (.val (BitVec.ofNat 32 (4 * k)))) 4
    vs?.map fun vs =>
      (((regs.zip vs).foldl (fun B (r, v) => B.set r v) A).set 13
        (avAdd sp (.val (BitVec.ofNat 32 (4 * regs.length))))).next a
  | _ => none

/-! ## Intercepts and contracts -/

def retFrom (A : AState) : Option AV :=
  match A.regs 14 with
  | .val w => if w.getLsbD 0 then some (.val (w &&& ~~~1)) else none
  | _ => none

def clobberRegs (A : AState) : AState :=
  ((((A.set 1 .top).set 2 .top).set 3 .top).set 12 .top).noFlags

/-- The window `[sp + lo, sp + hi)` relative to the abstract stack pointer. -/
def spWin (cx : ExCtx) (A : AState) (lo hi : Int) : Option Win :=
  match A.regs 13 with
  | .lin i k o =>
    if k = 1 ∧ 0 ≤ (cx.sym i).lo + o.toInt + lo ∧ (cx.sym i).hi + o.toInt < 2 ^ 32 ∧ lo ≤ 0 ∧ hi = 0
    then some (.base i (o.toInt + lo) (o.toInt + hi)) else none
  | .val w => if 0 ≤ w.toNat + lo ∧ lo ≤ 0 ∧ hi = 0
    then some (.abs (w.toNat + lo).toNat (w.toNat + hi).toNat) else none
  | _ => none

def umodEntry : Nat := sym_lib_umodsi3
def divEntry : Nat := sym_lib_divsi3

/-- The stack pointer is word aligned in `[0x03007000, 0x03007E40]` (the
contracts' precondition). -/
def spOK (cx : ExCtx) (A : AState) : Bool :=
  match A.regs 13 with
  | .lin i k o => decide (k = 1 ∧ (cx.sym i).align % 4 = 0 ∧ o.toInt % 4 = 0 ∧
      0x03007000 ≤ (cx.sym i).lo + o.toInt ∧ (cx.sym i).hi + o.toInt ≤ 0x03007E40)
  | _ => false

/-- The result of a contracted call, if it applies. -/
def contractResult (cx : ExCtx) (A : AState) (a : Nat) : Option W :=
  if !spOK cx A then none else
  if a = umodEntry then
    match A.regs 0, A.regs 1 with
    | .lin d k o, .val m =>
      match (cx.sym d).res with
      | some (m', r) =>
        if k = 1 ∧ o = 0 ∧ m' = m.toNat ∧ (m.toNat = 5 ∨ m.toNat = 100) ∧ (cx.sym d).hi < 65536
        then some (BitVec.ofNat 32 r) else none
      | none => none
    | _, _ => none
  else if a = divEntry then
    match A.regs 0, A.regs 1 with
    | .lin i ka o, .lin j k3 o2 =>
      if i = j ∧ o = 0 ∧ k3 = 3 ∧ o2 = 0 ∧ cx.divA.contains ka.toNat ∧ 1 ≤ (cx.sym i).lo ∧
        (cx.sym i).hi ≤ 65535
      then some (BitVec.ofNat 32 (ka.toNat / 3)) else none
    | _, _ => none
  else none

/-- Concrete steps a contracted call may take (checked in the contract proofs). -/
def contractSteps : Nat := 400

/-- One abstract step and the number of concrete steps it stands for. -/
def astep (cx : ExCtx) (A : AState) : Option (AState × Nat) :=
  match A.pc with
  | .val pcw =>
    let a := pcw.toNat
    if a = sym_Random then do
      let d :: ds := A.draws | none
      let r ← retFrom A
      let B := aforget cx (clobberRegs (A.set 0 (.lin d 1 0))) (.abs 0x03005000 0x03005004)
      return ({ B with pc := r, draws := ds }, 1)
    else if a = sym_GetMonData2 then do
      if A.regs 0 = .val (BitVec.ofNat 32 sym_gEnemyParty) ∧
          A.regs 1 = .val (BitVec.ofNat 32 Gba.MON_DATA_SPECIES) then
        let r ← retFrom A
        let w ← spWin cx A (-0x200) 0
        let B := aforget cx (clobberRegs (A.set 0 (.val (BitVec.ofNat 32 Gba.SPECIES_CHANSEY)))) w
        return ({ B with pc := r }, 1)
      else none
    else if cx.contracts && (contractResult cx A a).isSome then do
      let res ← contractResult cx A a
      let r ← retFrom A
      let w ← spWin cx A (-4) 0
      let B := aforget cx (clobberRegs (A.set 0 (.val res))) w
      return ({ B with pc := r }, contractSteps)
    else do
      -- fetch from the footprint code
      if !(cx.code.any fun p => p.1 ≤ a ∧ a + 2 ≤ p.1 + p.2) || a % 2 ≠ 0 then none
      if !fpHas cx a 2 then none
      let i ← decode (rd16 (fpMem cx) pcw)
      match i with
      | .swi 8 =>
        let x ← valOf (A.regs 0)
        let B := aforget cx (clobberRegs (A.set 0 (.val (BitVec.ofNat 32 (Nat.sqrt x.toNat)))))
          (.abs 0x03007E40 0x03008000)
        return (B.next pcw, 1)
      | _ =>
        let B ← if nonMem i then aNonMem cx A pcw i else aMem cx A pcw i
        return (B, 1)
  | _ => none

/-- Store the registers in an array (same function; keeps lookups O(1)). -/
def AState.compact (A : AState) : AState :=
  let arr := Array.ofFn A.regs
  { A with regs := fun j => arr[j.val]'(by simp [arr]) }

def stopped (cx : ExCtx) (pc : AV) : Bool :=
  match pc with
  | .lin j 1 0 => j = cx.ret
  | .val w => cx.stops.contains w.toNat
  | _ => false

/-- Run until a stop; the final state and the number of concrete steps. -/
def arun (cx : ExCtx) : Nat → AState → Option (AState × Nat)
  | 0, _ => none
  | f + 1, A =>
    if stopped cx A.pc then some (A, 0) else do
      let (B, k) ← astep cx A
      let (C, n) ← arun cx f B.compact
      return (C, n + k)

end SafariRom.Sym
