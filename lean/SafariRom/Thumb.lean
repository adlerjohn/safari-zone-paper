/-!
# The ARM7TDMI Thumb instruction set (trusted)

The semantics of the 16-bit Thumb instruction set of the GBA's CPU, the
ARM7TDMI (architecture ARMv4T). It is part of the trusted base of the ROM-level
theorem, so it is written to be read: one case per instruction format, with
references to the format numbers of the ARM7TDMI data sheet (ARM DDI 0029E,
chapter 5) and to GBATEK ("THUMB.n").

Validation (see `lean/TRUST.md`): differential tests against unicorn's ARMv4T
core, single instructions and whole FireRed routines (`tools/diff_thumb.py`),
the decoder against `arm-none-eabi-objdump` (`tools/check_decoder.py`),
jsmolka's `thumb.gba` CPU test ROM (`tools/run_gba_tests.py`), and mutation
tests of those checks (`tools/mutants.py`).

## Scope and faults

* Only Thumb state. A `bx` to an even address (ARM state) is a fault.
* Memory is EWRAM `0x02000000–0x0203FFFF`, IWRAM `0x03000000–0x03007FFF`
  (both read/write, held in the state) and the cartridge ROM
  `0x08000000–0x08FFFFFF` (read-only, a separate argument, so instruction
  fetches never depend on stores). Any other access is a fault, as is a write
  to ROM and a fetch from outside ROM. Mirrors, I/O, VRAM, interrupts and DMA
  are not modelled (assumption A4).
* Behaviour that neither validation source checks is a fault rather than a
  guess: misaligned stores, an odd branch target from the second half of a
  `bl`, `push`/`pop` of an empty list (`unsupported`), and the encodings that
  are undefined on ARMv4T, including the ARMv5 `blx` forms and `bkpt`
  (`undefined`). A fault is always conservative: a theorem that a routine runs
  without faulting and computes `x` is then a statement about the real CPU.
* `stepHW` is the hardware behaviour, including the ARM7TDMI's quirks that
  `thumb.gba` checks: rotated misaligned loads, misaligned `push`/`pop`/
  `ldmia`/`stmia` bases, empty `ldmia`/`stmia` lists, `stmia` with the base in
  the list (and, checked against unicorn, `ldmia` with the base in the list).
  `step` is the *strict* mode used in proofs: it additionally faults
  (`unpredictable`) whenever an instruction would rely on one of those quirks
  or on behaviour the ARM Architecture Reference Manual calls UNPREDICTABLE.
  By construction, a strict step that does not fault is a hardware step.
* The carry flag after `mul` is not architecturally defined on ARMv4; it is
  supplied by `Cfg.mulC`, and theorems quantify over it.
-/

namespace SafariRom.Thumb

abbrev W := BitVec 32
/-- Byte-addressed memory. -/
abbrev Mem := W → BitVec 8

/-! ## Memory map -/

def inEwram (a : W) : Bool := decide (0x02000000 ≤ a.toNat ∧ a.toNat < 0x02040000)
def inIwram (a : W) : Bool := decide (0x03000000 ≤ a.toNat ∧ a.toNat < 0x03008000)
def inRam (a : W) : Bool := inEwram a || inIwram a
def inRom (a : W) : Bool := decide (0x08000000 ≤ a.toNat ∧ a.toNat < 0x09000000)

/-- Little-endian halfword and word reads. -/
def rd16 (m : Mem) (a : W) : BitVec 16 := m (a + 1) ++ m a
def rd32 (m : Mem) (a : W) : W := m (a + 3) ++ m (a + 2) ++ m (a + 1) ++ m a

def upd (m : Mem) (a : W) (b : BitVec 8) : Mem := fun x => if x = a then b else m x
def wr8 (m : Mem) (a : W) (v : W) : Mem := upd m a (v.extractLsb' 0 8)
def wr16 (m : Mem) (a : W) (v : W) : Mem :=
  upd (upd m a (v.extractLsb' 0 8)) (a + 1) (v.extractLsb' 8 8)
def wr32 (m : Mem) (a : W) (v : W) : Mem :=
  upd (upd (upd (upd m a (v.extractLsb' 0 8)) (a + 1) (v.extractLsb' 8 8))
    (a + 2) (v.extractLsb' 16 8)) (a + 3) (v.extractLsb' 24 8)

/-! ## Machine state -/

/-- Registers `r 0 … r 15` (`r 15` holds the address of the *current*
instruction), the condition flags, and RAM. -/
structure State where
  r : Fin 16 → W
  n : Bool
  z : Bool
  c : Bool
  v : Bool
  ram : Mem

def State.pc (s : State) : W := s.r 15

/-- Register as an operand: reading `pc` gives the instruction's address + 4. -/
def State.rv (s : State) (i : Fin 16) : W := if i = 15 then s.r 15 + 4 else s.r i

def State.set (s : State) (i : Fin 16) (x : W) : State :=
  { s with r := fun j => if j = i then x else s.r j }

def State.setNZ (s : State) (x : W) : State := { s with n := x.msb, z := x == 0 }

def State.setNZCV (s : State) (x : W) (c v : Bool) : State :=
  { s with n := x.msb, z := x == 0, c := c, v := v }

/-- The memory an aligned access at `a` sees: RAM (from the state), the ROM, or
nothing. -/
def State.src (s : State) (rom : Mem) (a : W) : Option Mem :=
  if inRam a then some s.ram else if inRom a then some rom else none

/-! ## Arithmetic -/

/-- `AddWithCarry` (ARM ARM A2.2.1): result, carry out, signed overflow. -/
def awc (x y : W) (cin : Bool) : W × Bool × Bool :=
  let u := x.toNat + y.toNat + cin.toNat
  let res := BitVec.ofNat 32 u
  (res, decide (2 ^ 32 ≤ u), decide (res.toInt ≠ x.toInt + y.toInt + (cin.toNat : Int)))

inductive Shift where
  | lsl | lsr | asr | ror
  deriving DecidableEq, Repr

/-- The barrel shifter with a register-specified amount `n` (format 4, and
format 1 after `immAmount`): result and carry out. `n = 0` leaves the value
and the carry unchanged. -/
def shiftC (op : Shift) (x : W) (n : Nat) (c : Bool) : W × Bool :=
  if n = 0 then (x, c) else
  match op with
  | .lsl =>
    if n < 32 then (x <<< n, x.getLsbD (32 - n))
    else if n = 32 then (0, x.getLsbD 0) else (0, false)
  | .lsr =>
    if n < 32 then (x >>> n, x.getLsbD (n - 1))
    else if n = 32 then (0, x.getLsbD 31) else (0, false)
  | .asr =>
    if n < 32 then (x.sshiftRight n, x.getLsbD (n - 1))
    else (x.sshiftRight 31, x.getLsbD 31)
  | .ror =>
    if n % 32 = 0 then (x, x.getLsbD 31)
    else (x.rotateRight (n % 32), x.getLsbD (n % 32 - 1))

/-- Format 1: `lsr #0` and `asr #0` encode a shift by 32; `lsl #0` is a move
that keeps the carry. -/
def immAmount (op : Shift) (imm5 : Nat) : Nat :=
  if imm5 = 0 ∧ op ≠ .lsl then 32 else imm5

/-! ## Instructions -/

inductive Alu where
  | and | eor | lsl | lsr | asr | adc | sbc | ror
  | tst | neg | cmp | cmn | orr | mul | bic | mvn
  deriving DecidableEq, Repr

inductive Cond where
  | eq | ne | cs | cc | mi | pl | vs | vc | hi | ls | ge | lt | gt | le
  deriving DecidableEq, Repr

def Cond.holds (c : Cond) (s : State) : Bool :=
  match c with
  | .eq => s.z | .ne => !s.z | .cs => s.c | .cc => !s.c
  | .mi => s.n | .pl => !s.n | .vs => s.v | .vc => !s.v
  | .hi => s.c && !s.z | .ls => !s.c || s.z
  | .ge => s.n == s.v | .lt => s.n != s.v
  | .gt => !s.z && s.n == s.v | .le => s.z || s.n != s.v

/-- Load kinds: word, unsigned byte, unsigned halfword, signed byte, signed
halfword. -/
inductive Ld where
  | w | b | h | sb | sh
  deriving DecidableEq, Repr

inductive St where
  | w | b | h
  deriving DecidableEq, Repr

/-- Second address operand: a register or an immediate byte offset. -/
inductive Off where
  | reg (ro : Fin 16)
  | imm (n : Nat)
  deriving DecidableEq, Repr

inductive Instr where
  /-- 1: `lsl/lsr/asr rd, rs, #imm5`. -/
  | shiftImm (op : Shift) (rd rs : Fin 16) (imm5 : Nat)
  /-- 2: `add/sub rd, rs, rn` or `#imm3`. -/
  | addSub (sub : Bool) (rd rs : Fin 16) (op2 : Off)
  /-- 3: `mov/cmp/add/sub rd, #imm8` (op 0–3). -/
  | imm8 (op : Nat) (rd : Fin 16) (imm : Nat)
  /-- 4: `op rd, rs`. -/
  | alu (op : Alu) (rd rs : Fin 16)
  /-- 5: high-register `add`, `cmp`, `mov`, and `bx`. -/
  | hiAdd (rd rs : Fin 16)
  | hiCmp (rd rs : Fin 16)
  | hiMov (rd rs : Fin 16)
  | bx (rs : Fin 16)
  /-- 6: `ldr rd, [pc, #off]`. -/
  | ldrLit (rd : Fin 16) (off : Nat)
  /-- 7–11: loads and stores `[rb, ro]` / `[rb, #off]` (`rb = sp` for 11). -/
  | load (k : Ld) (rd rb : Fin 16) (off : Off)
  | store (k : St) (rd rb : Fin 16) (off : Off)
  /-- 12: `add rd, pc/sp, #off`. -/
  | addr (sp : Bool) (rd : Fin 16) (off : Nat)
  /-- 13: `add sp, #±off`. -/
  | addSp (neg : Bool) (off : Nat)
  /-- 14: `push {list, lr?}`, `pop {list, pc?}`. -/
  | push (lr : Bool) (list : Nat)
  | pop (pc : Bool) (list : Nat)
  /-- 15: `stmia/ldmia rb!, {list}`. -/
  | stmia (rb : Fin 16) (list : Nat)
  | ldmia (rb : Fin 16) (list : Nat)
  /-- 16: `b<cond>` (offset already sign-extended and doubled). -/
  | bcond (c : Cond) (off : W)
  /-- 17: `swi #n`. -/
  | swi (n : Nat)
  /-- 18: `b` (offset sign-extended and doubled). -/
  | b (off : W)
  /-- 19: the two halves of `bl` (raw 11-bit offsets). -/
  | blHi (off11 : Nat)
  | blLo (off11 : Nat)
  deriving DecidableEq, Repr

/-! ## Decoding -/

/-- Bits `lo … lo+len-1` of `x`. -/
def fld (x lo len : Nat) : Nat := (x >>> lo) % 2 ^ len

def reg (i : Nat) : Fin 16 := ⟨i % 16, Nat.mod_lt _ (by decide)⟩

/-- Sign-extend the low `w` bits of `x` to 32 bits. -/
def sext (w x : Nat) : W := (BitVec.ofNat w x).signExtend 32

def aluOf (op : Nat) : Alu :=
  match op with
  | 0 => .and | 1 => .eor | 2 => .lsl | 3 => .lsr | 4 => .asr | 5 => .adc
  | 6 => .sbc | 7 => .ror | 8 => .tst | 9 => .neg | 10 => .cmp | 11 => .cmn
  | 12 => .orr | 13 => .mul | 14 => .bic | _ => .mvn

def condOf (c : Nat) : Cond :=
  match c with
  | 0 => .eq | 1 => .ne | 2 => .cs | 3 => .cc | 4 => .mi | 5 => .pl | 6 => .vs
  | 7 => .vc | 8 => .hi | 9 => .ls | 10 => .ge | 11 => .lt | 12 => .gt | _ => .le

/-- Decode one halfword; `none` for encodings that are undefined on ARMv4T
(including the ARMv5 `blx` forms and `bkpt`). -/
def decode (h : BitVec 16) : Option Instr :=
  let x := h.toNat
  let rd := reg (fld x 0 3)
  let rs := reg (fld x 3 3)
  match fld x 13 3 with
  | 0 =>
    if fld x 11 2 = 3 then
      -- 2: 00011 I Op Rn/imm3 Rs Rd
      let op2 := if fld x 10 1 = 1 then Off.imm (fld x 6 3) else Off.reg (reg (fld x 6 3))
      some (.addSub (fld x 9 1 = 1) rd rs op2)
    else
      -- 1: 000 Op off5 Rs Rd
      let op := match fld x 11 2 with | 0 => Shift.lsl | 1 => .lsr | _ => .asr
      some (.shiftImm op rd rs (fld x 6 5))
  | 1 =>
    -- 3: 001 Op Rd imm8
    some (.imm8 (fld x 11 2) (reg (fld x 8 3)) (fld x 0 8))
  | 2 =>
    if fld x 12 1 = 1 then
      let ro := reg (fld x 6 3)
      if fld x 9 1 = 0 then
        -- 7: 0101 L B 0 Ro Rb Rd
        match fld x 10 2 with
        | 0 => some (.store .w rd rs (.reg ro))
        | 1 => some (.store .b rd rs (.reg ro))
        | 2 => some (.load .w rd rs (.reg ro))
        | _ => some (.load .b rd rs (.reg ro))
      else
        -- 8: 0101 H S 1 Ro Rb Rd
        match fld x 10 2 with
        | 0 => some (.store .h rd rs (.reg ro))
        | 1 => some (.load .sb rd rs (.reg ro))
        | 2 => some (.load .h rd rs (.reg ro))
        | _ => some (.load .sh rd rs (.reg ro))
    else if fld x 11 1 = 1 then
      -- 6: 01001 Rd imm8
      some (.ldrLit (reg (fld x 8 3)) (fld x 0 8 * 4))
    else if fld x 10 1 = 0 then
      -- 4: 010000 Op Rs Rd
      some (.alu (aluOf (fld x 6 4)) rd rs)
    else
      -- 5: 010001 Op H1 H2 Rs/Hs Rd/Hd
      let h1 := fld x 7 1
      let h2 := fld x 6 1
      let hd := reg (h1 * 8 + fld x 0 3)
      let hs := reg (h2 * 8 + fld x 3 3)
      match fld x 8 2 with
      | 3 => if h1 = 0 ∧ fld x 0 3 = 0 then some (.bx hs) else none
      | op =>
        if h1 = 0 ∧ h2 = 0 then none
        else some (match op with | 0 => .hiAdd hd hs | 1 => .hiCmp hd hs | _ => .hiMov hd hs)
  | 3 =>
    -- 9: 011 B L off5 Rb Rd
    let off5 := fld x 6 5
    match fld x 11 2 with
    | 0 => some (.store .w rd rs (.imm (off5 * 4)))
    | 1 => some (.load .w rd rs (.imm (off5 * 4)))
    | 2 => some (.store .b rd rs (.imm off5))
    | _ => some (.load .b rd rs (.imm off5))
  | 4 =>
    if fld x 12 1 = 0 then
      -- 10: 1000 L off5 Rb Rd
      let off := fld x 6 5 * 2
      if fld x 11 1 = 0 then some (.store .h rd rs (.imm off)) else some (.load .h rd rs (.imm off))
    else
      -- 11: 1001 L Rd imm8
      let r := reg (fld x 8 3)
      let off := fld x 0 8 * 4
      if fld x 11 1 = 0 then some (.store .w r 13 (.imm off)) else some (.load .w r 13 (.imm off))
  | 5 =>
    if fld x 12 1 = 0 then
      -- 12: 1010 SP Rd imm8
      some (.addr (fld x 11 1 = 1) (reg (fld x 8 3)) (fld x 0 8 * 4))
    else
      match fld x 8 4 with
      | 0 => some (.addSp (fld x 7 1 = 1) (fld x 0 7 * 4))      -- 13: 10110000 S imm7
      | 4 => some (.push false (fld x 0 8))                     -- 14: 1011010R
      | 5 => some (.push true (fld x 0 8))
      | 12 => some (.pop false (fld x 0 8))                     -- 14: 1011110R
      | 13 => some (.pop true (fld x 0 8))
      | _ => none
  | 6 =>
    if fld x 12 1 = 0 then
      -- 15: 1100 L Rb list
      let rb := reg (fld x 8 3)
      if fld x 11 1 = 0 then some (.stmia rb (fld x 0 8)) else some (.ldmia rb (fld x 0 8))
    else
      -- 16/17: 1101 cond soff8
      match fld x 8 4 with
      | 14 => none
      | 15 => some (.swi (fld x 0 8))
      | c => some (.bcond (condOf c) (sext 8 (fld x 0 8) <<< 1))
  | _ =>
    -- 18/19: 11100 off11, 11101 (ARMv5 blx: undefined), 11110/11111 off11
    match fld x 11 2 with
    | 0 => some (.b (sext 11 (fld x 0 11) <<< 1))
    | 1 => none
    | 2 => some (.blHi (fld x 0 11))
    | _ => some (.blLo (fld x 0 11))

/-! ## Execution -/

structure Cfg where
  /-- Carry flag after `mul`: (old `rd`, `rs`, old carry) ↦ new carry. -/
  mulC : W → W → Bool → Bool

inductive Fault where
  | fetch (pc : W)
  | undefined (pc : W) (op : BitVec 16)
  | armState (pc target : W)
  | abort (pc addr : W)
  | unsupported (pc : W)
  | unpredictable (pc : W)
  deriving DecidableEq, Repr

inductive StepResult where
  | ok (s : State)
  /-- A software interrupt; the state's `pc` is the following instruction. -/
  | swi (n : Nat) (s : State)
  | fault (f : Fault)

/-- Fetch the halfword at `pc` (ROM only, halfword aligned). -/
def fetch (rom : Mem) (pc : W) : Option (BitVec 16) :=
  if inRom pc && !pc.getLsbD 0 then some (rd16 rom pc) else none

/-- Loads (GBATEK "Memory Alignment"): a misaligned `ldr` reads the aligned
word and rotates it right by 8 × (address mod 4); a misaligned `ldrh` reads the
aligned halfword rotated right by 8; a misaligned `ldrsh` is `ldrsb`. -/
def loadV (s : State) (rom : Mem) (k : Ld) (a : W) : Option W :=
  match k with
  | .w =>
    let al := a &&& ~~~3
    (s.src rom al).map fun m => (rd32 m al).rotateRight (8 * (a.toNat % 4))
  | .h =>
    let al := a &&& ~~~1
    (s.src rom al).map fun m => ((rd16 m al).setWidth 32).rotateRight (8 * (a.toNat % 2))
  | .b => (s.src rom a).map fun m => (m a).setWidth 32
  | .sb => (s.src rom a).map fun m => (m a).signExtend 32
  | .sh =>
    if a.getLsbD 0 then (s.src rom a).map fun m => (m a).signExtend 32
    else (s.src rom a).map fun m => (rd16 m a).signExtend 32

/-- Stores: RAM only, aligned only (misaligned stores are not modelled). -/
def storeV (s : State) (k : St) (a v : W) : Option Mem :=
  if !inRam a then none else
  match k with
  | .w => if a.toNat % 4 = 0 then some (wr32 s.ram a v) else none
  | .h => if a.toNat % 2 = 0 then some (wr16 s.ram a v) else none
  | .b => some (wr8 s.ram a v)

/-- The registers of an 8-bit register list, ascending. -/
def regsOf (list : Nat) : List (Fin 16) :=
  ((List.range 8).filter fun i => list.testBit i).map reg

/-- Load `k` consecutive words from the aligned address `a`. -/
def loadWords (s : State) (rom : Mem) (a : W) : Nat → Option (List W)
  | 0 => some []
  | k + 1 => do
    let m ← s.src rom a
    let rest ← loadWords s rom (a + 4) k
    return rd32 m a :: rest

/-- Store words at consecutive addresses from the aligned address `a`. -/
def storeWords (m : Mem) (a : W) : List W → Option Mem
  | [] => some m
  | v :: vs => if inRam a then storeWords (wr32 m a v) (a + 4) vs else none

def setRegs (s : State) : List (Fin 16) → List W → State
  | r :: rs, v :: vs => setRegs (s.set r v) rs vs
  | _, _ => s

def offVal (s : State) : Off → W
  | .reg ro => s.rv ro
  | .imm n => BitVec.ofNat 32 n

/-- Execute a decoded instruction at `s.pc` (hardware behaviour). -/
def exec (cfg : Cfg) (rom : Mem) (s : State) (i : Instr) : StepResult :=
  let a := s.pc
  let nx (t : State) : StepResult := .ok (t.set 15 (a + 2))
  let jump (t : State) (target : W) : StepResult := .ok (t.set 15 target)
  match i with
  -- 1 (THUMB.1)
  | .shiftImm op rd rs imm5 =>
    let (res, c) := shiftC op (s.rv rs) (immAmount op imm5) s.c
    nx { (s.set rd res).setNZ res with c := c }
  -- 2 (THUMB.2)
  | .addSub sub rd rs op2 =>
    let y := offVal s op2
    let (res, c, v) := if sub then awc (s.rv rs) (~~~y) true else awc (s.rv rs) y false
    nx ((s.set rd res).setNZCV res c v)
  -- 3 (THUMB.3)
  | .imm8 op rd imm =>
    let y := BitVec.ofNat 32 imm
    let x := s.rv rd
    match op with
    | 0 => nx ((s.set rd y).setNZ y)
    | 1 => let (res, c, v) := awc x (~~~y) true; nx (s.setNZCV res c v)
    | 2 => let (res, c, v) := awc x y false; nx ((s.set rd res).setNZCV res c v)
    | _ => let (res, c, v) := awc x (~~~y) true; nx ((s.set rd res).setNZCV res c v)
  -- 4 (THUMB.4)
  | .alu op rd rs =>
    let x := s.rv rd
    let y := s.rv rs
    let logic (res : W) := nx ((s.set rd res).setNZ res)
    let arith (res : W × Bool × Bool) := nx ((s.set rd res.1).setNZCV res.1 res.2.1 res.2.2)
    let cmpr (res : W × Bool × Bool) := nx (s.setNZCV res.1 res.2.1 res.2.2)
    let sh (k : Shift) :=
      let (res, c) := shiftC k x (y.toNat % 256) s.c
      nx { (s.set rd res).setNZ res with c := c }
    match op with
    | .and => logic (x &&& y)
    | .eor => logic (x ^^^ y)
    | .lsl => sh .lsl
    | .lsr => sh .lsr
    | .asr => sh .asr
    | .adc => arith (awc x y s.c)
    | .sbc => arith (awc x (~~~y) s.c)
    | .ror => sh .ror
    | .tst => nx (s.setNZ (x &&& y))
    | .neg => arith (awc 0 (~~~y) true)
    | .cmp => cmpr (awc x (~~~y) true)
    | .cmn => cmpr (awc x y false)
    | .orr => logic (x ||| y)
    | .mul =>
      let res := x * y
      nx { (s.set rd res).setNZ res with c := cfg.mulC x y s.c }
    | .bic => logic (x &&& ~~~y)
    | .mvn => logic (~~~y)
  -- 5 (THUMB.5): writing pc clears bit 0 and stays in Thumb state
  | .hiAdd rd rs =>
    let res := s.rv rd + s.rv rs
    if rd = 15 then jump s (res &&& ~~~1) else nx (s.set rd res)
  | .hiCmp rd rs =>
    let (res, c, v) := awc (s.rv rd) (~~~(s.rv rs)) true
    nx (s.setNZCV res c v)
  | .hiMov rd rs =>
    let res := s.rv rs
    if rd = 15 then jump s (res &&& ~~~1) else nx (s.set rd res)
  | .bx rs =>
    let t := s.rv rs
    if t.getLsbD 0 then jump s (t &&& ~~~1) else .fault (.armState a t)
  -- 6 (THUMB.6)
  | .ldrLit rd off =>
    let ad := ((a + 4) &&& ~~~3) + BitVec.ofNat 32 off
    match loadV s rom .w ad with
    | some v => nx (s.set rd v)
    | none => .fault (.abort a ad)
  -- 7–11 (THUMB.7–11)
  | .load k rd rb off =>
    let ad := s.rv rb + offVal s off
    match loadV s rom k ad with
    | some v => nx (s.set rd v)
    | none => .fault (.abort a ad)
  | .store k rd rb off =>
    let ad := s.rv rb + offVal s off
    match storeV s k ad (s.rv rd) with
    | some m => nx { s with ram := m }
    | none => .fault (.abort a ad)
  -- 12 (THUMB.12)
  | .addr sp rd off =>
    let base := if sp then s.r 13 else (a + 4) &&& ~~~3
    nx (s.set rd (base + BitVec.ofNat 32 off))
  -- 13 (THUMB.13)
  | .addSp neg off =>
    let o := BitVec.ofNat 32 off
    nx (s.set 13 (if neg then s.r 13 - o else s.r 13 + o))
  -- 14 (THUMB.14): transfers use the word-aligned address; the written-back
  -- stack pointer is not aligned
  | .push lr list =>
    let regs := regsOf list ++ (if lr then [14] else [])
    if regs = [] then .fault (.unsupported a) else
    let base := s.r 13 - BitVec.ofNat 32 (4 * regs.length)
    match storeWords s.ram (base &&& ~~~3) (regs.map s.rv) with
    | some m => nx { (s.set 13 base) with ram := m }
    | none => .fault (.abort a base)
  | .pop pc list =>
    let regs := regsOf list
    let k := regs.length + (if pc then 1 else 0)
    if k = 0 then .fault (.unsupported a) else
    let sp := s.r 13
    match loadWords s rom (sp &&& ~~~3) k with
    | none => .fault (.abort a sp)
    | some vs =>
      let t := (setRegs s regs vs).set 13 (sp + BitVec.ofNat 32 (4 * k))
      if pc then jump t ((vs.getD regs.length 0) &&& ~~~1) else nx t
  -- 15 (THUMB.15)
  | .stmia rb list =>
    let regs := regsOf list
    let b := s.r rb
    if regs = [] then
      -- empty list: stores pc + 6, base += 0x40
      match storeWords s.ram (b &&& ~~~3) [a + 6] with
      | some m => nx { (s.set rb (b + 0x40)) with ram := m }
      | none => .fault (.abort a b)
    else
      let nb := b + BitVec.ofNat 32 (4 * regs.length)
      -- the base, if in the list, is stored as its old value when it is the
      -- lowest register and as the written-back value otherwise
      let vals := regs.map fun r => if r = rb ∧ regs.head? ≠ some rb then nb else s.rv r
      match storeWords s.ram (b &&& ~~~3) vals with
      | some m => nx { (s.set rb nb) with ram := m }
      | none => .fault (.abort a b)
  | .ldmia rb list =>
    let regs := regsOf list
    let b := s.r rb
    if regs = [] then
      -- empty list: loads pc, base += 0x40
      match loadWords s rom (b &&& ~~~3) 1 with
      | some vs => jump (s.set rb (b + 0x40)) ((vs.getD 0 0) &&& ~~~1)
      | none => .fault (.abort a b)
    else
      -- the base, if in the list, keeps its loaded value (no writeback)
      match loadWords s rom (b &&& ~~~3) regs.length with
      | some vs =>
        let t := setRegs s regs vs
        nx (if rb ∈ regs then t else t.set rb (b + BitVec.ofNat 32 (4 * regs.length)))
      | none => .fault (.abort a b)
  -- 16 (THUMB.16)
  | .bcond cnd off => if cnd.holds s then jump s (a + 4 + off) else nx s
  -- 17 (THUMB.17): reported to the caller (the BIOS is not part of this model)
  | .swi n => .swi n (s.set 15 (a + 2))
  -- 18 (THUMB.18)
  | .b off => jump s (a + 4 + off)
  -- 19 (THUMB.19): two independent halves
  | .blHi off11 => nx (s.set 14 (a + 4 + (sext 11 off11 <<< 12)))
  | .blLo off11 =>
    let t := s.r 14 + BitVec.ofNat 32 (off11 * 2)
    if t.getLsbD 0 then .fault (.unsupported a)
    else jump (s.set 14 ((a + 2) ||| 1)) t

/-- One hardware step. -/
def stepHW (cfg : Cfg) (rom : Mem) (s : State) : StepResult :=
  match fetch rom s.pc with
  | none => .fault (.fetch s.pc)
  | some h =>
    match decode h with
    | none => .fault (.undefined s.pc h)
    | some i => exec cfg rom s i

def aligned (a : W) (k : Nat) : Bool := a.toNat % k = 0

def ldSize : Ld → Nat
  | .w => 4 | .h => 2 | .sh => 2 | .b => 1 | .sb => 1

def stSize : St → Nat
  | .w => 4 | .h => 2 | .b => 1

/-- The strict-mode side condition: the instruction relies on no ARM7TDMI
quirk and on nothing the ARM ARM calls UNPREDICTABLE (misaligned accesses,
`mul` with `rd = rs`, empty lists, the base register in an `ldmia`/`stmia`
list, high-register `add`/`cmp` involving `pc`). -/
def strictInstr (s : State) (i : Instr) : Bool :=
  match i with
  | .load k _ rb off => aligned (s.rv rb + offVal s off) (ldSize k)
  | .store k _ rb off => aligned (s.rv rb + offVal s off) (stSize k)
  | .alu .mul rd rs => rd != rs
  | .hiAdd rd rs => rd != 15 && rs != 15
  | .hiCmp rd rs => rd != 15 && rs != 15
  | .push _ _ => aligned (s.r 13) 4
  | .pop _ _ => aligned (s.r 13) 4
  | .stmia rb list => aligned (s.r rb) 4 && list != 0 && !(regsOf list).contains rb
  | .ldmia rb list => aligned (s.r rb) 4 && list != 0 && !(regsOf list).contains rb
  | _ => true

def strictOK (rom : Mem) (s : State) : Bool :=
  match fetch rom s.pc with
  | some h => match decode h with
    | some i => strictInstr s i
    | none => true
  | none => true

/-- One strict step: the step used in proofs. -/
def step (cfg : Cfg) (rom : Mem) (s : State) : StepResult :=
  if strictOK rom s then stepHW cfg rom s else .fault (.unpredictable s.pc)

/-! ## Runs -/

inductive RunResult where
  | stopped (s : State)
  | swi (n : Nat) (s : State)
  | fault (f : Fault)
  | outOfFuel (s : State)

/-- Run `f` for at most `fuel` steps, stopping (before fetching) as soon as the
`pc` satisfies `stop`. -/
def run (f : State → StepResult) (stop : W → Bool) : Nat → State → RunResult
  | 0, s => if stop s.pc then .stopped s else .outOfFuel s
  | fuel + 1, s =>
    if stop s.pc then .stopped s else
    match f s with
    | .ok s' => run f stop fuel s'
    | .swi n s' => .swi n s'
    | .fault e => .fault e

end SafariRom.Thumb
