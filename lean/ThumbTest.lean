import SafariRom.Thumb
import Std.Data.HashMap

/-!
# `thumbtest`: run the Thumb model on test vectors

Not part of any proof; used by `tools/diff_thumb.py` and
`tools/run_gba_tests.py`. Reads lines from stdin:

* `ROMFILE <path> <base>` — background ROM image (bytes at `base` onwards);
  without it the ROM background is 0.
* `CASE <id> <mode> <fuel> <stop> <pc> <r0> … <r14> <nzcv> <trace>
   <nrom> (<addr> <bytes>)* <nram> (<addr> <bytes>)* <nchk> (<addr> <len>)*`
  — all numbers hexadecimal; `mode` is `h` (`stepHW`) or `s` (`step`); `stop`
  is an address or `-`; `bytes` is a hex string; RAM and ROM are 0 outside the
  given bytes (and the ROM image).

* `DECODE <lo> <hi>` — print the decoding of every halfword in `[lo, hi)` in
  objdump's syntax (for `tools/check_decoder.py`).

For each case it prints
`<id> <outcome> <r0> … <r15> <nzcv> <bytes of each check window>` and, if
`trace` is 1, a line `TRACE <id> <pc> …` of the executed instruction
addresses. Outcomes: `ok` (fuel used up), `stopped`, `swi:<n>`,
`fault:<kind>:<addr>`; after a fault the registers are those before the
faulting step. The `mul` carry oracle keeps the old carry.
-/

open SafariRom.Thumb

def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def parseHex (s : String) : Option Nat :=
  if s.isEmpty then none else
  s.foldl (fun acc c => do let a ← acc; let d ← hexVal c; return a * 16 + d) (some 0)

def parseBytes (s : String) : Option (List UInt8) :=
  let cs := s.toList
  let rec go : List Char → Option (List UInt8)
    | a :: b :: rest => do
      let x ← hexVal a
      let y ← hexVal b
      return (UInt8.ofNat (x * 16 + y)) :: (← go rest)
    | [] => some []
    | _ => none
  go cs

def hex8 (n : Nat) : String :=
  let s := String.ofList (Nat.toDigits 16 n)
  "".pushn '0' (8 - s.length) ++ s

def hex2 (n : Nat) : String :=
  let s := String.ofList (Nat.toDigits 16 n)
  if s.length < 2 then "0" ++ s else s

structure Img where
  base : Nat
  bytes : ByteArray

def memOf (img : Option Img) (ov : Std.HashMap Nat UInt8) : Mem := fun a =>
  match ov.get? a.toNat with
  | some b => BitVec.ofNat 8 b.toNat
  | none =>
    match img with
    | some i =>
      if i.base ≤ a.toNat ∧ a.toNat < i.base + i.bytes.size then
        BitVec.ofNat 8 (i.bytes.get! (a.toNat - i.base)).toNat
      else 0
    | none => 0

def faultStr : Fault → String
  | .fetch pc => s!"fault:fetch:{hex8 pc.toNat}"
  | .undefined pc _ => s!"fault:undefined:{hex8 pc.toNat}"
  | .armState _ t => s!"fault:arm:{hex8 t.toNat}"
  | .abort _ ad => s!"fault:abort:{hex8 ad.toNat}"
  | .unsupported pc => s!"fault:unsupported:{hex8 pc.toNat}"
  | .unpredictable pc => s!"fault:unpredictable:{hex8 pc.toNat}"

def flagsOf (s : State) : Nat :=
  s.n.toNat * 8 + s.z.toNat * 4 + s.c.toNat * 2 + s.v.toNat

def stateStr (s : State) (chk : List (Nat × Nat)) : String :=
  let regs := (List.range 16).map fun i => hex8 (s.r (reg i)).toNat
  let wins := chk.map fun (a, n) =>
    String.join ((List.range n).map fun k => hex2 (s.ram (BitVec.ofNat 32 (a + k))).toNat)
  " ".intercalate (regs ++ [toString (flagsOf s)] ++ wins)


/-! ## Disassembly (for `tools/check_decoder.py`, in objdump's syntax) -/

def regName (r : Fin 16) : String :=
  match r.val with
  | 10 => "sl" | 11 => "fp" | 12 => "ip" | 13 => "sp" | 14 => "lr" | 15 => "pc"
  | n => s!"r{n}"

def regList (rs : List (Fin 16)) : String := "{" ++ ", ".intercalate (rs.map regName) ++ "}"

def condName : Cond → String
  | .eq => "eq" | .ne => "ne" | .cs => "cs" | .cc => "cc" | .mi => "mi" | .pl => "pl"
  | .vs => "vs" | .vc => "vc" | .hi => "hi" | .ls => "ls" | .ge => "ge" | .lt => "lt"
  | .gt => "gt" | .le => "le"

def aluName : Alu → String
  | .and => "ands" | .eor => "eors" | .lsl => "lsls" | .lsr => "lsrs" | .asr => "asrs"
  | .adc => "adcs" | .sbc => "sbcs" | .ror => "rors" | .tst => "tst" | .neg => "negs"
  | .cmp => "cmp" | .cmn => "cmn" | .orr => "orrs" | .mul => "muls" | .bic => "bics"
  | .mvn => "mvns"

def offStr (rb : Fin 16) : Off → String
  | .reg ro => s!"[{regName rb}, {regName ro}]"
  | .imm n => s!"[{regName rb}, #{n}]"

def showInstr (addr : Nat) : Instr → String
  | .shiftImm .lsl rd rs 0 => s!"movs {regName rd}, {regName rs}"
  | .shiftImm op rd rs n =>
    let m := match op with | .lsl => "lsls" | .lsr => "lsrs" | .asr => "asrs" | .ror => "rors"
    s!"{m} {regName rd}, {regName rs}, #{immAmount op n}"
  | .addSub sub rd rs op2 =>
    let m := if sub then "subs" else "adds"
    let o := match op2 with | .reg r => regName r | .imm n => s!"#{n}"
    s!"{m} {regName rd}, {regName rs}, {o}"
  | .imm8 op rd n =>
    let m := match op with | 0 => "movs" | 1 => "cmp" | 2 => "adds" | _ => "subs"
    s!"{m} {regName rd}, #{n}"
  | .alu op rd rs => s!"{aluName op} {regName rd}, {regName rs}"
  | .hiAdd rd rs => s!"add {regName rd}, {regName rs}"
  | .hiCmp rd rs => s!"cmp {regName rd}, {regName rs}"
  | .hiMov rd rs => s!"mov {regName rd}, {regName rs}"
  | .bx rs => s!"bx {regName rs}"
  | .ldrLit rd off => s!"ldr {regName rd}, [pc, #{off}]"
  | .load k rd rb off =>
    let m := match k with | .w => "ldr" | .b => "ldrb" | .h => "ldrh" | .sb => "ldrsb" | .sh => "ldrsh"
    s!"{m} {regName rd}, {offStr rb off}"
  | .store k rd rb off =>
    let m := match k with | .w => "str" | .b => "strb" | .h => "strh"
    s!"{m} {regName rd}, {offStr rb off}"
  | .addr sp rd off => s!"add {regName rd}, {if sp then "sp" else "pc"}, #{off}"
  | .addSp neg off => s!"{if neg then "sub" else "add"} sp, #{off}"
  | .push lr l => s!"push {regList (regsOf l ++ if lr then [14] else [])}"
  | .pop pc l => s!"pop {regList (regsOf l ++ if pc then [15] else [])}"
  | .stmia rb l => s!"stmia {regName rb}!, {regList (regsOf l)}"
  | .ldmia rb l =>
    s!"ldmia {regName rb}{if (regsOf l).contains rb then "" else "!"}, {regList (regsOf l)}"
  | .bcond c off => s!"b{condName c} 0x{(String.ofList (Nat.toDigits 16 ((addr + 4 + off.toNat) % 2 ^ 32)))}"
  | .swi n => s!"svc {n}"
  | .b off => s!"b 0x{(String.ofList (Nat.toDigits 16 ((addr + 4 + off.toNat) % 2 ^ 32)))}"
  | .blHi off => s!"bl-hi {off}"
  | .blLo off => s!"bl-lo {off}"

def cfg : Cfg := ⟨fun _ _ c => c⟩

/-- Run with a trace of executed addresses (newest first). -/
def runT (f : State → StepResult) (stop : W → Bool) :
    Nat → State → List Nat → (String × State × List Nat)
  | 0, s, tr => (if stop s.pc then "stopped" else "ok", s, tr)
  | k + 1, s, tr =>
    if stop s.pc then ("stopped", s, tr) else
    match f s with
    | .ok s' => runT f stop k s' (s.pc.toNat :: tr)
    | .swi n s' => (s!"swi:{hex2 n}", s', s.pc.toNat :: tr)
    | .fault e => (faultStr e, s, s.pc.toNat :: tr)

def readPairs (toks : List String) (count : Nat) (f : String → String → Option α) :
    Option (List α × List String) :=
  match count, toks with
  | 0, rest => some ([], rest)
  | k + 1, a :: b :: rest => do
    let x ← f a b
    let (xs, rest') ← readPairs rest k f
    return (x :: xs, rest')
  | _, _ => none

def addBytes (m : Std.HashMap Nat UInt8) (a : Nat) (bs : List UInt8) : Std.HashMap Nat UInt8 :=
  (bs.zipIdx).foldl (fun m (b, i) => m.insert (a + i) b) m

def runCase (img : Option Img) (toks : List String) : Option String := do
  let id :: mode :: fuelS :: stopS :: rest := toks | none
  let fuel ← parseHex fuelS
  let stop : W → Bool :=
    match parseHex stopS with
    | some a => fun pc => pc.toNat == a
    | none => fun _ => false
  let nums := rest.take 18
  let rest := rest.drop 18
  let vals ← nums.mapM parseHex
  let pc :: regsFlags := vals | none
  let regs := regsFlags.take 15
  let fl := regsFlags.getD 15 0
  let trace := regsFlags.getD 16 0
  let nromS :: rest := rest | none
  let nrom ← parseHex nromS
  let (romOv, rest) ← readPairs rest nrom fun a b => do return (← parseHex a, ← parseBytes b)
  let nramS :: rest := rest | none
  let nram ← parseHex nramS
  let (ramOv, rest) ← readPairs rest nram fun a b => do return (← parseHex a, ← parseBytes b)
  let nchkS :: rest := rest | none
  let nchk ← parseHex nchkS
  let (chk, _) ← readPairs rest nchk fun a b => do return (← parseHex a, ← parseHex b)
  let romM := romOv.foldl (fun m (a, bs) => addBytes m a bs) {}
  let ramM := ramOv.foldl (fun m (a, bs) => addBytes m a bs) {}
  let rom := memOf img romM
  let s0 : State :=
    { r := fun i => if i = 15 then BitVec.ofNat 32 pc else BitVec.ofNat 32 (regs.getD i.val 0)
      n := fl.testBit 3, z := fl.testBit 2, c := fl.testBit 1, v := fl.testBit 0
      ram := memOf none ramM }
  let f := if mode == "s" then step cfg rom else stepHW cfg rom
  let (out, s, tr) := runT f stop fuel s0 []
  let line := s!"{id} {out} {stateStr s chk}"
  if trace == 1 then
    return line ++ "\nTRACE " ++ id ++ " " ++ " ".intercalate (tr.reverse.map hex8)
  else return line

partial def loop (stdin : IO.FS.Stream) (stdout : IO.FS.Stream) (img : Option Img) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return
  let toks := ((String.ofList (line.toList.filter (fun c => c ≠ '\n' ∧ c ≠ '\r'))).splitOn " ").filter (· ≠ "")
  match toks with
  | "ROMFILE" :: path :: base :: _ =>
    let bytes ← IO.FS.readBinFile path
    loop stdin stdout (some ⟨(parseHex base).getD 0, bytes⟩)
  | "DECODE" :: lo :: hi :: _ =>
    for h in [(parseHex lo).getD 0 : (parseHex hi).getD 0] do
      let txt := match decode (BitVec.ofNat 16 h) with
        | some i => showInstr (2 * h) i
        | none => "undefined"
      stdout.putStrLn s!"{hex8 h} {txt}"
    loop stdin stdout img
  | "CASE" :: rest =>
    match runCase img rest with
    | some out => stdout.putStrLn out
    | none => stdout.putStrLn s!"{rest.headD "?"} parse-error"
    stdout.flush
    loop stdin stdout img
  | _ => loop stdin stdout img

def main : IO Unit := do
  loop (← IO.getStdin) (← IO.getStdout) none
