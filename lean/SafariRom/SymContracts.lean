import SafariRom.Sym
import SafariRom.Footprint
import SafariCompute.Cert

/-!
# The division-routine contracts, checked by enumeration (not trusted)

The executor replaces the calls to `__umodsi3` and the maxHP `__divsi3` call
by contracts. `checkUmod` and `checkDiv` run the callees themselves, with
contracts switched off, on every input the callers use;
`SafariRom/Proof/Contracts.lean` turns them into proofs of the contracts.
-/

/- The checkers are functions of `Unit` and closed terms are not hoisted, so that
loading this module's shared library does not run them. -/
set_option compiler.extract_closed false

namespace SafariRom.Sym

open Thumb Safari

def footprintArr : List (Nat × Array UInt8) := footprint.map fun p => (p.1, p.2.toArray)

def ofN (n : Nat) : AV := .val (BitVec.ofNat 32 n)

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

def checkUmod (_ : Unit) : Bool :=
  [5, 100].all fun m => (List.range 65536).all fun x => calleeOK umodEntry x m (x % m)

def divAs : List Nat := factorSet.map fun F => u8 (F * 1275 / 100) * 15 / 10

def checkDiv (_ : Unit) : Bool :=
  divAs.all fun a => (List.range 65535).all fun m =>
    calleeOK divEntry (a * (m + 1)) (3 * (m + 1)) (a / 3)

end SafariRom.Sym
