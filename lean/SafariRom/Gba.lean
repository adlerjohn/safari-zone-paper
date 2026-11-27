import SafariRom.Thumb
import SafariRom.Symbols

/-!
# The GBA layer around the Thumb model (trusted)

The verified routines run on `Thumb.stepHW`, except for three things that are
not machine code of the routines and are modelled by assumption:

* `Random` returns the next element of a queue of draws (assumption A1, the
  i.i.d. idealization: `capW` averages over all draw vectors);
* the BIOS call `svc 0x8` (`Sqrt`) returns the floor square root (A2);
* `GetMonData2(gEnemyParty, MON_DATA_SPECIES)` returns `SPECIES_CHANSEY` (A7:
  the wild mon is Chansey).

Each of these may change other state as real code would: it overwrites r1–r3,
r12, the flags, and the RAM the real routine may write (`gRngValue` for
`Random`, the 512 bytes below the stack pointer for `GetMonData2`, the BIOS
stack area `0x03007E40–0x03007FFF` for `svc`) with values from an arbitrary
oracle `junk`, indexed by the number of intercepted calls so far.
-/

namespace SafariRom.Gba

open Thumb

/-- `MON_DATA_SPECIES` (`include/constants/pokemon.h:16`). -/
def MON_DATA_SPECIES : Nat := 11
/-- `SPECIES_CHANSEY` (`include/constants/species.h:117`). -/
def SPECIES_CHANSEY : Nat := 113

/-- What an intercepted call leaves in the state it may change. -/
structure Junk where
  r : Fin 16 → W
  n : Bool
  z : Bool
  c : Bool
  v : Bool
  ram : Mem

/-- The machine state, the remaining `Random()` outputs, and the number of
intercepted calls so far. -/
structure GState where
  cpu : State
  draws : List Nat
  calls : Nat

/-- Overwrite r1–r3, r12, the flags, and RAM in `[lo, hi)` with junk. -/
def clobber (j : Junk) (s : State) (lo hi : Nat) : State :=
  { s with
    r := fun i => if i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 12 then j.r i else s.r i
    n := j.n, z := j.z, c := j.c, v := j.v
    ram := fun a => if lo ≤ a.toNat ∧ a.toNat < hi then j.ram a else s.ram a }

/-- Return to the caller (`bx lr`; `lr` must be a Thumb address). -/
def ret (s : State) : Option State :=
  if (s.r 14).getLsbD 0 then some (s.set 15 (s.r 14 &&& ~~~1)) else none

inductive GStep where
  | ok (g : GState)
  | fault

/-- One step of the GBA layer. -/
def gbaStep (cfg : Cfg) (rom : Mem) (junk : Nat → Junk) (g : GState) : GStep :=
  let s := g.cpu
  let j := junk g.calls
  if s.pc = BitVec.ofNat 32 sym_Random then
    match g.draws with
    | r :: rs =>
      match ret ((clobber j s 0x03005000 0x03005004).set 0 (BitVec.ofNat 32 r)) with
      | some s' => .ok ⟨s', rs, g.calls + 1⟩
      | none => .fault
    | [] => .fault
  else if s.pc = BitVec.ofNat 32 sym_GetMonData2 then
    if s.r 0 = BitVec.ofNat 32 sym_gEnemyParty ∧ s.r 1 = BitVec.ofNat 32 MON_DATA_SPECIES then
      let sp := (s.r 13).toNat
      match ret ((clobber j s (sp - 0x200) sp).set 0 (BitVec.ofNat 32 SPECIES_CHANSEY)) with
      | some s' => .ok ⟨s', g.draws, g.calls + 1⟩
      | none => .fault
    else .fault
  else
    match stepHW cfg rom s with
    | .ok s' => .ok { g with cpu := s' }
    | .swi 8 s' =>
      .ok ⟨(clobber j s' 0x03007E40 0x03008000).set 0
            (BitVec.ofNat 32 (Nat.sqrt (s'.r 0).toNat)), g.draws, g.calls + 1⟩
    | _ => .fault

inductive GRun where
  | stopped (g : GState)
  | fault
  | outOfFuel (g : GState)

/-- Run for at most `fuel` steps, stopping (before the step) when `stop` holds
of the `pc`. -/
def grun (cfg : Cfg) (rom : Mem) (junk : Nat → Junk) (stop : W → Bool) :
    Nat → GState → GRun
  | 0, g => if stop g.cpu.pc then .stopped g else .outOfFuel g
  | fuel + 1, g =>
    if stop g.cpu.pc then .stopped g else
    match gbaStep cfg rom junk g with
    | .ok g' => grun cfg rom junk stop fuel g'
    | .fault => .fault

end SafariRom.Gba
