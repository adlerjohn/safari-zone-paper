import Safari.Statement.Main
import SafariRom.Routines
import SafariRom.Footprint

/-!
# The main theorem over the ROM (statement)

`MainStatementSpec` with every routine of a turn computed by the cartridge's
machine code (`SafariRom/Routines.lean`) instead of the C-level spec. To read
it, see `SafariRom/Thumb.lean` (the CPU), `SafariRom/Gba.lean` (Random, the BIOS
square root, the species query), `SafariCompute/Turn.lean` (how a turn is put
together from the routines) and `SafariRom/Routines.lean` (how each routine is
run, and what the engine guarantees at each call).

`RomMatches rom` says that `rom` holds the cartridge's bytes in the proof
footprint: the executed routines with their literal pools, and three small data
tables (`SafariRom.codeRegions`, `SafariRom.dataRegions`). The bytes are in the
generated `SafariRom/Footprint.lean`; `SafariRom/footprint.sha256` records their
hashes, and `tools/build_rom.sh` checks that the ROM they come from is the retail
cartridge.
-/

namespace Safari

open SafariRom

def RomMatches (rom : Thumb.Mem) : Prop :=
  ∀ p ∈ footprint, ∀ (i : Nat) (h : i < p.2.length),
    rom (BitVec.ofNat 32 (p.1 + i)) = (p.2[i]).toBitVec

/-- The paper's main theorem, over the machine code: for every value of the
`mul` carry flag, every ROM with the cartridge's bytes, and every valid
environment. -/
def MainStatementRom : Prop :=
  ∀ (cfg : Thumb.Cfg) (rom : Thumb.Mem), RomMatches rom → ∀ e : Env, e.Valid →
    (∀ (σ : Strategy) (T : Nat),
        capW (romTurn cfg rom e) σ T [] (initState chansey 30, []) ≤ Vstar) ∧
    (∀ T : Nat, Tmax ≤ T →
        capW (romTurn cfg rom e) tableStrategy T [] (initState chansey 30, []) = Vstar)

end Safari
