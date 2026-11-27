import Safari.Rom.Glue
import SafariRom.Proof.Agree

/-!
# The main theorem over FireRed's machine code

`main_rom : MainStatementRom`: the paper's optimality theorem, with every
routine of a turn computed by running the cartridge's machine code on the
Thumb model and the GBA layer. Needs the local ROM build (`tools/build_rom.sh`,
`tools/extract_rom.py`), which generates `SafariRom/Footprint.lean`.
-/

namespace Safari

theorem main_rom : MainStatementRom :=
  main_rom_of_agree fun cfg rom hrom e he hist c v hc a d => by
    rw [← turnOf_spec]
    exact SafariRom.Sym.romTurn_agree cfg rom hrom e he hist c v hc a d

end Safari
