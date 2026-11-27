# Trusted base

What a reader must accept for `Safari.main_spec` to mean what it says.

## Definitions to review

`SafariCompute/Types.lean`, `SafariCompute/Spec.lean`,
`Safari/Statement/Game.lean`, `Safari/Statement/Table.lean`,
`Safari/Statement/Main.lean` (see `README.md`). Everything else is proof.

## Assumptions

| | Assumption | Status in Milestone A |
|---|---|---|
| A1 | Successive `Random()` outputs are independent and uniform on 0…65535 (excludes RNG manipulation). | built into `capW` |
| A2 | The GBA BIOS call `Sqrt` (`svc 0x8`) returns the floor square root. | `Nat.sqrt` in `shakeRoot` |
| A3 | Each turn the engine runs the flee check, then the player's routine, then `HandleAction_WatchesCarefully`; the encounter ends on capture, flee, run, or a failed last ball. | `specTurn` |
| A7 | Encounter start: 30 balls, base catch/escape factors, no counters, full HP, no status, Safari battle flags. | `initState`, `ballOdds` |
| A8 | Nothing the player sees depends on the hidden counter beyond the message and the throw outcome. | `Obs` |
| C | `SafariCompute/Spec.lean` faithfully transcribes the C routines. | **trusted in Milestone A**; Milestone B replaces it with a proof against the machine code |
| A10 | The Lean kernel, and the Lean compiler for `native_decide`. | six `native_decide` uses |

The `native_decide` uses (each appears as an auto-generated axiom in
`#print axioms`):

* `cert30_ok` — the 30-ball certificate check (~2.5 million belief states).
* `lower30_ok` — the table strategy's exact value (583 states).
* `flee_card_all`, `roll_card`, `shakeThreshold_le` — exhaustive counts over
  the 65536 values of one draw (or the 255 possible odds).

The certificate data itself is produced by unverified solvers; only the
checkers' results are trusted, and their soundness is proved.

## Milestone B: the Thumb model (step B2)

`main_spec` does not depend on this yet; step B3 will prove that the ROM's
machine code implements `SafariCompute/Spec.lean`, which removes assumption C
and adds the following to the trusted base instead.

| | Assumption | Where |
|---|---|---|
| T1 | `SafariRom/Thumb.lean` (`stepHW`) describes what the GBA's ARM7TDMI does on every Thumb step it does not report as a fault. | trusted definition, validated below |
| T2 | Only Thumb code runs in the routines: no interrupts, DMA, or ARM-state code (assumption A4). | scope of the model |
| T3 | The carry flag after `mul` is unknown (`Cfg.mulC`); theorems quantify over it. | not an assumption once B3 quantifies |

The model faults instead of guessing on behaviour that neither validation
source checks (misaligned stores, `push`/`pop` with an empty list, an odd target
from a lone second half of `bl`, encodings the data sheet leaves undefined, and
the ARMv5+ encodings). A fault never helps a proof: a theorem that a routine
runs without faulting and computes `x` is a statement about the real CPU.
Proofs use the strict mode `step`, which additionally faults on the ARM7TDMI
quirks (misaligned loads and bases, empty or base-containing register lists)
and on behaviour the ARM ARM calls UNPREDICTABLE (`mul` with `rd = rs`,
high-register `add`/`cmp` with `pc`). By definition, a strict step that does not
fault is a hardware step (`step_hw`, `run_strict_hw` in `ThumbLemmas.lean`), so
the validation of `stepHW` covers every step a proof relies on.

### Validation of T1

| Check | Tool | Result |
|---|---|---|
| Differential test against unicorn 2.1.4's TI925T core (ARMv4T): every format, special and random operands, region edges, every `push`/`pop` and `ldmia`/`stmia` encoding, all conditions × flags, `bl` pairs and halves, every SWI number, and every halfword from three canonical states. Compared: outcome, r0–r15, NZCV (C masked after `mul`), every byte unicorn wrote. | `tools/diff_thumb.py` | 435,632 cases: 407,991 agree, 27,641 excluded (per reason below), 0 mismatches |
| The real FireRed routines (`Random`, the four division routines, the Safari handlers, `Cmd_if_random_safari_flee`, `Cmd_handleballthrow` up to its BIOS call) from random battle states in both emulators, with the ROM image from `tools/build_rom.sh`. The bait, rock, flee, `Random` and division results are also checked against the C-level spec. | `tools/diff_thumb.py --routines` | 560,000 runs agree, 0 mismatches; the spec agrees on all 530,000 runs it is checked on |
| The decoder against `arm-none-eabi-objdump -m armv4t` on all 59,392 halfwords below `0xE800` (later-architecture encodings must be undefined). | `tools/check_decoder.py` | 59,392 of 59,392 agree |
| jsmolka's `thumb.gba` (gba-tests `a7113b6`, MIT), which checks the ARM7TDMI quirks unicorn does not model (rotated misaligned loads, misaligned and empty `ldmia`/`stmia`/`push`/`pop`, base in list). Its ARM start-up code and its one ARM detour run in unicorn. | `tools/run_gba_tests.py` | all tests pass (`r7 = 0`); each of the 12 unexecuted halfwords that is not a failure stub is listed and explained in the script |
| Mutation tests: each of 16 deliberately broken models must fail at least one of the checks above. | `tools/mutants.py` | 16 of 16 caught (3 only by unicorn, 2 only by `thumb.gba`) |

Cases where unicorn and the ARM7TDMI legitimately differ are excluded by one
predicate (`exclusion` in `tools/diff_thumb.py`) and counted per reason in the
report: ARMv5/Thumb-2 encodings that unicorn's TI925T core executes (`blx`
suffix, `cbz`/`cbnz`, `it`/hints), format 5 with two low registers, a lone
first half of `bl` (unicorn needs the pair), and the `ldmia`/`stmia` quirks that
`thumb.gba` checks instead. Misaligned accesses are not generated for unicorn,
which does not rotate; `thumb.gba` checks them.
