# Trusted base

There are two top-level theorems:

* `Safari.main_spec : MainStatementSpec` (Milestone A), over a C-level
  transcription of the game's routines (`SafariCompute/Spec.lean`);
* `Safari.main_rom : MainStatementRom` (Milestone B), the same optimality
  theorem with every routine of a turn computed by running FireRed's machine
  code on a model of the GBA's CPU. It replaces assumption C below by proofs.

This file lists what a reader must accept for each to mean what it says.

# `main_spec` (Milestone A)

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
| C | `SafariCompute/Spec.lean` faithfully transcribes the C routines. | **trusted by `main_spec`**; `main_rom` replaces it with proofs against the machine code |
| A10 | The Lean kernel, and the Lean compiler for `native_decide`. | six `native_decide` uses |

The `native_decide` uses (each appears as an auto-generated axiom in
`#print axioms`):

* `cert30_ok` — the 30-ball certificate check (~2.5 million belief states).
* `lower30_ok` — the table strategy's exact value (583 states).
* `flee_card_all`, `roll_card`, `shakeThreshold_le` — exhaustive counts over
  the 65536 values of one draw (or the 255 possible odds).

The certificate data itself is produced by unverified solvers; only the
checkers' results are trusted, and their soundness is proved.

# `main_rom` (Milestone B)

`main_rom` needs the local ROM build: `tools/build_rom.sh` rebuilds the
cartridge from the decompilation and checks it against the retail SHA1, and
`tools/extract_rom.py` writes the bytes the proof uses to the generated, not
committed, `SafariRom/Footprint.lean` (ROM bytes are copyrighted).

## Definitions to review

* `SafariRom/Thumb.lean` — the CPU (`stepHW`; T1 below).
* `SafariRom/Gba.lean` — the GBA layer: `stepHW` plus three intercepts
  (A1, A2, A7 below).
* `SafariCompute/Turn.lean` — `turnOf`: the order in which the battle engine
  runs the routines within one turn (A3), with the routines as parameters.
* `SafariRom/Routines.lean` — how each routine is run (the Safari state written
  into the call context's RAM, run from the entry to the return address, or to
  `SetMonData` for a capture) and how its result is read back; anything
  unexpected (a fault, running out of fuel, an unknown result value) makes the
  turn `stuck`, which counts as a capture. `Env.Valid` and `CallsValid` (A3′).
* `Safari/Statement/Rom.lean` — `RomMatches` and `MainStatementRom`.
* `SafariRom/Symbols.lean` — the addresses of the routines and RAM variables
  named above, generated from the ELF of the SHA1-checked build.
* From Milestone A: `SafariCompute/Types.lean`, `Safari/Statement/Game.lean`
  (`capW`), `Safari/Statement/Table.lean`, `Safari/Statement/Main.lean`, and
  from `SafariCompute/Spec.lean` only the start state (`initState`, `chansey`,
  `catchFactorInit`, `escapeFactorInit`).

The routine transcriptions in `SafariCompute/Spec.lean` (`fleeCheck`,
`throwBait`, `throwRock`, `watchesCarefully`, `ballOdds`, `shakeCount`, …) are
no longer trusted: `SafariRom/Proof/Routines.lean` proves that the ROM's
routines compute them on every input a turn can pass them.

## Assumptions

| | Assumption | Where |
|---|---|---|
| A1 | Each `Random()` call returns the next draw; the draws are independent and uniform on 0…65535. | `Random` intercept in `gbaStep`; `capW` |
| A2 | The BIOS call `Sqrt` (`svc 0x8`) returns the floor square root. | `svc 8` in `gbaStep` |
| A3 | Each turn the engine runs the routines in the order of `turnOf`. | `SafariCompute/Turn.lean` |
| A3′ | At each routine call the engine's state satisfies `CallsValid` (below). | `Env.Valid` |
| A7 | The encounter starts with 30 balls and the base factors; the wild mon is Chansey (the species query returns `SPECIES_CHANSEY`), at full HP with no status; `1 ≤ maxHP < 65536`. | `initState`, `GetMonData2` intercept, `BallOK`, `Env.Valid` |
| A8 | Nothing the player sees depends on the hidden counter beyond the message and the throw outcome. | `Obs` |
| T1 | `stepHW` describes what the ARM7TDMI does on every Thumb step it does not report as a fault. | validated below |
| T2 | Only Thumb code runs in the routines: no interrupts, DMA, or ARM-state code. | scope of the model |
| R | `rom` holds the cartridge's bytes in the proof footprint. | hypothesis `RomMatches rom` |
| A10 | The Lean kernel, and the Lean compiler for `native_decide` and `bv_decide`. | `main_spec`'s `native_decide` uses, eight more, and seven `bv_decide` lemmas |

Each intercepted call (`Random`, `Sqrt`, the species query) also overwrites
r1–r3, r12, the flags, and the RAM the real routine may write (`gRngValue`, the
512 bytes below the stack pointer, the BIOS stack area) with values from an
arbitrary oracle, so the model does not assume what those values are. The carry
flag after `mul` is unknown on the ARM7TDMI; the theorem quantifies over it
(`Cfg.mulC`).

`CallsValid` is what the unverified rest of the battle engine guarantees when
it calls a routine. The call contexts come from the environment as a function
of the actions and draws so far, so they may differ from turn to turn; at each
call:

* `pc` is the routine's entry; the return address is a Thumb address outside
  the verified code, the intercepted routines and `SetMonData`;
* `sp` is word aligned in `[0x030074C0, 0x03007E40]` (the user stack, above
  IWRAM's statics); `gBattleStruct` is word aligned in the heap `gHeap`;
* `gBattleTypeFlags` has none of the link, trainer, ghost, old-man and
  Poké Dude bits;
* at the flee call, `sAIScriptPtr` is `AI_Safari` (the Safari AI script);
* at the ball call, the battle controllers are idle, the last used item is the
  Safari Ball, the attacker is the player (battler 0), and the wild mon has
  `hp = maxHP` and no status.

All other registers and RAM are arbitrary.

## What is proved rather than trusted

* `SafariRom/Sym.lean` — a symbolic executor for Thumb code over abstract
  values (constants, `k·x + c` in symbols, intervals) with tracked RAM cells;
  `SafariRom/Proof/*` proves it sound (`arun_sound`: every concrete state the
  start state describes runs, through the GBA layer, to a state the final
  abstract state describes).
* `SafariRom/SymContracts.lean`, `SafariRom/SymCheck.lean` — the checks the
  executor runs: the library division routines on every input the callers use
  (`SafariRom/Proof/Contracts.lean`), and each Safari routine from one abstract
  call state per input class (`SafariRom/Proof/Routines.lean`).
* `SafariRom/Proof/Agree.lean` and `Safari/Rom/Glue.lean` — the ROM turn
  equals the C-level turn on every reachable state, so `capW` is the same and
  `main_rom` follows from `main_spec`.

The `native_decide` uses added by `main_rom` (on top of `main_spec`'s six):

* `checkUmod_ok`, `checkDiv_ok` — `__umodsi3(x, m)` for all `x < 2¹⁶`,
  `m ∈ {5, 100}`, and `__divsi3(a·M, 3M)` for all `M ∈ [1, 65535]` and the ten
  catch-rate values `a` (about 790,000 callee runs, 3 minutes).
* `checkFlee_ok`, `checkBait_ok`, `checkRock_ok`, `checkWatch_ok`,
  `checkThrow_ok`, `checkBall_ok` — one symbolic run per counter value, catch
  factor and draw class (about 2 seconds).

Seven bit-vector lemmas of the soundness proof use `bv_decide`
(`and_not_of_mod`, `and_zero_of_mask`, `even_add_one_and`, `even_add_one_lsb`,
`lr_facts`, `readN_wr_same`, `rotateRight_zero`), which checks a SAT solver's
LRAT certificate with compiled code; each also appears as an auto-generated
axiom. `#print axioms Safari.main_rom` lists exactly these, `main_spec`'s, and
`propext`, `Classical.choice`, `Quot.sound`.

## The Thumb model (T1, T2)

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
