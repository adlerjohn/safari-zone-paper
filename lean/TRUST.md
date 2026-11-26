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
