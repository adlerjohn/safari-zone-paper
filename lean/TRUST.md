# Trusted base

What a reader must accept for `Safari.main_spec`, `Safari.main_table`,
`Safari.main_strict`, `Safari.main_table_strict`, `Safari.main_random` and
`Safari.main_history` to mean what they say.

## Definitions to review

`SafariCompute/Types.lean`, `SafariCompute/Spec.lean`,
`Safari/Statement/Game.lean`, `Safari/Statement/Table.lean`,
`Safari/Statement/Main.lean`, and for the other theorems also
`Safari/Statement/Rows.lean`, `Safari/Statement/Strict.lean`,
`Safari/Statement/Random.lean` and `Safari/Statement/History.lean` (see
`README.md`), about 640 lines in all. Everything else is proof.

## Assumptions

| | Assumption | Where |
|---|---|---|
| A1 | Successive `Random()` outputs are independent and uniform on 0…65535 (excludes RNG manipulation; see the paper's Remark 1 for the size of the deviation of the real generator). | built into `capW` |
| A2 | The GBA BIOS call `Sqrt` (`svc 0x8`) returns the floor square root. | `Nat.sqrt` in `shakeRoot` |
| A3 | Each turn the engine runs the flee check, then the player's routine, then `HandleAction_WatchesCarefully`; the encounter ends on capture, flee, run, or a failed last ball. | `specTurn` |
| A4 | Encounter start: base catch and escape factors, no counters, full HP, no status, Safari battle flags; 30 balls for `main_spec`. A checkpoint of `main_table` is the same state with `n` balls and catch factor `F`. | `initState`, `checkpoint`, `ballOdds` |
| A5 | Nothing the player sees depends on the hidden counter beyond the message and the throw outcome. | `Obs` |
| A6 | The Lean kernel, and the Lean compiler for `native_decide`. | `check30_ok`, `lower30_ok`, `roll_card`, `flee_card_all`, `shakeThreshold_le` (see `README.md`) |
| C | `SafariCompute/Spec.lean` faithfully transcribes the C routines. | trusted (see below) |

The certificate data itself is produced by unverified solvers; only the
checkers' results are trusted, and their soundness is proved.

## Assumption C

Every function in `SafariCompute/Spec.lean` cites the lines of
`pret/pokefirered` (commit `ce6406d`) it transcribes. On 2026-12-12 each was
re-read against those lines: the encounter start (`battle_main.c:2282-2287`),
the flee check (`battle_ai_script_commands.c:1804-1827`, run every turn by
`AI_Safari` in `data/battle_ai_scripts.s`), the bait and rock handlers
(`battle_main.c:4382-4412`), `HandleAction_WatchesCarefully` with the
catch-factor reset (`battle_main.c:4334-4369`), the Safari Ball throw
(`battle_script_commands.c:9463-9614`, bonus 15 at line 813, shake loop
bound `BALL_3_SHAKES_SUCCESS = 4`), the end on a failed last ball
(`battle_scripts_2.s:105-114`), the player-first turn order in Safari battles
(`battle_main.c:3537-3545`), the `u8` widths of the Safari fields
(`include/battle.h`) and Chansey's species data (`species_info.h:3286`). No
discrepancy was found.

An earlier version of this formalization also proved, against FireRed's machine
code run on a model of the GBA's CPU, that the ROM's routines compute exactly
the functions of this `Spec.lean` (commit `dfc2e46`, `Safari.main_rom`). That
proof is not part of this repository, so here assumption C is trusted rather
than proved.

## Scope

* `Strategy` is a deterministic function of the observation history.
  `main_random` covers randomized strategies: after each history the player
  picks each action with some probability, using randomness of their own
  that is independent of the game's draws (`capR` builds this independence
  in, as `capW` builds in A1). None beats `Vstar`, or the table from a
  checkpoint.
* `capW` counts unmodelled behaviour (`stuck`) as a capture, which only makes
  the upper bound harder to prove. `main_strict` and `main_table_strict`
  prove the same statements with `stuck` counted as a failure, so no clause
  depends on the convention.
* `main_table` starts each strategy at a checkpoint with an empty history.
  `main_history` covers a checkpoint reached partway through an encounter,
  by any sequence of actions and possible draws: the hidden state there is
  the checkpoint state of the ball count and catch factor seen so far, and,
  if that factor is 2 or 3 (the table's two columns), a strategy that may
  use the history gains nothing from it.
