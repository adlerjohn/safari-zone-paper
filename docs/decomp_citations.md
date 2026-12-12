# Decompilation citations (pret/pokefirered)

Every game mechanic used in the paper, with its exact location in the
pret/pokefirered decompilation, pinned to commit
`ce6406d8c2eaf46d543c8a2606de0c3cb1951982` (master as of November 2026;
line numbers re-verified against that commit). The project
builds a byte-identical retail ROM, so these C sources are a faithful
rendering of the shipped binary.

## RNG

- `src/random.c` + `include/random.h`
  - `Random()` returns `gRngValue >> 16` after
    `gRngValue = 1103515245 * gRngValue + 24691` (`ISO_RANDOMIZE1`).
  - Full-period LCG mod 2^32 (multiplier ≡ 1 mod 4, odd increment), so each
    16-bit output occurs exactly 2^16 times per period.
  - `65536 % 100 = 36` → residues 0–35 have 656 preimages, 36–99 have 655.
  - `65536 % 5 = 1` → residue 0 (roll of 2 after `% 5 + 2`) has 13108
    preimages, others 13107.

## Species data

- `src/data/pokemon/species_info.h:3286` — Chansey:
  `.catchRate = 30`, `.safariZoneFleeRate = 125`.

## Encounter initialization

- `src/battle_main.c:2282-2287` (in `BattleStartClearSetData`):
  ```c
  gBattleStruct->safariRockThrowCounter = 0;
  gBattleStruct->safariBaitThrowCounter = 0;
  *(&gBattleStruct->safariCatchFactor) =
      gSpeciesInfo[...].catchRate * 100 / 1275;
  *(&gBattleStruct->safariEscapeFactor) =
      gSpeciesInfo[...].safariZoneFleeRate * 100 / 1275;
  if (gBattleStruct->safariEscapeFactor <= 1)
      gBattleStruct->safariEscapeFactor = 2;
  ```
  No minimum is applied to the catch factor at init (Chansey starts at 2).

## Turn order and AI

- `src/battle_main.c:3537-3545` (`SetActionsAndBattlersTurnOrder`): in
  `BATTLE_TYPE_SAFARI`, actions execute in battler order — the player
  (battler 0) always acts before the wild Pokémon.
- `data/battle_ai_scripts.s:3242-3247`:
  ```
  AI_Safari::
      if_random_safari_flee AI_Safari_Flee
      watch
  ```
- `src/battle_ai_script_commands.c:334-340` (`BattleAI_SetupAIData`,
  assignment at line 338): safari battles always use `AI_SCRIPT_SAFARI`.
- `src/battle_ai_script_commands.c:1804-1827` (`Cmd_if_random_safari_flee`),
  the flee check rolled during action selection (start of turn):
  ```c
  if (gBattleStruct->safariRockThrowCounter)
  {
      safariFleeRate = gBattleStruct->safariEscapeFactor * 2;
      if (safariFleeRate > 20) safariFleeRate = 20;
  }
  else if (gBattleStruct->safariBaitThrowCounter != 0)
  {
      safariFleeRate = gBattleStruct->safariEscapeFactor / 4;
      if (safariFleeRate == 0) safariFleeRate = 1;
  }
  else
      safariFleeRate = gBattleStruct->safariEscapeFactor;
  safariFleeRate *= 5;
  if ((u8)(Random() % 100) < safariFleeRate) -> flee
  ```
- The flee executes at the wild Pokémon's action slot (after the player's
  action): `HandleAction_Run`, opponent side → `B_OUTCOME_MON_FLED`
  (`src/battle_main.c:4317-4330`).

## Player actions

- `src/battle_main.c:4382-4396` (`HandleAction_ThrowBait`):
  ```c
  gBattleStruct->safariBaitThrowCounter += Random() % 5 + 2;
  if (gBattleStruct->safariBaitThrowCounter > 6)
      gBattleStruct->safariBaitThrowCounter = 6;
  gBattleStruct->safariRockThrowCounter = 0;
  gBattleStruct->safariCatchFactor >>= 1;
  if (gBattleStruct->safariCatchFactor <= 2)
      gBattleStruct->safariCatchFactor = 3;
  ```
- `src/battle_main.c:4398-4412` (`HandleAction_ThrowRock`):
  ```c
  gBattleStruct->safariRockThrowCounter += Random() % 5 + 2;
  if (gBattleStruct->safariRockThrowCounter > 6)
      gBattleStruct->safariRockThrowCounter = 6;
  gBattleStruct->safariBaitThrowCounter = 0;
  gBattleStruct->safariCatchFactor <<= 1;
  if (gBattleStruct->safariCatchFactor > 20)
      gBattleStruct->safariCatchFactor = 20;
  ```

## Wild Pokémon action (counter decrement, messages, THE ANGER RESET)

- `src/battle_main.c:4334-4369` (`HandleAction_WatchesCarefully`):
  ```c
  if (gBattleStruct->safariRockThrowCounter != 0)
  {
      --gBattleStruct->safariRockThrowCounter;
      if (gBattleStruct->safariRockThrowCounter == 0)
      {
          *(&gBattleStruct->safariCatchFactor) =
              gSpeciesInfo[GetMonData(gEnemyParty, MON_DATA_SPECIES)]
                  .catchRate * 100 / 1275;                // RESET (E1)
          gBattleCommunication[MULTISTRING_CHOOSER] = B_MSG_MON_WATCHING;
      }
      else
          gBattleCommunication[MULTISTRING_CHOOSER] = B_MSG_MON_ANGRY;
  }
  else if (gBattleStruct->safariBaitThrowCounter != 0)
  {
      --gBattleStruct->safariBaitThrowCounter;
      ... B_MSG_MON_WATCHING or B_MSG_MON_EATING ...
  }
  else
      ... B_MSG_MON_WATCHING ...
  ```
  Line 4344 is the catch-factor reset on anger expiry, which contradicts
  the "never reset" claim in the Kanto Safari Zone Research PDF (error E1
  in the paper). The species is read from `gEnemyParty`, i.e. the wild Pokémon,
  so the reset always restores the wild Pokémon's own base factor.
- Every rock doubles the factor again (cap 20) and every bait halves it
  again (floor 3): the factor is a single mutable byte, not a pair of
  flags as in Professor Rex's V6 calculator (errors E3 and E4 in the
  paper).

## Ball throw

- `src/battle_script_commands.c:9463` (`Cmd_handleballthrow`; the
  ordinary/Safari branch excerpted below spans lines 9491-9614):
  ```c
  if (gLastUsedItem == ITEM_SAFARI_BALL)
      catchRate = gBattleStruct->safariCatchFactor * 1275 / 100;
  ...
  ballMultiplier = sBallCatchBonuses[gLastUsedItem - ITEM_ULTRA_BALL];
  // line 813: [ITEM_SAFARI_BALL - ITEM_ULTRA_BALL] = 15  (1.5x)
  odds = (catchRate * ballMultiplier / 10)
       * (gBattleMons[...].maxHP * 3 - gBattleMons[...].hp * 2)
       / (3 * gBattleMons[...].maxHP);
  ...
  if (odds > 254)  -> caught outright
  else {
      odds = Sqrt(Sqrt(16711680 / odds));   // GBA BIOS Sqrt = floor sqrt
      odds = 1048560 / odds;
      for (shakes = 0; shakes < 4 && Random() < odds; shakes++);
      // 4 successful shakes = caught
  }
  ```
  At full HP the HP term reduces exactly to `floor(x/3)` independent of
  the HP stat. Safari Zone Pokémon are always at full HP with no status.

## Battle end on last ball

- `data/battle_scripts_2.s:105-114` (`BattleScript_ShakeBallThrow`): after a
  failed throw with `gNumSafariBalls == 0`, `gBattleOutcome` is set to
  `B_OUTCOME_NO_SAFARI_BALLS` — the encounter ends before the pending flee
  roll could matter.
