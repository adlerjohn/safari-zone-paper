"""Decomp-faithful Monte Carlo simulator of a Safari Zone encounter.

This module replays the encounter turn loop with the *exact integer
arithmetic* of the retail game (pret/pokefirered), for confirmation of the
exact analytical values only -- the paper's results never depend on it.

Randomness: the game draws 16-bit values from the top bits of a full-period
LCG; here we draw uniform 16-bit integers from Python's Mersenne Twister,
which realizes the same marginal distribution assumed by the analysis
(including the mod-100 and mod-5 biases, which arise from the arithmetic
below, not from the RNG stream itself).

Policies are lookup tables {(balls, factor): action string} with
restart-on-watching semantics -- exactly the executable form proved
sufficient in the paper (and the form of Professor Rex's guide).

Independence: this module deliberately imports nothing from the exact
analysis (exact_model / belief_solver / pattern_eval).  Every formula is
re-transcribed below from the decompiled C, so a transcription error in the
exact primitives would show up as a Monte Carlo disagreement.
"""
from __future__ import annotations

import random
from math import isqrt

WATCHING, EATING, ANGRY = 0, 1, 2


def _catch_factor_init(catch_rate: int) -> int:
    # battle_main.c:2284 (and the reset at :4344)
    return catch_rate * 100 // 1275


def _escape_factor_init(flee_rate: int) -> int:
    # battle_main.c:2285-2287
    e = flee_rate * 100 // 1275
    if e <= 1:
        e = 2
    return e


class Encounter:
    """One wild encounter, mirroring the decompiled turn loop."""

    def __init__(self, catch_rate: int, flee_rate: int, balls: int,
                 rng: random.Random):
        self.rng = rng
        self.catch_rate = catch_rate
        self.balls = balls
        # battle_main.c:2282-2287
        self.catch_factor = _catch_factor_init(catch_rate)
        self.escape_factor = _escape_factor_init(flee_rate)
        self.bait_counter = 0
        self.rock_counter = 0
        # message shown by HandleAction_WatchesCarefully at the end of the
        # previous turn (what the player knows entering this turn)
        self.message = WATCHING

    def _rand16(self) -> int:
        return self.rng.getrandbits(16)

    def _flee_check(self) -> bool:
        """battle_ai_script_commands.c: Cmd_if_random_safari_flee."""
        if self.rock_counter:
            rate = self.escape_factor * 2
            if rate > 20:
                rate = 20
        elif self.bait_counter:
            rate = self.escape_factor // 4
            if rate == 0:
                rate = 1
        else:
            rate = self.escape_factor
        rate *= 5
        return self._rand16() % 100 < rate

    def _ball(self) -> bool:
        """battle_script_commands.c: Cmd_handleballthrow (safari branch)."""
        self.balls -= 1
        catch_rate = self.catch_factor * 1275 // 100          # line 9497
        max_hp = hp = 100   # full HP; the HP stat cancels exactly
        odds = (catch_rate * 15 // 10) * (max_hp * 3 - hp * 2) // (3 * max_hp)
        if odds > 254:
            return True
        b = 1048560 // isqrt(isqrt(16711680 // odds))          # lines 9587-9588
        for _ in range(4):
            if not self._rand16() < b:
                return False
        return True

    def _bait(self) -> None:
        """battle_main.c: HandleAction_ThrowBait."""
        self.bait_counter += self._rand16() % 5 + 2
        if self.bait_counter > 6:
            self.bait_counter = 6
        self.rock_counter = 0
        self.catch_factor >>= 1
        if self.catch_factor <= 2:
            self.catch_factor = 3

    def _rock(self) -> None:
        """battle_main.c: HandleAction_ThrowRock."""
        self.rock_counter += self._rand16() % 5 + 2
        if self.rock_counter > 6:
            self.rock_counter = 6
        self.bait_counter = 0
        self.catch_factor <<= 1
        if self.catch_factor > 20:
            self.catch_factor = 20

    def _mon_action(self) -> None:
        """battle_main.c: HandleAction_WatchesCarefully (counter decrement +
        message; a rock counter hitting zero resets the catch factor)."""
        if self.rock_counter:
            self.rock_counter -= 1
            if self.rock_counter == 0:
                self.catch_factor = _catch_factor_init(self.catch_rate)
                self.message = WATCHING
            else:
                self.message = ANGRY
        elif self.bait_counter:
            self.bait_counter -= 1
            self.message = WATCHING if self.bait_counter == 0 else EATING
        else:
            self.message = WATCHING

    def play_turn(self, action: str) -> str | None:
        """Run one full turn.  Returns 'caught', 'fled', 'out_of_balls', or
        None if the encounter continues."""
        flees = self._flee_check()          # rolled during action selection
        if action == "L":
            if self._ball():
                return "caught"
            if self.balls == 0:
                return "out_of_balls"       # battle_scripts_2.s:105-114
        elif action == "T":
            self._bait()
        elif action == "R":
            self._rock()
        else:
            raise ValueError(action)
        if flees:
            return "fled"                   # HandleAction_Run, opponent side
        self._mon_action()
        return None


def run_policy(table: dict[tuple[int, int], str], catch_rate: int,
               flee_rate: int, balls: int, rng: random.Random) -> bool:
    """Play one encounter with a lookup-table policy; True iff caught."""
    enc = Encounter(catch_rate, flee_rate, balls, rng)
    pattern = list(table[(enc.balls, enc.catch_factor)])
    fresh = True
    while True:
        if enc.message == WATCHING and not fresh:
            pattern = list(table[(enc.balls, enc.catch_factor)])
        if not pattern:
            return False  # policy exhausted (should not happen for full tables)
        action = pattern.pop(0)
        fresh = False
        outcome = enc.play_turn(action)
        if outcome == "caught":
            return True
        if outcome is not None:
            return False


def estimate(table, catch_rate: int, flee_rate: int, balls: int,
             n: int, seed: int = 0xC4A75E) -> tuple[float, float]:
    """Monte Carlo estimate with standard error."""
    rng = random.Random(seed)
    wins = sum(run_policy(table, catch_rate, flee_rate, balls, rng)
               for _ in range(n))
    p = wins / n
    se = (p * (1 - p) / n) ** 0.5
    return p, se
