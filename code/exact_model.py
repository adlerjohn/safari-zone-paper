"""Exact-rational primitives for the FR/LG Safari Zone capture mechanics.

Every formula in this module is a direct transcription of the pret/pokefirered
decompilation (which builds a byte-identical retail ROM).  All probabilities
are returned as `fractions.Fraction` and are *exact* under the standard
assumption that successive calls to the game's 16-bit `Random()` are
independent and uniform on {0, ..., 65535}.  (`Random()` returns the top 16
bits of the full-period LCG x -> 1103515245*x + 24691 mod 2^32, so each output
value occurs exactly 2^16 times per period; see src/random.c.)

Decomp citations
----------------
- Encounter initialisation      : battle_main.c, BattleStartClearSetData
      safariCatchFactor  = catchRate * 100 / 1275
      safariEscapeFactor = safariZoneFleeRate * 100 / 1275   (min 2)
- Bait throw                    : battle_main.c, HandleAction_ThrowBait
      baitCounter += Random() % 5 + 2   (cap 6); rockCounter = 0
      catchFactor >>= 1; if (catchFactor <= 2) catchFactor = 3
- Rock throw                    : battle_main.c, HandleAction_ThrowRock
      rockCounter += Random() % 5 + 2   (cap 6); baitCounter = 0
      catchFactor <<= 1; if (catchFactor > 20) catchFactor = 20
- Wild Pokémon action           : battle_main.c, HandleAction_WatchesCarefully
      if rockCounter: --rockCounter; if it hits 0 the catch factor is RESET
      to the species' base value.  Otherwise, if baitCounter: --baitCounter.
- Flee check (start of turn)    : battle_ai_script_commands.c,
                                  Cmd_if_random_safari_flee
      angry : rate = min(2*escapeFactor, 20)
      eating: rate = max(escapeFactor/4, 1)
      else  : rate = escapeFactor
      flee iff (Random() % 100) < rate*5
- Ball throw                    : battle_script_commands.c, Cmd_handleballthrow
      catchRate = catchFactor * 1275 / 100 (safari ball only)
      odds = (catchRate * 15 / 10) * (3*maxHP - 2*hp) / (3*maxHP)
      caught outright iff odds > 254; otherwise 4 shake checks
      b = 1048560 / Sqrt(Sqrt(16711680 / odds));  shake passes iff Random() < b
"""
from __future__ import annotations

from fractions import Fraction
from math import isqrt

R16 = 65536  # size of the 16-bit RNG output space

# ---------------------------------------------------------------------------
# Species constants (src/data/pokemon/species_info.h)
# ---------------------------------------------------------------------------
CHANSEY_CATCH_RATE = 30
CHANSEY_FLEE_RATE = 125

# Player-visible status of the wild Pokémon at the start of a turn.
WATCHING = "watching"
EATING = "eating"
ANGRY = "angry"

# ---------------------------------------------------------------------------
# Integer game formulas (exact transcriptions)
# ---------------------------------------------------------------------------

def catch_factor_init(catch_rate: int) -> int:
    """battle_main.c:2284 - initial safari catch factor (no minimum)."""
    return catch_rate * 100 // 1275


def escape_factor_init(flee_rate: int) -> int:
    """battle_main.c:2285-2287 - initial escape factor, floored to 2."""
    e = flee_rate * 100 // 1275
    return 2 if e <= 1 else e


def catch_factor_after_bait(factor: int) -> int:
    """battle_main.c:4391-4393 - halve, then floor at 3 (this raises 2 -> 3)."""
    factor >>= 1
    return 3 if factor <= 2 else factor


def catch_factor_after_rock(factor: int) -> int:
    """battle_main.c:4407-4409 - double, capped at 20."""
    factor <<= 1
    return 20 if factor > 20 else factor


def safari_catch_rate(factor: int) -> int:
    """battle_script_commands.c:9497 - convert factor back to a catch rate."""
    return factor * 1275 // 100


def ball_odds(factor: int) -> int:
    """`odds` in Cmd_handleballthrow for a safari ball at full HP, no status.

    odds = (catchRate * 15 / 10) * (3*maxHP - 2*hp) / (3*maxHP)
    At full HP the second term is maxHP/(3*maxHP); for any positive integer
    maxHP,  floor(X*maxHP / (3*maxHP)) == floor(X/3),  so `odds` does not
    depend on the target's HP stat.
    """
    return (safari_catch_rate(factor) * 15 // 10) // 3


def shake_threshold(odds: int) -> int:
    """battle_script_commands.c:9587-9588 (GBA BIOS Sqrt = integer isqrt)."""
    return 1048560 // isqrt(isqrt(16711680 // odds))


def catch_prob(factor: int) -> Fraction:
    """Exact per-ball capture probability at a given catch factor.

    Four independent shake checks, each passing iff Random() < b with
    Random() uniform on {0..65535}.
    """
    odds = ball_odds(factor)
    if odds > 254:
        return Fraction(1)
    b = shake_threshold(odds)
    return Fraction(b, R16) ** 4


def mod100_lt_prob(k: int) -> Fraction:
    """Exact P(Random() % 100 < k) for uniform 16-bit Random().

    65536 = 655*100 + 36, so residues 0..35 have 656 preimages and residues
    36..99 have 655.
    """
    if k <= 0:
        return Fraction(0)
    k = min(k, 100)
    lo = min(k, 36)
    hi = k - lo
    return Fraction(656 * lo + 655 * hi, R16)


def flee_rate_used(escape_factor: int, mode: str) -> int:
    """The (pre-*5) rate chosen by Cmd_if_random_safari_flee."""
    if mode == ANGRY:
        r = escape_factor * 2
        return 20 if r > 20 else r
    if mode == EATING:
        r = escape_factor // 4
        return 1 if r == 0 else r
    return escape_factor


def flee_prob(escape_factor: int, mode: str) -> Fraction:
    """Exact per-turn flee probability for the given status."""
    return mod100_lt_prob(flee_rate_used(escape_factor, mode) * 5)


# Distribution of `Random() % 5 + 2` (bait/rock throw amount).
# 65536 = 13107*5 + 1, so residue 0 (roll of 2) has one extra preimage.
ROLL_DIST: dict[int, Fraction] = {
    2: Fraction(13108, R16),
    3: Fraction(13107, R16),
    4: Fraction(13107, R16),
    5: Fraction(13107, R16),
    6: Fraction(13107, R16),
}


def counter_after_throw(current: int, roll: int) -> int:
    """New bait/rock counter after a throw of `roll`, before the end-of-turn
    decrement performed in HandleAction_WatchesCarefully (cap at 6)."""
    c = current + roll
    return 6 if c > 6 else c


# ---------------------------------------------------------------------------
# Closed-form policy values (benchmark sub-policies)
# ---------------------------------------------------------------------------

def balls_only_value(n_balls: int, factor: int, escape_factor: int) -> Fraction:
    """Exact value of the balls-only policy with n balls.

    Each turn: catch with prob c; otherwise survive the (pre-rolled) flee
    check with prob 1-f to reach the next turn.  The flee check after the
    final ball is irrelevant (running out of balls ends the game either way).

        P = c * sum_{k=0}^{n-1} q^k = c*(1-q^n)/(1-q),   q = (1-c)(1-f).
    """
    c = catch_prob(factor)
    f = flee_prob(escape_factor, WATCHING)
    q = (1 - c) * (1 - f)
    return c * (1 - q**n_balls) / (1 - q)


def eating_balls_value(n_balls: int, eat_turns: int, factor: int,
                       escape_factor: int) -> Fraction:
    """Exact value of throwing n balls when the Pokémon will be eating for the
    next `eat_turns` turns (known counter) and watching afterwards.

    Used as a building block of the single-bait closed form.
    """
    c = catch_prob(factor)
    f_eat = flee_prob(escape_factor, EATING)
    f_wat = flee_prob(escape_factor, WATCHING)
    value = Fraction(0)
    reach = Fraction(1)
    for k in range(n_balls):
        value += reach * c
        f = f_eat if k < eat_turns else f_wat
        reach *= (1 - c) * (1 - f)
    return value


def one_bait_then_balls_value(n_balls: int, catch_rate: int,
                              flee_rate: int) -> Fraction:
    """Exact value of: bait once on turn 1, then only balls.

    Turn 1 (bait): flee check at the watching rate; the roll r in {2..6}
    leaves r-1 eating turns after the end-of-turn decrement.
    """
    f0 = catch_factor_init(catch_rate)
    esc = escape_factor_init(flee_rate)
    f_baited = catch_factor_after_bait(f0)
    f_wat = flee_prob(esc, WATCHING)
    value = Fraction(0)
    for roll, p in ROLL_DIST.items():
        eat = counter_after_throw(0, roll) - 1
        value += p * (1 - f_wat) * eating_balls_value(n_balls, eat, f_baited, esc)
    return value


# ---------------------------------------------------------------------------
# Convenience: reachable catch factors for a species
# ---------------------------------------------------------------------------

def reachable_factors(catch_rate: int) -> list[int]:
    base = catch_factor_init(catch_rate)
    seen = {base}
    frontier = [base]
    while frontier:
        f = frontier.pop()
        for g in (catch_factor_after_bait(f), catch_factor_after_rock(f)):
            if g not in seen:
                seen.add(g)
                frontier.append(g)
    return sorted(seen)


if __name__ == "__main__":
    esc = escape_factor_init(CHANSEY_FLEE_RATE)
    base = catch_factor_init(CHANSEY_CATCH_RATE)
    print(f"Chansey: base catch factor {base}, escape factor {esc}")
    for F in reachable_factors(CHANSEY_CATCH_RATE):
        c = catch_prob(F)
        print(f"  factor {F:2d}: rate {safari_catch_rate(F):3d}  odds "
              f"{ball_odds(F):3d}  b {shake_threshold(ball_odds(F)):5d}  "
              f"P(catch) = {float(c):.10f}")
    for mode in (WATCHING, EATING, ANGRY):
        print(f"  flee {mode:9s}: {flee_rate_used(esc, mode)*5:3d}% nominal -> "
              f"exact {float(flee_prob(esc, mode)):.10f}")
    print(f"  balls-only (30): {float(balls_only_value(30, base, esc)):.10f}")
    print(f"  one bait + 30 balls: "
          f"{float(one_bait_then_balls_value(30, CHANSEY_CATCH_RATE, CHANSEY_FLEE_RATE)):.10f}")
