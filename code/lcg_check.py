"""Quantify the i.i.d. idealization of the game's RNG (paper, Remark 1).

The four shake checks of a ball throw are four *consecutive* Random() calls
of the LCG  x -> 1103515245 x + 24691 (mod 2^32),  output x >> 16.  Assuming
only that the generator state is uniform when the throw starts, the exact
capture probability is the fraction of all 2^32 states whose next four
outputs are each below the shake threshold b.  This script counts them
exactly and compares with the i.i.d. value (b/65536)^4 used by the analysis,
for every catch factor a Safari encounter can hold (2 <= F <= 20: Safari
catch rates are at least 30, and the factor is capped at 20).

Optional (needs numpy; ~8 min).  Writes results/lcg_check.json.
Run from code/:  python3 lcg_check.py
"""
import json
import os
import time

import numpy as np

from exact_model import ball_odds, catch_prob, shake_threshold

OUT = os.path.join(os.path.dirname(__file__), "..", "results")
A, C = np.uint32(1103515245), np.uint32(24691)
FACTORS = range(2, 21)


def count_states(b: int) -> int:
    """#states s0 such that the next four outputs are all < b.  Enumerates
    s1 = A*s0 + C (a bijection) restricted to the first check passing."""
    lim = np.uint32(b << 16)
    total, chunk = 0, 1 << 26
    for lo in range(0, b << 16, chunk):
        s = np.arange(lo, min(lo + chunk, b << 16), dtype=np.uint32)
        for _ in range(3):
            s = s * A + C            # uint32 arithmetic wraps mod 2^32
            s = s[s < lim]
        total += int(s.size)
    return total


def main() -> None:
    res, counted = {}, {}
    for F in FACTORS:
        t = time.time()
        b = shake_threshold(ball_odds(F))
        if b not in counted:            # neighbouring factors can share b
            counted[b] = count_states(b)
        n = counted[b]
        iid = float(catch_prob(F))
        lcg = n / 2**32
        res[str(F)] = {"b": b, "states_passing": n, "iid": iid, "lcg": lcg,
                       "rel_diff": (lcg - iid) / iid,
                       "abs_diff": lcg - iid}
        print(f"F={F}: iid={iid:.10f} lcg={lcg:.10f} "
              f"rel.diff={(lcg - iid) / iid:+.2e} ({time.time() - t:.0f}s)")
    with open(os.path.join(OUT, "lcg_check.json"), "w") as fh:
        json.dump(res, fh, indent=1)


if __name__ == "__main__":
    main()
