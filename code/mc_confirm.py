"""Monte Carlo confirmation of the exact optimal value.

Replays the certified optimal lookup-table policy through the
decomp-faithful simulator and compares the sample frequency with the exact
value.  Confirmation only -- no result in the paper depends on this run.

Usage: python3 mc_confirm.py [n_encounters]   (default 10^8, as in the paper;
       about 7 minutes)
"""
import json
import os
import sys
import time

from exact_model import CHANSEY_CATCH_RATE, CHANSEY_FLEE_RATE
from faithful_sim import estimate

OUT = os.path.join(os.path.dirname(__file__), "..", "results")


def main(n: int = 100_000_000) -> None:
    with open(os.path.join(OUT, "optimal_policy.json")) as fh:
        raw = json.load(fh)
    table = {}
    for key, pattern in raw.items():
        b, F = key.split(",")
        table[(int(b), int(F))] = pattern
    with open(os.path.join(OUT, "results.json")) as fh:
        exact = json.load(fh)["pomdp"]["optimum_30_float"]

    t0 = time.time()
    p, se = estimate(table, CHANSEY_CATCH_RATE, CHANSEY_FLEE_RATE, 30, n)
    dt = time.time() - t0
    z = (p - exact) / se
    print(f"n = {n:,} encounters in {dt:.0f}s")
    print(f"  exact optimum : {exact:.9f}")
    print(f"  MC estimate   : {p:.9f}  (SE {se:.2e})")
    print(f"  z-score       : {z:+.2f}")
    with open(os.path.join(OUT, "mc_confirmation.json"), "w") as fh:
        json.dump({"n": n, "estimate": p, "stderr": se, "exact": exact,
                   "z": z, "seconds": round(dt, 1)}, fh, indent=1)


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 100_000_000)
