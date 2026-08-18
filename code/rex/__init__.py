"""Vendored copy of Professor Rex's FRLG Safari Zone calculator (V6).

Source: https://github.com/ProfessorRex/Safari-Zone-Research
  - frlg_safari_zone_calculator_v6.py is byte-identical to
    "FRLG OPTIMIZER/FRLG_SAFARI_ZONE_CALCULATOR - V6.py" (renamed so it can
    be imported as a Python module).
  - patterns/ contains his lookup tables:
        Chansey_Early.txt         (unbaited Chansey, 1-6 balls)
        0.4503021240234375.txt    (flee rate 125: Chansey after bait, etc.)
        0.350341796875.txt        (flee rate 100: Dratini)
        0.250244140625.txt        (flee rate 75: Parasect/Venomoth/Seaking)
"""
import ast
import os

PATTERN_DIR = os.path.join(os.path.dirname(__file__), "patterns")


def load_table(name: str) -> list[tuple]:
    """Load one of Rex's lookup tables; row i (0-based) is for i+1 balls.

    Rows are `(p_success, p_failure, pattern)` in Chansey_Early.txt and
    `(pattern, p_success, p_failure)` in the flee-rate files; both are
    normalized here to (pattern, p_success, p_failure).
    """
    rows = []
    with open(os.path.join(PATTERN_DIR, name)) as fh:
        for line in fh:
            line = line.strip()
            if not line:
                continue
            tup = ast.literal_eval(line)
            if isinstance(tup[0], str):
                rows.append((tup[0], float(tup[1]), float(tup[2])))
            else:
                rows.append((tup[2], float(tup[0]), float(tup[1])))
    return rows
