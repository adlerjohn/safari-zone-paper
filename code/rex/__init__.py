"""Access to Professor Rex's FRLG Safari Zone calculator (V6) and tables.

Rex's repository is not copied here: it is the git submodule `upstream/`,
pinned to commit 97db3d162b7e9992bb9c4f551c417cf57bd28219 of
https://github.com/ProfessorRex/Safari-Zone-Research (that repository
carries no license file, so its files are referenced, not redistributed).
Fetch it with

    git submodule update --init

This module only locates and loads his files, which are used unmodified:
  - "FRLG OPTIMIZER/FRLG_SAFARI_ZONE_CALCULATOR - V6.py", the V6 calculator
    (loaded by path, since its file name is not a module name);
  - two of his Chansey lookup tables in "FRLG OPTIMIZER/":
        Chansey_Early.txt         (unbaited Chansey, 1-6 balls)
        0.4503021240234375.txt    (Chansey after bait; the calculator names
                                   each table by the watching flee rate)
"""
import ast
import importlib.util
import os
import sys

UPSTREAM_DIR = os.path.join(os.path.dirname(__file__), "upstream")
PATTERN_DIR = os.path.join(UPSTREAM_DIR, "FRLG OPTIMIZER")
V6_PATH = os.path.join(PATTERN_DIR, "FRLG_SAFARI_ZONE_CALCULATOR - V6.py")

_v6 = None


def _require(path: str) -> str:
    if not os.path.exists(path):
        raise FileNotFoundError(
            f"{path} is missing: Professor Rex's repository is a git "
            "submodule; fetch it with `git submodule update --init`.")
    return path


def load_v6():
    """Import Rex's V6 calculator from the submodule (once)."""
    global _v6
    if _v6 is None:
        spec = importlib.util.spec_from_file_location("rex_v6",
                                                      _require(V6_PATH))
        mod = importlib.util.module_from_spec(spec)
        # No __pycache__ inside the submodule: keep its checkout pristine.
        saved, sys.dont_write_bytecode = sys.dont_write_bytecode, True
        try:
            spec.loader.exec_module(mod)
        finally:
            sys.dont_write_bytecode = saved
        _v6 = mod
    return _v6


def load_table(name: str) -> list[tuple]:
    """Load one of Rex's lookup tables; row i (0-based) is for i+1 balls.

    Rows are `(p_success, p_failure, pattern)` in Chansey_Early.txt and
    `(pattern, p_success, p_failure)` in 0.4503021240234375.txt; both are
    normalized here to (pattern, p_success, p_failure).
    """
    rows = []
    with open(_require(os.path.join(PATTERN_DIR, name))) as fh:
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
