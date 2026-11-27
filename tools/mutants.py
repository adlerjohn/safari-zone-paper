#!/usr/bin/env python3
"""Mutation tests: are the validations of the Thumb model sensitive?

Each mutant is the model (lean/SafariRom/Thumb.lean) with one deliberate bug.
It is built into its own `thumbtest` and run through the jsmolka test ROM
(`tools/run_gba_tests.py`) and the quick differential test against unicorn
(`tools/diff_thumb.py --quick`). Every mutant must be caught by at least one.

    python3 tools/mutants.py
"""
import os
import shutil
import subprocess
import sys
import tempfile

ROOT = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
TOOLS = os.path.join(ROOT, "tools")

MUTANTS = [
    ("sub #imm8: carry inverted",
     "| _ => let (res, c, v) := awc x (~~~y) true; nx ((s.set rd res).setNZCV res c v)",
     "| _ => let (res, c, v) := awc x (~~~y) true; nx ((s.set rd res).setNZCV res (!c) v)"),
    ("lsr #0 as a shift by 0",
     "if imm5 = 0 ∧ op ≠ .lsl then 32 else imm5", "imm5"),
    ("misaligned ldr not rotated",
     "(rd32 m al).rotateRight (8 * (a.toNat % 4))", "rd32 m al"),
    ("bl offset not sign-extended",
     "nx (s.set 14 (a + 4 + (sext 11 off11 <<< 12)))",
     "nx (s.set 14 (a + 4 + (BitVec.ofNat 32 off11 <<< 12)))"),
    ("pc-relative base not word-aligned",
     "let ad := ((a + 4) &&& ~~~3) + BitVec.ofNat 32 off",
     "let ad := (a + 4) + BitVec.ofNat 32 off"),
    ("asr by register >= 32 gives 0",
     "else (x.sshiftRight 31, x.getLsbD 31)", "else (0, x.getLsbD 31)"),
    ("ror by a multiple of 32 keeps the carry",
     "if n % 32 = 0 then (x, x.getLsbD 31)", "if n % 32 = 0 then (x, c)"),
    ("stmia stores the old base when it is not lowest",
     "if r = rb ∧ regs.head? ≠ some rb then nb else s.rv r", "s.rv r"),
    ("adc ignores the carry in",
     "| .adc => arith (awc x y s.c)", "| .adc => arith (awc x y false)"),
    ("ldrsb zero-extends",
     "| .sb => (s.src rom a).map fun m => (m a).signExtend 32",
     "| .sb => (s.src rom a).map fun m => (m a).setWidth 32"),
    ("signed overflow from the unsigned sum",
     "decide (res.toInt ≠ x.toInt + y.toInt + (cin.toNat : Int))",
     "decide (res.toNat ≠ x.toNat + y.toNat + cin.toNat)"),
    ("condition hi tests only the carry",
     "| .hi => s.c && !s.z", "| .hi => s.c"),
    ("bl second half leaves lr's bit 0 clear",
     "else jump (s.set 14 ((a + 2) ||| 1)) t", "else jump (s.set 14 (a + 2)) t"),
    ("pop loads the registers in reverse order",
     "let t := (setRegs s regs vs).set 13 (sp + BitVec.ofNat 32 (4 * k))",
     "let t := (setRegs s regs.reverse vs).set 13 (sp + BitVec.ofNat 32 (4 * k))"),
    ("strh stores the wrong half",
     "def wr16 (m : Mem) (a : W) (v : W) : Mem :=\n  upd (upd m a (v.extractLsb' 0 8)) (a + 1) (v.extractLsb' 8 8)",
     "def wr16 (m : Mem) (a : W) (v : W) : Mem :=\n  upd (upd m a (v.extractLsb' 16 8)) (a + 1) (v.extractLsb' 24 8)"),
    ("hi-register reads of pc give pc + 2",
     "def State.rv (s : State) (i : Fin 16) : W := if i = 15 then s.r 15 + 4 else s.r i",
     "def State.rv (s : State) (i : Fin 16) : W := if i = 15 then s.r 15 + 2 else s.r i"),
]


def build(old, new, workdir):
    src = os.path.join(ROOT, "lean")
    os.makedirs(os.path.join(workdir, "SafariRom"))
    shutil.copy(os.path.join(src, "lean-toolchain"), workdir)
    shutil.copy(os.path.join(src, "ThumbTest.lean"), workdir)
    text = open(os.path.join(src, "SafariRom", "Thumb.lean")).read()
    if text.count(old) != 1:
        sys.exit(f"pattern not found exactly once: {old}")
    with open(os.path.join(workdir, "SafariRom", "Thumb.lean"), "w") as fh:
        fh.write(text.replace(old, new))
    with open(os.path.join(workdir, "lakefile.toml"), "w") as fh:
        fh.write('name = "mutant"\n[[lean_lib]]\nname = "SafariRom"\n'
                 '[[lean_exe]]\nname = "thumbtest"\nroot = "ThumbTest"\n')
    lake = shutil.which("lake") or os.path.expanduser("~/.elan/bin/lake")
    subprocess.run([lake, "build", "thumbtest"], cwd=workdir, check=True, capture_output=True)
    return os.path.join(workdir, ".lake", "build", "bin", "thumbtest")


def main():
    all_caught = True
    for name, old, new in MUTANTS:
        with tempfile.TemporaryDirectory() as d:
            exe = build(old, new, d)
            gba = subprocess.run([sys.executable, os.path.join(TOOLS, "run_gba_tests.py"),
                                  "--exe", exe], capture_output=True, text=True)
            verdict = next((ln.split(": ", 1)[1] for ln in gba.stdout.splitlines()
                            if ln.startswith("thumb.gba:")), "error")
            diff = subprocess.run([sys.executable, os.path.join(TOOLS, "diff_thumb.py"),
                                   "--quick", "--exe", exe], capture_output=True, text=True)
            total = next((ln for ln in diff.stdout.splitlines() if ln.startswith("TOTAL")),
                         "error")
            mism = total.split(", ")[-1] if total != "error" else "error"
        caught_gba = verdict != "passed"
        caught_diff = diff.returncode != 0
        caught = caught_gba or caught_diff
        all_caught &= caught
        print(f"{'caught    ' if caught else 'NOT CAUGHT'}  {name}: thumb.gba {verdict}; "
              f"unicorn {mism}")
    sys.exit(0 if all_caught else 1)


if __name__ == "__main__":
    main()
