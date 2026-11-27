#!/usr/bin/env python3
"""Check the Lean Thumb decoder against GNU objdump on every 16-bit encoding.

Disassembles all halfwords 0x0000-0xE7FF with
`arm-none-eabi-objdump -m armv4t -M force-thumb` (0xE800-0xFFFF are the `bl`
halves, which objdump only prints as 32-bit pairs; they are covered by
`tools/diff_thumb.py`) and compares each line with the model's decoding as
printed by `thumbtest` (`DECODE`). objdump decodes later-architecture
encodings too; those must be undefined in the model (ARMv4T).

    python3 tools/check_decoder.py
"""
import collections
import os
import re
import subprocess
import sys
import tempfile

from thumb_oracle import EXE

# Mnemonics objdump prints for encodings that are not ARMv4T Thumb
# (matched as prefixes, so that conditional forms such as "yieldeq" count too)
LATER = ("blx", "bxns", "bkpt", "cbz", "cbnz", "sxth", "sxtb", "uxth", "uxtb", "rev",
         "hlt", "cps", "setend", "setpan", "nop", "yield", "wfe", "wfi", "sev", "udf", "it")


def norm(text: str) -> str:
    if "<UNDEFINED>" in text:
        return ""
    text = text.split("@")[0].strip()
    text = re.sub(r"\s+", " ", text)
    text = text.replace(".n ", " ")
    return text


def main():
    with tempfile.TemporaryDirectory() as d:
        binf = os.path.join(d, "all.bin")
        with open(binf, "wb") as fh:
            fh.write(b"".join(h.to_bytes(2, "little") for h in range(0xe800)))
        dis = subprocess.run(["arm-none-eabi-objdump", "-b", "binary", "-m", "armv4t",
                              "-M", "force-thumb", "-D", binf],
                             capture_output=True, text=True, check=True).stdout
    od = {}
    for line in dis.splitlines():
        parts = line.split("\t")
        if len(parts) >= 3 and parts[0].strip().endswith(":"):
            h = int(parts[1].strip(), 16)
            od[h] = norm(" ".join(parts[2:]))
    model = {}
    out = subprocess.run([EXE], input="DECODE 0 e800\n", capture_output=True, text=True,
                         check=True).stdout
    for line in out.splitlines():
        h, txt = line.split(" ", 1)
        model[int(h, 16)] = txt
    stats = collections.Counter()
    bad = []
    for h in range(0xe800):
        o, m = od[h], model[h]
        if h == 0x46c0:          # objdump's alias for mov r8, r8
            o = "mov r8, r8"
        mn = o.split(" ")[0]
        if "<UNDEFINED>" in o or o == "":
            ok = m == "undefined"
            stats["undefined in both"] += ok
        elif mn.startswith(LATER):
            ok = m == "undefined"
            stats["ARMv5+/Thumb-2 encoding, undefined in the model"] += ok
        elif "<und>" in o:
            # objdump flags stmia with the base in the list as UNPREDICTABLE
            ok = m == o.replace("<und>", "")
            stats["stmia with base in list (objdump: unpredictable)"] += ok
        elif h & 0xff80 == 0x4700 and h & 7:
            # objdump ignores the should-be-zero bits; unicorn faults like the model
            ok = m == "undefined"
            stats["bx with nonzero should-be-zero bits (undefined in the model)"] += ok
        elif h & 0xfc00 == 0x4400 and (h >> 8) & 3 != 3 and not h & 0xc0:
            ok = m == "undefined"
            stats["format 5 with two low registers (undefined on ARMv4T)"] += ok
        else:
            ok = m == o
            stats["identical"] += ok
        if not ok:
            bad.append((h, o, m))
    for k, v in stats.most_common():
        print(f"{v:6d}  {k}")
    for h, o, m in bad[:40]:
        print(f"MISMATCH {h:04x}: objdump '{o}'  model '{m}'")
    print(f"{0xe800 - len(bad)} of {0xe800} encodings agree, {len(bad)} mismatches")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
