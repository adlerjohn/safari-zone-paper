#!/usr/bin/env python3
"""Run jsmolka's Thumb CPU test ROM (gba-tests, thumb/thumb.gba) on the Lean model.

The ROM's ARM start-up code runs in unicorn until it enters Thumb state at
`tmain`; from there the Lean model (hardware mode) runs every Thumb test. The
ROM leaves the number of the first failing test in r7 (0 = all passed) and
exits with a `bx` to ARM code. Test 167 deliberately makes one 3-instruction
detour through ARM state; that detour is run in unicorn and the model resumes
when the code is back in Thumb state.

The test ROM checks the ARM7TDMI behaviour that unicorn does not model
(misaligned loads, misaligned and empty ldm/stm/push/pop, base in list), so it
validates the parts of the model that `tools/diff_thumb.py` excludes.

    python3 tools/run_gba_tests.py             # run the tests
    python3 tools/run_gba_tests.py --exe PATH  # with another build of thumbtest
"""
import argparse
import hashlib
import os
import subprocess
import sys
import urllib.request

from unicorn import Uc, UcError, UC_ARCH_ARM, UC_MODE_ARM, UC_PROT_ALL
from unicorn.arm_const import UC_CPU_ARM_TI925T, UC_ARM_REG_CPSR

from thumb_oracle import ROOT, EXE, REGS, parse_result

COMMIT = "a7113b67e63f83a9b321696ddd7042ccfad6c881"
URL = f"https://raw.githubusercontent.com/jsmolka/gba-tests/{COMMIT}/thumb/thumb.gba"
SHA256 = "b5cb2291df4ab314b31c598acd9bff2ccfa0b38efff29daadfe97422ce369b67"
ROM_BASE = 0x08000000
# RAM the tests use: the test area at 0x02000000 and the stack
WINDOWS = [(0x02000000, 0x2000), (0x03007000, 0x1000)]

# Halfwords in the Thumb code that are not executed, besides the failure stubs
# (`mov r7, #n; bl tmain_end`), and why.
EXPECTED_UNEXECUTED = {
    0x080001c6: "alignment padding before a branch target",
    0x08000530: "landing pad that test 121's `add pc, r0` must skip",
    0x08000532: "landing pad that test 121's `add pc, r0` must skip",
    0x080005ca: "alignment padding before the ARM code",
    **{a: "ARM code of test 168 (run in unicorn)" for a in range(0x080005cc, 0x080005d8, 2)},
    0x080005f4: "literal word of test 200",
    0x080005f6: "literal word of test 200",
}

def fetch_rom(dest_dir):
    os.makedirs(dest_dir, exist_ok=True)
    path = os.path.join(dest_dir, "thumb.gba")
    if not os.path.exists(path):
        with urllib.request.urlopen(URL) as r, open(path, "wb") as fh:
            fh.write(r.read())
    with open(path, "rb") as fh:
        data = fh.read()
    if hashlib.sha256(data).hexdigest() != SHA256:
        sys.exit(f"{path}: unexpected SHA-256")
    return path, data


def new_uc(rom):
    uc = Uc(UC_ARCH_ARM, UC_MODE_ARM)
    uc.ctl_set_cpu_model(UC_CPU_ARM_TI925T)
    for base, size in [(0x02000000, 0x40000), (0x03000000, 0x8000), (0x04000000, 0x1000),
                       (0x05000000, 0x1000), (0x06000000, 0x18000), (ROM_BASE, 0x1000000)]:
        uc.mem_map(base, size, UC_PROT_ALL)
    uc.mem_write(ROM_BASE, rom)
    return uc


def uc_state(uc):
    regs = [uc.reg_read(r) for r in REGS]
    cpsr = uc.reg_read(UC_ARM_REG_CPSR)
    return regs, cpsr


def run_until_thumb(uc, start, limit):
    """Step unicorn from `start` until the CPU is in Thumb state (after at least
    one instruction); None if that takes more than `limit` instructions."""
    pc = start
    for _ in range(limit):
        uc.emu_start(pc, 0xffffffff, count=1)
        regs, cpsr = uc_state(uc)
        pc = regs[15] | (1 if cpsr & 0x20 else 0)
        if cpsr & 0x20:
            return regs, cpsr
    return None


def ram_overrides(uc):
    out = []
    for a, n in WINDOWS:
        bs = bytes(uc.mem_read(a, n))
        out.append((a, bs))
    return out


def run_model(exe, rom_path, regs, flags, ram):
    """Run the model (hardware mode, with a trace) from the given state; the
    code comes from the ROM image."""
    parts = ["CASE 0 h", f"{200000:x}", "-", f"{regs[15]:x}"]
    parts += [f"{r:x}" for r in regs[:15]] + [f"{flags:x}", "1", "0", f"{len(ram):x}"]
    for a, bs in ram:
        parts += [f"{a:x}", bs.hex()]
    parts.append(f"{len(WINDOWS):x}")
    for a, n in WINDOWS:
        parts += [f"{a:x}", f"{n:x}"]
    text = f"ROMFILE {rom_path} {ROM_BASE:x}\n" + " ".join(parts) + "\n"
    out = subprocess.run([exe], input=text, capture_output=True, text=True, check=True).stdout
    res, trace = None, []
    for ln in out.splitlines():
        t = ln.split()
        if t[0] == "TRACE":
            trace = [int(x, 16) for x in t[2:]]
        else:
            res = parse_result(t[1:])
    return res, trace


def run_tests(exe, rom_path, rom, verbose=True):
    uc = new_uc(rom)
    uc.reg_write(UC_ARM_REG_CPSR, 0xdf)            # system mode, ARM, IRQ/FIQ off
    uc.reg_write(REGS[13], 0x03007f00)             # the BIOS's user stack pointer
    st = run_until_thumb(uc, ROM_BASE, 10000)
    if st is None:
        return "start-up code did not reach Thumb state", None
    regs, cpsr = st
    trace_all, detours = [], 0
    while True:
        res, trace = run_model(exe, rom_path, regs, cpsr >> 28, ram_overrides(uc))
        trace_all += trace
        out = res.outcome
        if not out.startswith("fault:arm:"):
            return f"model stopped with {out} at pc {res.regs[15]:08x}", trace_all
        target = int(out.split(":")[2], 16)
        # hand the state before the bx to unicorn and let it run the ARM code
        for (a, _), bs in zip(WINDOWS, res.windows):
            uc.mem_write(a, bs)
        for i in range(15):
            uc.reg_write(REGS[i], res.regs[i])
        uc.reg_write(UC_ARM_REG_CPSR, (res.flags << 28) | 0xff)
        bx_pc = res.regs[15]
        uc.emu_start(bx_pc | 1, 0xffffffff, count=1)
        r2, c2 = uc_state(uc)
        if c2 & 0x20 or r2[15] != target:
            return f"bx at {bx_pc:08x}: model target {target:08x}, unicorn {r2[15]:08x}", trace_all
        st = run_until_thumb(uc, target, 64)
        if st is None:                              # the final exit to `eval`
            r7 = res.regs[7]
            if verbose:
                print(f"exit to ARM code at {target:08x} after {len(trace_all)} Thumb "
                      f"instructions and {detours} ARM detour(s); r7 = {r7}")
            return ("passed" if r7 == 0 else f"failed test {r7}"), trace_all
        detours += 1
        regs, cpsr = st


def coverage(rom, trace):
    """Unexecuted halfwords of the Thumb code, other than failure stubs
    (`mov r7, #n` followed by `bl`)."""
    seen = set(trace)
    lo, hi = min(seen), max(seen)
    hw = lambda a: int.from_bytes(rom[a - ROM_BASE: a - ROM_BASE + 2], "little")
    stubs, other = 0, []
    a = lo
    while a <= hi:
        if a in seen:
            a += 2
            continue
        if hw(a) >> 8 == 0x27 and hw(a + 2) >> 11 == 0x1e and hw(a + 4) >> 11 == 0x1f:
            stubs += 1
            a += 6
            continue
        other.append(a)
        a += 2
    return len(seen), stubs, other, hw


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--exe", default=EXE)
    args = ap.parse_args()
    rom_path, rom = fetch_rom(os.path.join(ROOT, "rom-build", "gba-tests"))
    verdict, trace = run_tests(args.exe, rom_path, rom)
    print(f"thumb.gba: {verdict}")
    ok = verdict == "passed"
    if trace:
        n, stubs, other, hw = coverage(rom, trace)
        print(f"coverage: {n} distinct Thumb instructions executed; not executed: "
              f"{stubs} failure stubs and {len(other)} other halfwords")
        for a in other:
            why = EXPECTED_UNEXECUTED.get(a, "UNEXPECTED")
            print(f"  not executed: {a:08x}  {hw(a):04x}  {why}")
        if set(other) != set(EXPECTED_UNEXECUTED):
            print("coverage: unexpected set of unexecuted halfwords")
            ok = False
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
