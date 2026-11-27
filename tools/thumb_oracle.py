"""Shared helpers for testing the Lean Thumb model (lean/SafariRom/Thumb.lean).

* `Oracle`  : unicorn's ARMv4T core (TI925T) with the model's memory map.
* `run_model`: runs test cases through the compiled Lean model
               (`lean/.lake/build/bin/thumbtest`).
* `compare` : the comparison, including the documented exclusions.
"""
import os
import subprocess
from dataclasses import dataclass, field

from unicorn import (Uc, UcError, UC_ARCH_ARM, UC_MODE_THUMB, UC_PROT_READ,
                     UC_PROT_WRITE, UC_PROT_EXEC, UC_HOOK_MEM_WRITE, UC_HOOK_INTR)
from unicorn import unicorn_const as K
from unicorn.arm_const import (UC_CPU_ARM_TI925T, UC_ARM_REG_CPSR, UC_ARM_REG_R0,
                               UC_ARM_REG_R1, UC_ARM_REG_R2, UC_ARM_REG_R3,
                               UC_ARM_REG_R4, UC_ARM_REG_R5, UC_ARM_REG_R6,
                               UC_ARM_REG_R7, UC_ARM_REG_R8, UC_ARM_REG_R9,
                               UC_ARM_REG_R10, UC_ARM_REG_R11, UC_ARM_REG_R12,
                               UC_ARM_REG_SP, UC_ARM_REG_LR, UC_ARM_REG_PC)

ROOT = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
EXE = os.path.join(ROOT, "lean", ".lake", "build", "bin", "thumbtest")

EWRAM = (0x02000000, 0x40000)
IWRAM = (0x03000000, 0x8000)
ROM = (0x08000000, 0x1000000)
REGS = [UC_ARM_REG_R0, UC_ARM_REG_R1, UC_ARM_REG_R2, UC_ARM_REG_R3, UC_ARM_REG_R4,
        UC_ARM_REG_R5, UC_ARM_REG_R6, UC_ARM_REG_R7, UC_ARM_REG_R8, UC_ARM_REG_R9,
        UC_ARM_REG_R10, UC_ARM_REG_R11, UC_ARM_REG_R12, UC_ARM_REG_SP, UC_ARM_REG_LR,
        UC_ARM_REG_PC]
ABORT = {K.UC_ERR_READ_UNMAPPED, K.UC_ERR_WRITE_UNMAPPED, K.UC_ERR_READ_PROT,
         K.UC_ERR_WRITE_PROT, K.UC_ERR_READ_UNALIGNED, K.UC_ERR_WRITE_UNALIGNED}
FETCH = {K.UC_ERR_FETCH_UNMAPPED, K.UC_ERR_FETCH_PROT, K.UC_ERR_FETCH_UNALIGNED}
UNDEF = {K.UC_ERR_INSN_INVALID, K.UC_ERR_EXCEPTION}


def in_region(a, region):
    return region[0] <= a < region[0] + region[1]


def fetchable(pc):
    return in_region(pc, ROM) and pc % 2 == 0


def clamp_windows(windows):
    """Intersect (address, length) windows with EWRAM and IWRAM, merging
    overlaps."""
    spans = []
    for a, n in windows:
        for lo, size in (EWRAM, IWRAM):
            x, y = max(a, lo), min(a + n, lo + size)
            if x < y:
                spans.append((x, y))
    spans.sort()
    out = []
    for x, y in spans:
        if out and x <= out[-1][1]:
            out[-1] = (out[-1][0], max(out[-1][1], y))
        else:
            out.append((x, y))
    return [(x, y - x) for x, y in out]


@dataclass
class Case:
    """A test: code at `addr` (ROM), registers r0-r14, flags (NZCV as 4 bits),
    byte overrides of ROM and RAM (lists of (address, bytes)), the number of
    model steps and unicorn instructions, and RAM windows to compare."""
    tag: str
    addr: int
    code: bytes
    regs: list
    flags: int
    rom: list = field(default_factory=list)
    ram: list = field(default_factory=list)
    steps: int = 1
    count: int = 1
    stop: int = None
    windows: list = field(default_factory=list)
    excl: str = None
    mask_c: bool = False
    mode: str = "h"


@dataclass
class Result:
    outcome: str
    regs: list
    flags: int
    windows: list


class Oracle:
    """unicorn's TI925T (ARMv4T) core with the model's memory map: EWRAM and
    IWRAM read/write, ROM read/execute; everything else unmapped."""

    def __init__(self, rom_image: bytes = b""):
        uc = Uc(UC_ARCH_ARM, UC_MODE_THUMB)
        uc.ctl_set_cpu_model(UC_CPU_ARM_TI925T)
        uc.mem_map(EWRAM[0], EWRAM[1], UC_PROT_READ | UC_PROT_WRITE)
        uc.mem_map(IWRAM[0], IWRAM[1], UC_PROT_READ | UC_PROT_WRITE)
        uc.mem_map(ROM[0], ROM[1], UC_PROT_READ | UC_PROT_EXEC)
        self.image = rom_image
        if rom_image:
            uc.mem_write(ROM[0], rom_image)
        self.writes = []
        self.intr = None
        uc.hook_add(UC_HOOK_MEM_WRITE, self._on_write)
        uc.hook_add(UC_HOOK_INTR, self._on_intr)
        self.uc = uc

    def _on_write(self, uc, access, addr, size, value, data):
        self.writes.append((addr, size))

    def _on_intr(self, uc, intno, data):
        self.intr = (intno, uc.reg_read(UC_ARM_REG_PC))
        uc.emu_stop()

    def _rom_bg(self, a, n):
        off = a - ROM[0]
        chunk = self.image[off:off + n]
        return chunk + bytes(n - len(chunk))

    def run(self, c: Case) -> Result:
        uc = self.uc
        self.writes = []
        self.intr = None
        roms = [(a, bs) for a, bs in c.rom + [(c.addr, c.code)] if bs]
        for a, bs in roms:
            uc.mem_write(a, bs)
        for a, bs in c.ram:
            uc.mem_write(a, bs)
        if roms:
            lo = min(a for a, _ in roms)
            hi = max(a + len(bs) for a, bs in roms)
            uc.ctl_remove_cache(lo & ~0xfff, (hi + 0x1000) & ~0xfff)
        uc.reg_write(UC_ARM_REG_CPSR, (c.flags << 28) | 0xff)  # sys mode, T, I, F
        for i in range(15):
            uc.reg_write(REGS[i], c.regs[i])
        outcome = "ok"
        try:
            until = c.stop if c.stop is not None else 0xffffffff
            uc.emu_start(c.addr | 1, until, count=c.count)
        except UcError as e:
            outcome = ("abort" if e.errno in ABORT else "fetch" if e.errno in FETCH
                       else "undefined" if e.errno in UNDEF else f"error{e.errno}")
        regs = [uc.reg_read(r) for r in REGS]
        cpsr = uc.reg_read(UC_ARM_REG_CPSR)
        if self.intr is not None:
            n, pc = self.intr
            outcome = "swi" if n == 2 else "undefined" if n == 1 else f"intr{n}"
        elif outcome == "ok" and not cpsr & 0x20:
            outcome = "arm"
        if outcome == "ok" and c.stop is not None:
            outcome = "stopped" if regs[15] == c.stop else "ok"
        # compare every byte unicorn wrote (and the case's own windows), RAM only
        c.windows = clamp_windows(c.windows + [(a - 4, n + 8) for a, n in self.writes])
        wins = [bytes(uc.mem_read(a, n)) for a, n in c.windows]
        # restore the background
        for a, bs in roms:
            uc.mem_write(a, self._rom_bg(a, len(bs)))
        for a, bs in c.ram:
            uc.mem_write(a, bytes(len(bs)))
        for a, n in self.writes:
            if in_region(a, EWRAM) or in_region(a, IWRAM):
                uc.mem_write(a, bytes(n))
        return Result(outcome, regs, cpsr >> 28, wins)


def case_line(i: int, c: Case) -> str:
    stop = f"{c.stop:x}" if c.stop is not None else "-"
    fuel = c.steps
    regs = " ".join(f"{r & 0xffffffff:x}" for r in c.regs)
    roms = [(a, bs) for a, bs in c.rom + [(c.addr, c.code)] if bs]
    parts = [f"CASE {i} {c.mode} {fuel:x} {stop} {c.addr:x} {regs} {c.flags:x} 0",
             f"{len(roms):x}"]
    parts += [f"{a:x} {bs.hex()}" for a, bs in roms]
    parts.append(f"{len(c.ram):x}")
    parts += [f"{a:x} {bs.hex()}" for a, bs in c.ram]
    parts.append(f"{len(c.windows):x}")
    parts += [f"{a:x} {n:x}" for a, n in c.windows]
    return " ".join(parts)


def parse_result(toks):
    out = toks[0]
    regs = [int(t, 16) for t in toks[1:17]]
    flags = int(toks[17])
    wins = [bytes.fromhex(t) for t in toks[18:]]
    return Result(out, regs, flags, wins)


def run_model(cases, header_lines=(), exe=EXE):
    """Run the cases through the Lean model; returns a list of Results."""
    text = "".join(h + "\n" for h in header_lines)
    text += "".join(case_line(i, c) + "\n" for i, c in enumerate(cases))
    out = subprocess.run([exe], input=text, capture_output=True, text=True, check=True).stdout
    res = [None] * len(cases)
    for line in out.splitlines():
        toks = line.split()
        if not toks or toks[0] == "TRACE":
            continue
        if toks[1] == "parse-error":
            raise RuntimeError(f"model could not parse case {toks[0]}")
        res[int(toks[0])] = parse_result(toks[1:])
    return res


def compare(c: Case, m: Result, u: Result):
    """None if the model and unicorn agree; ('skip', reason) for a documented
    exclusion; ('mismatch', text) otherwise."""
    if c.excl:
        return ("skip", c.excl)
    mo = m.outcome
    kind = mo.split(":")[1] if mo.startswith("fault:") else None
    if kind == "unsupported":
        return ("skip", "model: behaviour not modelled (fault)")
    uo = u.outcome
    # unicorn checks the instruction count only when it fetches the next
    # instruction, so a branch to an unfetchable address is reported as a fetch
    # fault of the branch itself
    if uo == "fetch" and mo in ("ok", "stopped") and m.regs[15] == u.regs[15] \
            and not fetchable(u.regs[15]):
        uo = mo
    if kind == "arm":
        target = int(mo.split(":")[2], 16)
        if uo == "fetch" and u.regs[15] == target and not (in_region(target, ROM)
                                                            and target % 4 == 0):
            uo = "arm"
        if uo != "arm" or u.regs[15] != target:
            return ("mismatch", f"model {mo}, unicorn {uo} pc={u.regs[15]:08x}")
        # model reports the state before the bx; unicorn after it
        if m.regs[:15] != u.regs[:15] or m.flags != u.flags:
            return ("mismatch", "registers after bx to ARM state")
        return None
    if kind is not None:
        if uo != kind:
            return ("mismatch", f"model {mo}, unicorn {uo}")
        return None
    if mo.startswith("swi:"):
        if uo != "swi":
            return ("mismatch", f"model {mo}, unicorn {uo}")
    elif mo != uo:
        return ("mismatch", f"model {mo}, unicorn {uo}")
    fm, fu = m.flags, u.flags
    if c.mask_c:
        fm, fu = fm & ~2, fu & ~2
    diffs = []
    for i in range(16):
        if m.regs[i] != u.regs[i]:
            diffs.append(f"r{i}: model {m.regs[i]:08x} unicorn {u.regs[i]:08x}")
    if fm != fu:
        diffs.append(f"nzcv: model {m.flags:04b} unicorn {u.flags:04b}")
    for (a, n), wm, wu in zip(c.windows, m.windows, u.windows):
        if wm != wu:
            diffs.append(f"mem {a:08x}+{n}: model {wm.hex()} unicorn {wu.hex()}")
    return ("mismatch", "; ".join(diffs)) if diffs else None
