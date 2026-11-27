#!/usr/bin/env python3
"""Differential tests of the Lean Thumb model against unicorn's ARMv4T core.

The model (lean/SafariRom/Thumb.lean, hardware mode `stepHW`) and unicorn
2.1.4's TI925T core (ARMv4T, the GBA CPU's architecture) run the same
generated cases; registers, flags, the outcome (normal, swi, undefined, data
abort, ARM state) and all memory unicorn wrote must agree. Cases where the two
legitimately differ are excluded by `exclusion()` and counted per reason.

    python3 tools/diff_thumb.py            # full run (~500k cases)
    python3 tools/diff_thumb.py --quick    # ~10% of the cases
    python3 tools/diff_thumb.py --routines rom-build/pokefirered/pokefirered.gba
                                           # the extracted FireRed routines, also
                                           # checked against the C-level spec

Needs `pip install unicorn==2.1.4` and `lake build thumbtest` (in lean/).
"""
import argparse
import collections
import hashlib
import os
import random
import sys
import time

from thumb_oracle import (Case, Oracle, run_model, compare, EWRAM, IWRAM, ROM)

SPECIAL = [0, 1, 2, 3, 4, 7, 8, 15, 16, 31, 32, 33, 63, 64, 0x7f, 0x80, 0xff, 0x100,
           0x7fff, 0x8000, 0xffff, 0x10000, 0x7fffffff, 0x80000000, 0x80000001,
           0xfffffffe, 0xffffffff, 0x55555555, 0xaaaaaaaa]
SHAMT = [0, 1, 2, 15, 31, 32, 33, 63, 64, 96, 128, 224, 255]
M32 = 0xffffffff


def exclusion(h: int, h2: int = None):
    """Encodings where unicorn's TI925T and the ARM7TDMI (hence the model)
    legitimately differ. Returns the reason, or None."""
    if 0xe800 <= h <= 0xefff:
        return "blx suffix (ARMv5): undefined on ARMv4T, executed by unicorn"
    if 0xf000 <= h <= 0xf7ff and not (h2 is not None and h2 >= 0xf800):
        return "first half of bl without its second half: unicorn needs the pair"
    if h & 0xfc00 == 0x4400 and (h >> 8) & 3 != 3 and not h & 0xc0:
        return "format 5 with two low registers: undefined, executed by unicorn"
    if h & 0xf000 == 0xc000:
        rb, lst = (h >> 8) & 7, h & 0xff
        if lst == 0:
            return "empty ldmia/stmia list: ARM7TDMI quirk (checked by thumb.gba)"
        if not h & 0x800 and lst >> rb & 1 and lst & ((1 << rb) - 1):
            return "stmia, base in list not lowest: ARMv4 stores the new base (thumb.gba)"
    if h & 0xf500 == 0xb100:
        return "cbz/cbnz (Thumb-2): undefined on ARMv4T, executed by unicorn"
    if h & 0xff00 == 0xbf00:
        return "it/hints (Thumb-2): undefined on ARMv4T, executed by unicorn"
    return None


class Gen:
    def __init__(self, seed: int, scale: float):
        self.rng = random.Random(seed)
        self.scale = scale
        self.cases = []

    def n(self, k: int) -> int:
        return max(1, int(k * self.scale))

    def val(self) -> int:
        r = self.rng
        return r.choice(SPECIAL) if r.random() < 0.3 else r.getrandbits(32)

    def code_addr(self, mod4=None) -> int:
        a = 0x08100000 + self.rng.randrange(0, 0x300000) * 2
        if mod4 is not None:
            a = (a & ~3) | mod4
        return a

    def regs(self):
        r = [self.val() for _ in range(13)]
        r.append(0x03000400 + self.rng.randrange(0, 0x1e00) * 4)   # sp
        r.append(self.val())                                       # lr
        return r

    def rand_bytes(self, n):
        return bytes(self.rng.getrandbits(8) for _ in range(n))

    def add(self, tag, code, regs=None, flags=None, addr=None, **kw):
        if isinstance(code, int):
            code = [code]
        bs = b"".join(h.to_bytes(2, "little") for h in code)
        excl = kw.pop("excl", None) or exclusion(code[0], code[1] if len(code) > 1 else None)
        c = Case(tag=tag, addr=self.code_addr() if addr is None else addr, code=bs,
                 regs=self.regs() if regs is None else regs,
                 flags=self.rng.randrange(16) if flags is None else flags, excl=excl, **kw)
        self.cases.append(c)
        return c

    # --- data addresses -----------------------------------------------------
    def target(self, size: int, store: bool):
        """An address aligned to `size`: mostly inside EWRAM/IWRAM/ROM, sometimes
        at a region edge or unmapped."""
        r = self.rng
        k = r.random()
        if k < 0.4:
            a = EWRAM[0] + r.randrange(0, EWRAM[1])
        elif k < 0.7:
            a = IWRAM[0] + r.randrange(0, IWRAM[1])
        elif k < 0.85:
            a = 0x08800000 + r.randrange(0, 0x700000)
        else:
            a = r.choice([EWRAM[0], EWRAM[0] + EWRAM[1] - 4, EWRAM[0] + EWRAM[1],
                          IWRAM[0], IWRAM[0] + IWRAM[1] - 4, IWRAM[0] + IWRAM[1],
                          ROM[0], ROM[0] + ROM[1] - 4, ROM[0] + ROM[1], EWRAM[0] - 4,
                          0, 0x04000000, 0x05000000, 0x06000000, 0x0e000000, 0xfffffffc])
        return a & ~(size - 1) & M32

    def data_around(self, c: Case, a: int, before=8, after=12):
        lo = (a - before) & M32
        n = before + after
        bs = self.rand_bytes(n)
        if (EWRAM[0] <= lo and lo + n <= EWRAM[0] + EWRAM[1]) or \
                (IWRAM[0] <= lo and lo + n <= IWRAM[0] + IWRAM[1]):
            c.ram.append((lo, bs))
        elif ROM[0] + 0x700000 <= lo and lo + n <= ROM[0] + ROM[1]:
            c.rom.append((lo, bs))

    # --- generators per format ----------------------------------------------
    def f1(self):
        for op in range(3):
            for imm5 in range(32):
                for _ in range(self.n(200)):
                    rd, rs = self.rng.randrange(8), self.rng.randrange(8)
                    self.add("f1", (op << 11) | (imm5 << 6) | (rs << 3) | rd)

    def f2(self):
        for _ in range(self.n(12000)):
            r = self.rng
            h = 0x1800 | (r.randrange(2) << 10) | (r.randrange(2) << 9) | \
                (r.randrange(8) << 6) | (r.randrange(8) << 3) | r.randrange(8)
            self.add("f2", h)

    def f3(self):
        for op in range(4):
            for _ in range(self.n(3000)):
                r = self.rng
                imm = r.choice([0, 1, 0x7f, 0x80, 0xff]) if r.random() < 0.3 else r.randrange(256)
                self.add("f3", 0x2000 | (op << 11) | (r.randrange(8) << 8) | imm)

    def f4(self):
        r = self.rng
        shift_ops = {2, 3, 4, 7}
        for op in range(16):
            for x in SPECIAL:
                for y in SPECIAL:
                    if r.random() > self.scale:
                        continue
                    rd, rs = r.sample(range(8), 2)
                    regs = self.regs()
                    regs[rd], regs[rs] = x, y
                    if op in shift_ops and r.random() < 0.5:
                        regs[rs] = (r.getrandbits(24) << 8) | r.choice(SHAMT)
                    self.add("f4", 0x4000 | (op << 6) | (rs << 3) | rd, regs=regs,
                             mask_c=(op == 13))
        for _ in range(self.n(50000)):
            op, rd, rs = r.randrange(16), r.randrange(8), r.randrange(8)
            regs = self.regs()
            if op in shift_ops:
                regs[rs] = (self.val() & ~0xff) | r.choice(SHAMT + [r.randrange(256)])
            self.add("f4", 0x4000 | (op << 6) | (rs << 3) | rd, regs=regs, mask_c=(op == 13))

    def f5(self):
        r = self.rng
        for h in range(0x4400, 0x4800):
            for _ in range(self.n(20)):
                regs = self.regs()
                if r.random() < 0.5:   # plausible branch targets
                    for i in range(15):
                        if r.random() < 0.5:
                            regs[i] = self.code_addr() | r.randrange(2)
                self.add("f5", h, regs=regs)

    def f6(self):
        r = self.rng
        for imm in range(256):
            for mod4 in (0, 2):
                for _ in range(self.n(8)):
                    a = self.code_addr(mod4)
                    c = self.add("f6", 0x4800 | (r.randrange(8) << 8) | imm, addr=a)
                    lit = ((a + 4) & ~3) + imm * 4
                    c.rom.append((lit, self.rand_bytes(4)))

    def mem_case(self, tag, h, kind, rd, rb, ro=None, off=0):
        """A load/store with effective address aligned to the access size."""
        r = self.rng
        size = {"w": 4, "h": 2, "b": 1}[kind[-1]]
        store = kind.startswith("s")
        a = self.target(size, store)
        regs = self.regs()
        if ro is not None:
            if rb == ro:
                if a % 2:
                    a &= ~1
                regs[rb] = (a // 2) + (0x80000000 if r.random() < 0.5 else 0)
            else:
                regs[ro] = self.val()
                regs[rb] = (a - regs[ro]) & M32
        else:
            regs[rb] = (a - off) & M32
        c = self.add(tag, h, regs=regs)
        self.data_around(c, a)
        c.windows.append(((a & ~3) - 4 & M32, 12))
        return c

    def f78(self):
        r = self.rng
        kinds = {0: "sw", 1: "sb", 2: "lw", 3: "lb"}
        kinds8 = {0: "sh", 1: "lb", 2: "lh", 3: "lh"}
        for _ in range(self.n(30000)):
            op, f8 = r.randrange(4), r.randrange(2)
            rd, rb, ro = (r.randrange(8) for _ in range(3))
            h = 0x5000 | (op << 10) | (f8 << 9) | (ro << 6) | (rb << 3) | rd
            self.mem_case("f8" if f8 else "f7", h, (kinds8 if f8 else kinds)[op], rd, rb, ro=ro)

    def f9_11(self):
        r = self.rng
        for _ in range(self.n(20000)):
            fmt = r.choice([9, 9, 10, 11])
            load, rd, rb = r.randrange(2), r.randrange(8), r.randrange(8)
            if fmt == 9:
                byte, off5 = r.randrange(2), r.randrange(32)
                off = off5 if byte else off5 * 4
                h = 0x6000 | (byte << 12) | (load << 11) | (off5 << 6) | (rb << 3) | rd
                kind = ("l" if load else "s") + ("b" if byte else "w")
            elif fmt == 10:
                off5 = r.randrange(32)
                off = off5 * 2
                h = 0x8000 | (load << 11) | (off5 << 6) | (rb << 3) | rd
                kind = ("l" if load else "s") + "h"
            else:
                imm = r.randrange(256)
                off, rb = imm * 4, 13
                h = 0x9000 | (load << 11) | (rd << 8) | imm
                kind = ("l" if load else "s") + "w"
            self.mem_case(f"f{fmt}", h, kind, rd, rb, off=off)

    def f12_13(self):
        r = self.rng
        for _ in range(self.n(5000)):
            for mod4 in (0, 2):
                h = 0xa000 | (r.randrange(2) << 11) | (r.randrange(8) << 8) | r.randrange(256)
                self.add("f12", h, addr=self.code_addr(mod4))
            self.add("f13", 0xb000 | (r.randrange(2) << 7) | r.randrange(128))

    def f14(self):
        r = self.rng
        for h in list(range(0xb400, 0xb600)) + list(range(0xbc00, 0xbe00)):
            for _ in range(self.n(10)):
                regs = self.regs()
                if r.random() < 0.1:   # near the bottom/top of IWRAM
                    regs[13] = r.choice([IWRAM[0] + 4 * r.randrange(10),
                                         IWRAM[0] + IWRAM[1] - 4 * r.randrange(10)])
                c = self.add("f14", h, regs=regs)
                sp = regs[13]
                if h >= 0xbc00:
                    self.data_around(c, sp, 0, 40)
                c.windows.append((sp - 40, 80))

    def f15(self):
        r = self.rng
        for h in range(0xc000, 0xd000):
            for _ in range(self.n(3)):
                regs = self.regs()
                rb = (h >> 8) & 7
                base = self.target(4, False)
                regs[rb] = base
                c = self.add("f15", h, regs=regs)
                if h & 0x800:
                    self.data_around(c, base, 0, 36)
                c.windows.append((base - 8 & M32, 48))

    def f16_17(self):
        r = self.rng
        for cond in range(16):
            for fl in range(16):
                for _ in range(self.n(24)):
                    off = r.choice([0, 1, 0x7f, 0x80, 0xfe, 0xff]) if r.random() < 0.3 \
                        else r.randrange(256)
                    self.add("f16", 0xd000 | (cond << 8) | off, flags=fl)
        for n in range(256):
            for _ in range(self.n(4)):
                self.add("f17", 0xdf00 | n)

    def f18_19(self):
        r = self.rng
        for off in range(2048):
            for _ in range(self.n(2)):
                self.add("f18", 0xe000 | off)
        for _ in range(self.n(6000)):
            hi, lo = r.randrange(2048), r.randrange(2048)
            a = self.code_addr()
            # unicorn (1 KB pages) splits a pair that straddles a page boundary
            cnt = 2 if a & 0x3ff == 0x3fe else 1
            self.add("f19pair", [0xf000 | hi, 0xf800 | lo], addr=a, steps=2, count=cnt)
        for _ in range(self.n(3000)):
            regs = self.regs()
            regs[14] = self.code_addr() | (1 if r.random() < 0.1 else 0)
            self.add("f19lo", 0xf800 | r.randrange(2048), regs=regs)

    def sweep(self):
        """Every halfword, from three canonical states."""
        rng = self.rng
        states = []
        for low, lr in ((0x02020000, 0x08100000), (0x01010000, 0x08100100),
                        (0x03004000, 0x08100001)):
            regs = [low] * 8 + [rng.getrandbits(32) for _ in range(5)] + [0x03007000, lr]
            states.append((regs, rng.randrange(16)))
        step = max(1, int(1 / self.scale))
        for h in range(0, 0x10000, step):
            for regs, fl in states:
                self.add("sweep", h, regs=list(regs), flags=fl, addr=0x08200000,
                         mask_c=(h & 0xffc0 == 0x4340))


# --- whole FireRed routines -------------------------------------------------

SENTINEL = 0x08ffff00          # return address; both emulators stop there
STRUCT = 0x0203e000            # where gBattleStruct points in the tests
SCRIPT = 0x0203f000            # where the script pointers point
ROCK, BAIT, ESCAPE, FACTOR = 0x79, 0x7a, 0x7b, 0x7c   # gBattleStruct fields


def symbols():
    """Addresses and sizes from lean/SafariRom/Symbols.lean."""
    import re
    from thumb_oracle import ROOT
    out = {}
    path = os.path.join(ROOT, "lean", "SafariRom", "Symbols.lean")
    for m in re.finditer(r"def sym_(\w+) : Nat := 0x([0-9a-f]+)  -- size (\d+)", open(path).read()):
        out[m.group(1)] = (int(m.group(2), 16), int(m.group(3)))
    return out


def u32(bs, off=0):
    return int.from_bytes(bs[off:off + 4], "little")


class Routines:
    """Random states for the extracted routines, and the C-level expectation
    (`SafariCompute/Spec.lean`) where it is simple to state."""

    def __init__(self, seed, scale):
        self.rng = random.Random(seed)
        self.scale = scale
        self.sym = symbols()

    def n(self, k):
        return max(1, int(k * self.scale))

    def base_case(self, name, regs=None):
        r = self.rng
        entry, _ = self.sym[name]
        regs = regs or [r.getrandbits(32) for _ in range(13)]
        regs = regs + [0x03007e00, SENTINEL | 1]
        c = Case(tag=name, addr=entry, code=b"", regs=regs, flags=r.randrange(16),
                 steps=300000, count=300000, stop=SENTINEL)
        return c

    def battle_ram(self, c):
        """Random battle globals with consistent pointers and indices."""
        r = self.rng
        sym = self.sym
        for name, (a, size) in sym.items():
            if 0x02000000 <= a < 0x04000000 and size:
                c.ram.append((a, bytes(r.getrandbits(8) for _ in range(size))))
        fix = {
            "gBattleStruct": STRUCT.to_bytes(4, "little"),
            "gBattlescriptCurrInstr": SCRIPT.to_bytes(4, "little"),
            "sAIScriptPtr": (SCRIPT + 0x100).to_bytes(4, "little"),
            "gCurrentTurnActionNumber": bytes([r.randrange(4)]),
            "gBattlerByTurnOrder": bytes(r.randrange(4) for _ in range(4)),
            "gActiveBattler": bytes([r.randrange(4)]),
            "gBattlerAttacker": bytes([r.randrange(4)]),
            "gBattlerTarget": bytes([r.randrange(4)]),
            "gBattleTypeFlags": ((0x80 if r.random() < 0.7 else r.getrandbits(32))
                                 .to_bytes(4, "little")),
            # most battle-script commands do nothing while a controller is busy
            "gBattleControllerExecFlags": ((0 if r.random() < 0.7 else r.getrandbits(32))
                                           .to_bytes(4, "little")),
        }
        for name, bs in fix.items():
            c.ram.append((sym[name][0], bs))
        block = bytearray(r.getrandbits(8) for _ in range(0x300))
        # Safari counters in their reachable ranges most of the time
        if r.random() < 0.8:
            block[ROCK] = r.randrange(7)
            block[BAIT] = 0 if block[ROCK] else r.randrange(7)
            block[ESCAPE] = r.randrange(2, 21)
            block[FACTOR] = r.randrange(1, 21)
        c.ram.append((STRUCT, bytes(block)))
        c.ram.append((SCRIPT, bytes(r.getrandbits(8) for _ in range(0x200))))
        c.windows += [(a, len(bs)) for a, bs in c.ram]
        return block

    def rng_value(self, c):
        v = self.rng.getrandbits(32)
        c.ram.append((self.sym["gRngValue"][0], v.to_bytes(4, "little")))
        return v

    def cases(self):
        """(case, expectation) pairs; an expectation maps the model's final
        state (registers, RAM read through `peek`) to an error string or None."""
        r = self.rng
        out = []
        for _ in range(self.n(100000)):
            c = self.base_case("Random")
            seed = self.rng_value(c)
            c.windows.append((self.sym["gRngValue"][0], 4))
            new = (seed * 1103515245 + 24691) & M32
            out.append((c, lambda res, peek, new=new:
                        None if res.regs[0] == new >> 16 and peek(0x03005000, 4) == new
                        else "Random() differs from the LCG"))
        edge = [0, 1, 2, 3, 7, 10, 100, 255, 0x10000, 0x0fffffff, 0x10000000, 0x7fffffff,
                0x80000000, 0x80000001, 0xffffffff, 0xfffffffe, 0x40000000]
        for name in ("__udivsi3", "__umodsi3", "__divsi3", "__modsi3"):
            for _ in range(self.n(100000)):
                x = r.choice(edge) if r.random() < 0.3 else r.getrandbits(r.choice([8, 16, 32]))
                y = r.choice(edge) if r.random() < 0.3 else r.getrandbits(r.choice([4, 8, 16, 32]))
                regs = [x, y] + [r.getrandbits(32) for _ in range(11)]
                c = self.base_case(name.replace("__", "lib_"), regs)
                out.append((c, lambda res, peek, name=name, x=x, y=y: div_check(name, x, y, res)))
        for name, fn in (("HandleAction_ThrowBait", bait_check), ("HandleAction_ThrowRock", rock_check),
                         ("Cmd_if_random_safari_flee", flee_check),
                         ("HandleAction_WatchesCarefully", None),
                         ("HandleAction_SafariZoneBallThrow", None),
                         ("Cmd_handleballthrow", None)):
            for _ in range(self.n(10000)):
                c = self.base_case(name)
                block = self.battle_ram(c)
                seed = self.rng_value(c)
                exp = None
                if fn:
                    exp = (lambda res, peek, fn=fn, block=bytes(block), seed=seed:
                           fn(block, seed, res, peek))
                out.append((c, exp))
        return out


def rand_of(seed):
    return (((seed * 1103515245 + 24691) & M32) >> 16)


def div_check(name, x, y, res):
    if y == 0:
        return None                     # __div0 returns; the result is unspecified
    sx = x - (1 << 32) if x >> 31 else x
    sy = y - (1 << 32) if y >> 31 else y
    if name == "__udivsi3":
        want = x // y
    elif name == "__umodsi3":
        want = x % y
    elif name == "__divsi3":
        q = abs(sx) // abs(sy)
        want = (q if (sx < 0) == (sy < 0) else -q) & M32
    else:
        rem = abs(sx) % abs(sy)
        want = (rem if sx >= 0 else -rem) & M32
    return None if res.regs[0] == want else f"{name}({x:#x}, {y:#x}) = {res.regs[0]:#x}, C gives {want:#x}"


def bait_check(block, seed, res, peek):
    rnd = rand_of(seed)
    b = (block[BAIT] + rnd % 5 + 2) & 0xff
    b = 6 if b > 6 else b
    f = block[FACTOR] >> 1
    f = 3 if f <= 2 else f
    got = (peek(STRUCT + ROCK, 1), peek(STRUCT + BAIT, 1), peek(STRUCT + FACTOR, 1))
    return None if got == (0, b, f) else f"bait: (rock, bait, factor) = {got}, spec {(0, b, f)}"


def rock_check(block, seed, res, peek):
    rnd = rand_of(seed)
    k = (block[ROCK] + rnd % 5 + 2) & 0xff
    k = 6 if k > 6 else k
    f = (block[FACTOR] * 2) & 0xff
    f = 20 if f > 20 else f
    got = (peek(STRUCT + ROCK, 1), peek(STRUCT + BAIT, 1), peek(STRUCT + FACTOR, 1))
    return None if got == (k, 0, f) else f"rock: (rock, bait, factor) = {got}, spec {(k, 0, f)}"


def flee_check(block, seed, res, peek):
    rock, bait, esc = block[ROCK], block[BAIT], block[ESCAPE]
    if rock:
        lvl = (esc * 2) & 0xff
        lvl = 20 if lvl > 20 else lvl
    elif bait:
        lvl = (esc // 4) & 0xff
        lvl = 1 if lvl == 0 else lvl
    else:
        lvl = esc
    flees = (rand_of(seed) % 100) & 0xff < (lvl * 5) & 0xff
    ptr = SCRIPT + 0x100
    want = peek(ptr + 1, 4) if flees else ptr + 5
    got = peek(0x02039a00, 4)
    return None if got == want else f"flee: script pointer {got:#x}, spec {want:#x}"


def run_routines(rom_path, seed, scale, exe):
    image = open(rom_path, "rb").read()
    oracle = Oracle(image)
    pairs = Routines(seed, scale).cases()
    cases = [c for c, _ in pairs]
    t0 = time.time()
    ures = [oracle.run(c) for c in cases]
    t1 = time.time()
    hdr = [f"ROMFILE {os.path.abspath(rom_path)} 8000000"]
    mres = run_model(cases, hdr) if exe is None else run_model(cases, hdr, exe)
    t2 = time.time()
    stats, skips, specs, bad = collections.Counter(), collections.Counter(), collections.Counter(), []
    outcomes = collections.Counter()
    for (c, exp), m, u in zip(pairs, mres, ures):
        v = compare(c, m, u)
        outcomes[(c.tag, m.outcome.split(":")[0] + (":" + m.outcome.split(":")[1]
                                                    if m.outcome.startswith(("fault", "swi")) else ""))] += 1
        if v is not None:
            if v[0] == "skip":
                skips[v[1]] += 1
            else:
                bad.append((c, m, u, v[1]))
            continue
        stats[c.tag] += 1
        if exp is not None and m.outcome == "stopped":
            def peek(a, n, c=c, m=m):
                for (wa, wn), wb in zip(c.windows, m.windows):
                    if wa <= a and a + n <= wa + wn:
                        return int.from_bytes(wb[a - wa: a - wa + n], "little")
                raise KeyError(hex(a))
            err = exp(m, peek)
            specs[(c.tag, err is None)] += 1
            if err:
                bad.append((c, m, u, "spec: " + err))
    print(f"[routines] {len(cases)} runs (unicorn {t1 - t0:.0f}s, model {t2 - t1:.0f}s)")
    for (tag, out), k in sorted(outcomes.items()):
        print(f"  {tag:34s} {out:22s} {k}")
    for (tag, ok), k in sorted(specs.items()):
        print(f"  spec check {tag:34s} {'agrees' if ok else 'DIFFERS'} {k}")
    return stats, skips, bad


def run_cases(cases, oracle, label, exe=None):
    t0 = time.time()
    ures = [oracle.run(c) for c in cases]
    t1 = time.time()
    mres = run_model(cases) if exe is None else run_model(cases, exe=exe)
    t2 = time.time()
    stats = collections.Counter()
    skips = collections.Counter()
    bad = []
    for c, m, u in zip(cases, mres, ures):
        v = compare(c, m, u)
        if v is None:
            stats[c.tag] += 1
        elif v[0] == "skip":
            skips[v[1]] += 1
        else:
            bad.append((c, m, u, v[1]))
    print(f"[{label}] {len(cases)} cases: {sum(stats.values())} agree, "
          f"{sum(skips.values())} excluded, {len(bad)} mismatches "
          f"(unicorn {t1 - t0:.0f}s, model {t2 - t1:.0f}s)")
    return stats, skips, bad


def report(stats, skips, bad, limit=25):
    print("agreeing cases per generator:")
    for k in sorted(stats):
        print(f"  {k:10s} {stats[k]}")
    print("excluded cases per reason:")
    for k, v in skips.most_common():
        print(f"  {v:7d}  {k}")
    for c, m, u, why in bad[:limit]:
        print(f"MISMATCH {c.tag} @{c.addr:08x} code={c.code.hex()} "
              f"regs={[hex(x) for x in c.regs]} flags={c.flags:04b}: {why}")
        print(f"   model {m.outcome}; unicorn {u.outcome}")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--quick", action="store_true")
    ap.add_argument("--seed", type=int, default=20261127)
    ap.add_argument("--only", default=None, help="comma-separated generator names")
    ap.add_argument("--exe", default=None, help="another build of thumbtest")
    ap.add_argument("--routines", default=None, metavar="GBA",
                    help="run the extracted FireRed routines from this ROM image")
    args = ap.parse_args()
    if args.routines:
        s, k, b = run_routines(args.routines, args.seed, 0.1 if args.quick else 1.0, args.exe)
        report(s, k, b)
        print(f"TOTAL {sum(s.values()) + sum(k.values()) + len(b)} routine runs: "
              f"{sum(s.values())} agree, {sum(k.values())} excluded, {len(b)} mismatches")
        sys.exit(1 if b else 0)
    gen = Gen(args.seed, 0.1 if args.quick else 1.0)
    names = ["f1", "f2", "f3", "f4", "f5", "f6", "f78", "f9_11", "f12_13", "f14", "f15",
             "f16_17", "f18_19", "sweep"]
    if args.only:
        names = args.only.split(",")
    oracle = Oracle()
    tot_stats, tot_skips, tot_bad = collections.Counter(), collections.Counter(), []
    digest = hashlib.sha256()
    for name in names:
        gen.cases = []
        getattr(gen, name)()
        for c in gen.cases:
            digest.update(repr((c.addr, c.code, c.regs, c.flags, c.rom, c.ram)).encode())
        s, k, b = run_cases(gen.cases, oracle, name, args.exe)
        tot_stats.update(s)
        tot_skips.update(k)
        tot_bad += b
    report(tot_stats, tot_skips, tot_bad)
    total = sum(tot_stats.values()) + sum(tot_skips.values()) + len(tot_bad)
    print(f"TOTAL {total} cases (seed {args.seed}, sha256 {digest.hexdigest()[:16]}): "
          f"{sum(tot_stats.values())} agree, {sum(tot_skips.values())} excluded, "
          f"{len(tot_bad)} mismatches")
    sys.exit(1 if tot_bad else 0)


if __name__ == "__main__":
    main()
