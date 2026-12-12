#!/usr/bin/env python3
"""Generate the verbatim pret/pokefirered excerpts quoted in Section 2.

Each excerpt is a set of line ranges of one source file of pret/pokefirered
at the commit the paper cites.  The output, one file per excerpt in
paper/generated/pret_<name>.tex, prints those lines verbatim and numbers
them with the file's own line numbers; elided lines are marked.  Every
source file is checked against its git blob id at that commit before
anything is written, so an excerpt can only come from the cited sources.

    python3 tools/gen_pret_excerpts.py             # download from GitHub
    python3 tools/gen_pret_excerpts.py --pret DIR  # local pokefirered checkout
    python3 tools/gen_pret_excerpts.py --check     # fail if any file is stale

Standard library only.
"""

import argparse
import hashlib
import os
import sys
import urllib.request

COMMIT = "ce6406d8c2eaf46d543c8a2606de0c3cb1951982"
RAW = "https://raw.githubusercontent.com/pret/pokefirered/" + COMMIT + "/"
BLOB = "https://github.com/pret/pokefirered/blob/" + COMMIT + "/"
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                   "..", "paper", "generated")

# git blob id of every file quoted, at COMMIT.
BLOBS = {
    "include/random.h": "fd6b88ad0af62f22951e6e81fa21e38b12480ece",
    "src/random.c": "635a1df5a59fa42a88f30ad884405db2bde95ea5",
    "src/battle_main.c": "64c9e59b7efdd2acf399716da40d4848da91a428",
    "include/battle.h": "ea91a3a80655c2129ddabebf57d6f8eb4e280ea8",
    "src/data/pokemon/species_info.h":
        "3e36c08ced6dec3d427673d8b2f787221a178aa2",
    "src/battle_ai_script_commands.c":
        "74a30773276bf807c903cd2e67c1a8ff67a6406c",
    "data/battle_ai_scripts.s": "85d043d41773d2a6d33766a5f1c03e70668dac94",
    "src/battle_script_commands.c":
        "67f90a37044db87091b2174f78fe1e31ad2ef10d",
    "include/battle_controllers.h":
        "334485c15be1e7ad2327f96417b7c73be3567c51",
    "data/battle_scripts_2.s": "6f41e3ce138c9276bdef763e1a659b37124ae768",
    "src/libagbsyscall.s": "61c23feb497ade0742be6845be7d5716574f54cc",
}

# name -> (file, the identifier quoted, ranges).  A range is (first, last) or
# (first, last, why the lines before it are left out).
EXCERPTS = {
    "random_h": ("include/random.h", "ISO_RANDOMIZE1", [(18, 19)]),
    "random_c": ("src/random.c", "Random", [(9, 13)]),
    "init": ("src/battle_main.c", "BattleStartClearSetData",
             [(2282, 2287)]),
    "fields": ("include/battle.h", "struct BattleStruct",
               [(384, 385), (416, 419, "other battle state")]),
    "chansey": ("src/data/pokemon/species_info.h",
                "gSpeciesInfo[SPECIES_CHANSEY]",
                [(3286, 3287), (3295, 3295, "base stats and types"),
                 (3311, 3311, "other species data")]),
    "ai_setup": ("src/battle_ai_script_commands.c", "BattleAI_SetupAIData",
                 [(336, 340)]),
    "ai_safari": ("data/battle_ai_scripts.s", "AI_Safari", [(3242, 3247)]),
    "flee": ("src/battle_ai_script_commands.c", "Cmd_if_random_safari_flee",
             [(1804, 1827)]),
    "order": ("src/battle_main.c", "SetActionsAndBattlersTurnOrder",
              [(3532, 3533), (3537, 3545, "local declarations")]),
    "run": ("src/battle_main.c", "HandleAction_Run",
            [(4283, 4285), (4305, 4308, "link battles"),
             (4317, 4332, "the player running")]),
    "watch": ("src/battle_main.c", "HandleAction_WatchesCarefully",
              [(4334, 4369)]),
    "bait": ("src/battle_main.c", "HandleAction_ThrowBait", [(4382, 4396)]),
    "rock": ("src/battle_main.c", "HandleAction_ThrowRock", [(4398, 4412)]),
    "ball_action": ("src/battle_main.c", "HandleAction_SafariZoneBallThrow",
                    [(4371, 4380)]),
    "ball_bonus": ("src/battle_script_commands.c", "sBallCatchBonuses",
                   [(807, 814)]),
    "ball_odds": ("src/battle_script_commands.c", "Cmd_handleballthrow",
                  [(9463, 9465),
                   (9491, 9499, "setup; ghost, trainer and tutorial battles"),
                   (9546, 9556, "the other kinds of ball")]),
    "ball_shakes": ("src/battle_script_commands.c", "Cmd_handleballthrow",
                    [(9571, 9572),
                     (9583, 9590, "the outright catch"),
                     (9598, 9598, "Master Ball; shake animation"),
                     (9608, 9612, "the catch")]),
    "shakes_enum": ("include/battle_controllers.h", "BALL_3_SHAKES_SUCCESS",
                    [(84, 92)]),
    "sqrt": ("src/libagbsyscall.s", "Sqrt", [(82, 85)]),
    "last_ball": ("data/battle_scripts_2.s", "BattleScript_ShakeBallThrow",
                  [(105, 114)]),
}


def git_blob_id(data: bytes) -> str:
    return hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest()


def read_source(path: str, pret: str | None) -> list[str]:
    if pret:
        with open(os.path.join(pret, path), "rb") as f:
            data = f.read()
    else:
        with urllib.request.urlopen(RAW + path) as r:
            data = r.read()
    got = git_blob_id(data)
    if got != BLOBS[path]:
        sys.exit(f"{path}: git blob {got} is not the one at {COMMIT[:7]} "
                 f"({BLOBS[path]})")
    return data.decode("utf-8").split("\n")


def tex_escape(s: str) -> str:
    return s.replace("\\", "\\textbackslash{}").replace("_", "\\_")


def render(name: str, lines: list[str]) -> str:
    path, what, ranges = EXCERPTS[name]
    first, last = ranges[0][0], ranges[-1][1]
    lang = "C" if path.endswith((".c", ".h")) else "{}"
    out = [
        "% Generated by tools/gen_pret_excerpts.py from pret/pokefirered",
        f"% at commit {COMMIT}.  Do not edit.",
        # \href is kept out of macro arguments, so that its '#' is safe.
        f"{{\\pretheader\\href{{{BLOB}{path}#L{first}-L{last}}}"
        f"{{\\code{{{tex_escape(path)}}}}}: \\code{{{tex_escape(what)}}}\\par}}",
        "\\nopagebreak",
    ]
    for i, r in enumerate(ranges):
        a, b = r[0], r[1]
        if i > 0:
            prev = ranges[i - 1][1]
            why = r[2] if len(r) > 2 else ""
            out.append(f"\\pretgap{{{prev + 1}}}{{{a - 1}}}{{{why}}}")
        frame = ("t" if i == 0 else "") + ("b" if i == len(ranges) - 1
                                           else "")
        last_block = i == len(ranges) - 1
        out.append(f"\\begin{{lstlisting}}[style=pret,language={lang},"
                   f"firstnumber={a},frame={frame or 'none'}"
                   + (",belowskip=\\medskipamount" if last_block else "")
                   + "]")
        for n in range(a, b + 1):
            text = lines[n - 1]
            if not text.isascii() or "\\end{lstlisting}" in text:
                sys.exit(f"{path}:{n} cannot be quoted in a listing")
            out.append(text)
        out.append("\\end{lstlisting}")
    return "\n".join(out) + "\n"


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--pret", help="local pret/pokefirered checkout at "
                    + COMMIT[:7] + " (default: download from GitHub)")
    ap.add_argument("--check", action="store_true",
                    help="compare with the committed files; write nothing")
    args = ap.parse_args()

    sources = {p: read_source(p, args.pret)
               for p in sorted({e[0] for e in EXCERPTS.values()})}
    stale = []
    for name, (path, _, ranges) in EXCERPTS.items():
        lines = sources[path]
        for r in ranges:
            if not 1 <= r[0] <= r[1] <= len(lines):
                sys.exit(f"{name}: lines {r[0]}-{r[1]} not in {path}")
        text = render(name, lines)
        dest = os.path.join(OUT, f"pret_{name}.tex")
        if args.check:
            try:
                with open(dest) as f:
                    if f.read() != text:
                        stale.append(dest)
            except FileNotFoundError:
                stale.append(dest)
        else:
            with open(dest, "w") as f:
                f.write(text)
    if stale:
        sys.exit("out of date: " + ", ".join(os.path.relpath(s) for s in stale))
    print(f"{len(EXCERPTS)} excerpts "
          + ("match the sources" if args.check else "written to " + os.path.relpath(OUT)))


if __name__ == "__main__":
    main()
