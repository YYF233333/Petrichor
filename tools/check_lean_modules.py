"""Checks that the default build of lean/ reaches every module on disk.

`lake build` makes the default targets of lean/lakefile.toml and what they
import, and says nothing of a file that none of them reaches: its proofs are
never checked. This follows the imports from those targets and fails on any
other file, unless EXCEPT gives a reason for it.

Usage: python tools/check_lean_modules.py [repository]
"""
import pathlib
import re
import sys

PROGRAM = "root of a program that another build makes"
OPEN = "a problem that is not solved yet"
EXCEPT = {
    "AdmitMain": PROGRAM,
    "KTrace": PROGRAM,
    "Ops.Gen": PROGRAM,
    "SyntaxCheck": PROGRAM,
    **{f"Problems.{m}": OPEN for m in (
        "P44", "Table.Conv", "P45", "Table.Common", "P49", "Table.Wf",
        "P50", "Table.Cover")},
}


def modules(folder, lean):
    return {".".join(p.relative_to(lean).with_suffix("").parts) for p in folder.rglob("*.lean")
            if ".lake" not in p.parts}


def roots(lean):
    """The modules that the default targets name."""
    toml = (lean / "lakefile.toml").read_text(encoding="utf-8")
    listed = lambda key, text: re.findall(
        r'"([^"]+)"', (re.search(key + r"\s*=\s*\[(.*?)\]", text, re.S) or [""] * 2)[1])
    one = lambda key, text: (re.search(key + r'\s*=\s*"([^"]+)"', text) or [None] * 2)[1]
    targets, found = listed("defaultTargets", toml), []
    for block in re.split(r"\n(?=\[\[)", toml):
        if one("name", block) not in targets:
            continue
        named = listed("globs", block) or listed("roots", block) or [one("root", block) or one("name", block)]
        for m in named:
            base = lean / m[:-2].replace(".", "/")
            if m.endswith(".*") and base.with_suffix(".lean").exists():
                found.append(m[:-2])
            found += modules(base, lean) if m.endswith((".*", ".+")) else [m]
    return found


def main(repository):
    lean = pathlib.Path(repository) / "lean"
    disk, seen, todo = modules(lean, lean), set(), roots(lean)
    while todo:
        m = todo.pop()
        if m in disk and m not in seen:
            seen.add(m)
            text = (lean / (m.replace(".", "/") + ".lean")).read_text(encoding="utf-8")
            todo += re.findall(r"^(?:public )?(?:meta )?import (?:all )?([\w.]+)", text, re.M)
    lost = sorted(disk - seen - EXCEPT.keys())
    stale = sorted(m for m in EXCEPT if m in seen or m not in disk)
    for m in lost:
        print(f"lean/{m.replace('.', '/')}.lean: no default target of lean/lakefile.toml reaches it, so nothing checks it")
    for m in stale:
        print(f"tools/check_lean_modules.py: {m} needs no exception any more")
    print(f"{len(seen)} of {len(disk)} Lean modules are in the default build")
    return 1 if lost or stale else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1] if len(sys.argv) > 1 else pathlib.Path(__file__).resolve().parents[1]))
