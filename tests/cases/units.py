"""What becomes of the cases as programs.

    python tests/cases/units.py [--only TEXT] [--list]

The library writes the Core-E of each file without an error (docs/spec 08 §8.2.1). Of each program it
is asked whether it is admitted, and of each of its entries alone whether it has a lowering, so that
the first thing that is missing in a program hides nothing behind it. A file stands in many cases, so
everything is counted once for each different text.

The table names what keeps the files without an error from having a program, and what the lowering says
of an entry that it does not take. --list names the files and the entries.

A row of one name has to be the same in every program: the run time compares it with its own as text,
and one that differs was made from the first use of it, not from what it stands for. That fails.

Needs `scons case_reports lean_library`, and coree-test, which `lake build` in lean/ makes.
"""

import argparse
import collections
import concurrent.futures
import pathlib
import re
import subprocess
import sys
import tempfile

import run

LOWERING = run.ROOT / "lean" / ".lake" / "build" / "bin" / ("coree-test.exe" if sys.platform == "win32" else "coree-test")


def output(*command, cwd=run.ROOT):
    ran = subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.PIPE, cwd=cwd, timeout=run.SECONDS)
    return ran.returncode, ran.stdout.decode(errors="replace").splitlines(), ran.stderr.decode(errors="replace").strip()


def lowering(unit):
    """What is said of the program, and of each entry; nothing of one that is taken."""
    _, lines, error = output(LOWERING, "lower", unit)
    last = (lines or [error])[-1]
    entries = [line.partition(": ") for line in output(LOWERING, "entries", unit)[1]]
    return "" if last == "-- admitted" else last, [(name, "" if why == "lowered" else why) for name, _, why in entries]


def rows(texts):
    """name -> the lines that stand for it in some program. The names of a script's own rows have its
    class in them, and several of the cases have a class of the same name."""
    found = collections.defaultdict(set)
    for text in texts:
        for line in text.decode().split("\n\n")[0].splitlines():
            kind, _, rest = line.partition(" ")
            # The types behind the name are part of it, and can have brackets of their own.
            depth, end = 0, len(rest)
            for end, c in enumerate(rest):
                if c == "(" and depth == 0:
                    break
                depth += (c in "([{") - (c in ")]}")
            if kind in ("prim", "storage", "request", "contract", "inst") and "script." not in rest[:end]:
                found[f"{kind} {rest[:end]}"].add(line)
    return {name: lines for name, lines in found.items() if len(lines) > 1}


def table(title, count):
    print(f"\n{title}")
    for what, n in count.most_common():
        print(f"{n:6}  {what}")


def main():
    options = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    options.add_argument("--program", type=pathlib.Path, default=run.PROGRAM)
    options.add_argument("--library", type=pathlib.Path, default=run.LIBRARY)
    options.add_argument("--only")
    options.add_argument("--list", action="store_true")
    given = options.parse_args()
    sys.path.insert(0, str(pathlib.Path(__file__).parent))
    import index

    run.index = index
    projects = [p for p in run.cases() if not given.only or given.only in p.name]
    texts = {(p.name, f.path): f.bytes for p in projects for f in p.files if f.path.endswith(".pet")}

    with tempfile.TemporaryDirectory() as folder:
        into, units = pathlib.Path(folder, "projects"), pathlib.Path(folder, "units")
        into.write_bytes(b"".join(map(run.blob, projects)))
        units.mkdir()
        code, lines, error = output(given.program.resolve(), into, given.library.resolve(), units)
        if code:
            print(f"{given.program} ended with {code}: {error}")
            return 1
        without = {}
        for project, path, *why in (line.split("\t")[1:] for line in lines if line.startswith("none\t")):
            without.setdefault(texts[project, path.removeprefix("res://")], (f"{project}/{path}", [w for w in why if w]))
        programs = {}
        for unit in sorted(units.rglob("*.e")):
            programs.setdefault(unit.read_bytes(), unit)
        with concurrent.futures.ThreadPoolExecutor(4) as pool:
            answers = dict(zip(programs, pool.map(lowering, programs.values())))
        names = {text: unit.relative_to(units).as_posix() for text, unit in programs.items()}

    reasons, refused, entries = collections.Counter(), collections.Counter(), 0
    for _, why in without.values():
        reasons.update({w.partition(": ")[0] for w in why})
    taken, listed = set(), []
    for text, (_, each) in answers.items():
        for name, why in each:
            # The entry as it stands in the text, so that one in two programs counts once.
            body = text.partition(f"\n{name}(".encode())[2].partition(b"\n}\n")[0]
            if (name, body) in taken:
                continue
            taken.add((name, body))
            entries += not why
            if why:
                refused[re.sub(r"\d+", "#", why)] += 1
                listed.append(f"  {names[text]} {name}: {why}")

    if given.list:
        print("without a program:", *(f"  {name}: {', '.join(why)}" for name, why in without.values()), sep="\n")
        print("\nprograms that are not admitted:", *(f"  {names[text]}: {why}" for text, (why, _) in answers.items() if why), sep="\n")
        print("\nentries without a lowering:", *listed, sep="\n")
    table("Different files without an error that have no program, by what they have in them:", reasons)
    table("Different entries without a lowering, by what is said of them:", refused)
    admitted = sum(not why for why, _ in answers.values())
    print(f"\n{len(set(texts.values()))} different files: {len(programs)} programs, {admitted} of them admitted; {len(without)} without an error have none")
    print(f"{len(taken)} different entries, {entries} of them with a lowering")
    several = rows(programs)
    for name, lines in several.items():
        print(f"\n{name} is written in {len(lines)} ways:", *sorted(lines), sep="\n  ")
    return 1 if several else 0


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    sys.exit(main())
