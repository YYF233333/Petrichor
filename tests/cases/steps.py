"""Runs the programs of the cases in Godot and compares what is seen with their comments.

    python tests/cases/steps.py [GODOT] [--only TEXT] [--accept] [--write FILE] [--against FILE]
                                [--program EXE] [--library LIB]

The checker writes the Core-E of each program (`scons case_reports lean_library`), Lean lowers and
admits it, and the run time of `scons library` takes the steps of each case (README.md) in a headless
Godot: steps/main.gd is the host. What a case prints, and each `ProgramError` with its kind and
its place in the source, has to be what stands below the steps, in that order. When the host has
let go of the object, no object of the case may be left but nodes, which a program frees itself.
What the engine reports by itself has no notation in the cases. It is printed at the end.

A case that cannot be run is not passed. These are counted by the reason, on every run:

- no program: the checker writes none, with its reason, or it reports an error;
- not admitted: Lean does not lower or admit it;
- not loaded: the run time refuses it, mostly for a row that is not written yet;
- a step that is not written yet in this runner.

Where a file as a whole does not run, each of its cases gets a program of its own, without what the
case does not reach (cut.py). The count says how many ran so.

runs.txt has how many cases of each program run, which may only grow, and the cases whose result
is known to be wrong, which may only become fewer. The run fails with whatever differs from it,
so that nothing falls out of the runs without a word. --accept writes it anew; its diff is what a
change has done. --only takes the programs with TEXT in their names, and shows all that is seen.

Two totals cannot be compared, as each revision has cases of its own. --write lists the cases with
how each has come out, and --against compares with such a list from another revision: the cases that
both have, one by one, and beside them those that came and went.
"""

import argparse
import collections
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import time

import cut
import index
import run
import states

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
GODOT = "C:/godot-official/4.8-stable/Godot_v4.8-stable_win64.exe"
RUNS = HERE / "runs.txt"
WORK = ROOT / "build" / "cases-run"
SECONDS = 30  # So long may a case last.
ENDS = 40  # So often may Godot end early before the run gives up.
ERROR = re.compile(r"ProgramError: (\w+)(?: at (\S+))? \((.*)\)")
SHOWN = 40
OWNER = {"no program": "the checker", "not admitted": "the lowering and admission", "not loaded": "the run time"}

# `program` is the project of run.cases() and `path` its file with the steps. `steps` are
# (step, what is to be seen), the first for `new`.
Case = collections.namedtuple("Case", "key program path source line steps")


def cases(projects):
    found = []
    for path, line, rules, title, lines, program in index.cases():
        steps = [("new", [])]
        for _, body in lines:
            if body.startswith("   "):
                steps[-1][1].append(body[3:])
            elif body == " new":
                pass
            elif body not in (index.NEEDS, *index.WRITTEN):
                steps.append((body[1:], []))
        if len(steps) == 1 and not steps[0][1]:
            continue  # It is about the checker.
        source = path.relative_to(HERE).as_posix()
        if isinstance(program, tuple):
            name = f"{source.removesuffix('.pet')}#{program[1]}"
        else:
            name = (program.relative_to(HERE).as_posix()).removesuffix(".pet")
        own = path.name if isinstance(program, tuple) or program == path else path.relative_to(program).as_posix()
        if not projects[name].marks:
            found.append(Case(f"{source} | {' '.join(rules)}: {title}", name, own, source, line, steps))
    return found


def programs(projects, given):
    """Writes the Core-E of each program below WORK/p, and says why some have none: (project, path) -> why."""
    listed, out = WORK / "projects", WORK / "p"
    with listed.open("wb") as f:
        for p in projects:
            f.write(f"project {p.name}\n".encode())
            for file in p.files:
                f.write(f"file {len(file.bytes)} {file.path}\n".encode() + file.bytes + b"\n")
    said = subprocess.run([given.program.resolve(), listed, given.library.resolve(), out], stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=1200, cwd=ROOT)
    if said.returncode:
        sys.exit(f"case_reports ended with {said.returncode}: {said.stderr.decode(errors='replace')}")
    why = {}
    for line in said.stdout.decode(errors="replace").splitlines():
        kind, *fields = line.split("\t")
        if kind == "none":
            why[fields[0], fields[1].removeprefix("res://")] = fields[2]
        elif kind == "report" and fields[4] == "error":
            why.setdefault((fields[0], fields[1]), f"an error, {fields[5]}: ")
    return why


def alone(project, case):
    """The program of a file with only what the case needs, or None if that is all of it."""
    file = project.files[0]
    if file.path != case.path or "/" in case.path or len(pathlib.PurePath(case.source).parts) > 2 or b"\r" in file.bytes:
        return None
    text = cut.reached(file.bytes.decode(errors="replace"), {m[1] for step, _ in case.steps if (m := re.match(r"call (\w+)", step))})
    return text and project._replace(name=f"{project.name}@{case.line}", files=[file._replace(bytes=text.encode()), *project.files[1:]])


def written(value):
    return json.dumps(value, ensure_ascii=False)


def play(some, godot):
    """Lets Godot take the steps, and gives key -> what it wrote. A case that ends or stops the program is left out."""
    seen, left = {}, list(some)
    for _ in range(ENDS):
        if not left:
            break
        lines = ["static func all() -> Array:", "\treturn ["]
        for case in left:
            steps = []
            for step, _ in case.steps[1:]:
                called = re.fullmatch(r"call (\w+)\((.*)\)", step)
                steps.append(f'["call", "{called[1]}", [{called[2]}]]' if called else f'["{step}"]')
            lines.append(f"\t\t[{written(case.key)}, {written(f'res://p/{case.program}/{case.path}')}, [{', '.join(steps)}]],")
        (WORK / "cases.gd").write_text("\n".join([*lines, "\t]"]) + "\n", encoding="utf-8", newline="\n")
        out = WORK / "seen.txt"
        out.write_bytes(b"")
        why = watch([godot, "--headless", "--path", WORK, "--script", "res://main.gd"], out)
        begun = None
        for line in out.read_text(encoding="utf-8").splitlines():
            said = json.loads(line)
            begun = said.get("begin", begun)
            if "case" in said:
                seen[said["case"]] = said
        if begun is None:
            sys.exit(f"Godot begins no case: {why}\n{(WORK / 'godot.txt').read_text(encoding='utf-8', errors='replace')[-2000:]}")
        if begun not in seen:
            seen[begun] = {"ended": why}
        left = [case for case in left if case.key not in seen]
    return seen


def watch(command, out):
    """Runs Godot until it ends, or no case has ended for SECONDS."""
    flags = subprocess.BELOW_NORMAL_PRIORITY_CLASS if sys.platform == "win32" else 0
    with (WORK / "godot.txt").open("wb") as log:
        process = subprocess.Popen(command, stdout=log, stderr=log, creationflags=flags)
        size, since = 0, time.monotonic()
        while process.poll() is None:
            time.sleep(0.1)
            if (now := out.stat().st_size) != size:
                size, since = now, time.monotonic()
            if time.monotonic() - since > SECONDS:
                process.kill()
                process.wait()
                return f"no end after {SECONDS} s"
    return f"Godot ends with {process.returncode}"


class Source:
    """The text of a program and where its steps stand in it."""

    def __init__(self, project, path):
        self.bytes = next(f.bytes for f in project.files if f.path == path)
        places = WORK / "p" / project.name / f"{path}.places"
        self.places = {}
        for line in places.read_text(encoding="utf-8").splitlines():
            step, begin, end = line.rsplit(" ", 2)
            self.places[step] = (int(begin), int(end))

    def piece(self, text):
        """The bytes from which to which the piece of a case stands."""
        word, at = text.encode(), 0
        before = rb"(?<!\w)(?<!func )" if re.match(r"\w", text) else b""
        after = rb"(?!\w)" if re.search(r"\w$", text) else b""
        for line in self.bytes.splitlines(keepends=True):
            if not line.lstrip().startswith(b"#"):
                if found := re.search(before + re.escape(word) + after, line):
                    return at + found.start(), at + found.end()
            at += len(line)
        return 0, 0

    def excerpt(self, step):
        begin, end = self.places.get(step, (0, 0))
        text = self.bytes[begin:end].decode(errors="replace").split("\n")[0]
        return f"`{text[:60]}`" if text else f"a place that the source lacks ({step})"


def lines_of(entries):
    """What is seen as lines: ("print", text) or ("error", text)."""
    found, text = [], ""
    for kind, said in [*entries, ["end", ""]]:
        if kind == "print":
            text += said
            continue
        if text:
            found += [("print", line) for line in text.removesuffix("\n").split("\n")]
            text = ""
        if kind != "end":
            found.append((kind, said))
    return found


def differs(wanted, got, source):
    """None if the line that is seen is the one that the case has, or else what it is."""
    kind, said = got
    if kind == "print":
        return None if wanted == said and not index.FAILURE.fullmatch(wanted) else said
    failed = ERROR.fullmatch(said.strip())
    if kind != "error" or not failed:
        return f"{kind}: {said.strip()}"
    shown = f"! {failed[1]} at {source.excerpt(failed[2])}"
    if not (expected := index.FAILURE.fullmatch(wanted)):
        return shown
    begin, end = source.piece(expected[2])
    at = source.places.get(failed[2], (-1, -1))[0]
    return None if expected[1] in (failed[1], "?") and begin <= at < end else shown


def engine_only(kind, said):
    return kind == "error" and not said.startswith("ProgramError")


def judge(case, said, source):
    """What is wrong with what is seen, as lines of text."""
    if "ended" in said:
        return [said["ended"]]
    wrong = []
    for (step, wanted), entries in zip(case.steps, said["steps"]):
        got = [(kind, text) for kind, text in lines_of(entries) if not engine_only(kind, text)]
        for n in range(max(len(wanted), len(got))):
            if n >= len(got):
                wrong.append(f"{step}: nothing, not {wanted[n]}")
            elif (shown := differs(wanted[n] if n < len(wanted) else "", got[n], source)) is not None or n >= len(wanted):
                wrong.append(f"{step}: {shown if shown is not None else 'an empty line'}, not {wanted[n] if n < len(wanted) else 'more'}")
            else:
                continue
            break
    if said["left"] > 0:
        wrong.append(f"{said['left']} objects are left")
    return wrong


def reason(said):
    """A reason without the names and numbers of one program: the first thing that was reported."""
    said = said[0][1].replace("subset/pending in : ", "")
    said = re.sub(r"^res://\S+ does not load: ", "", said).replace("Σ: ", "")
    said = re.sub(r"(script|class)\.[\w.]+", "C", said)
    # A line of a row stands before what is wrong with it, or it is the row itself.
    said = re.sub(r"^(storage|request|prim) .*?: (?=the run time|C |Array|Dictionary)", "", said)
    return re.sub(r"\d+", "N", said)[:150]


def attempt(some, projects, given, seen):
    """Runs the cases that can run and puts what they show into seen. Gives why the others do not: key -> reason."""
    none = programs([projects[n] for n in dict.fromkeys(c.program for c in some)], given)
    waits, ready = {}, []
    for case in some:
        step = next((s for s, _ in case.steps if not re.match(r"new|frame|call ", s)), None)
        if step:
            waits[case.key] = f"a step that is not written yet: {step}"
        elif (WORK / "p" / case.program / f"{case.path}.e").exists():
            ready.append(case)
        else:
            # The checker's reason, and behind the last colon the declaration that it is about.
            waits[case.key] = "no program: " + none.get((case.program, case.path), "no reason given: ").rpartition(": ")[0]
    shown = play(ready, os.path.abspath(given.godot))
    for case in ready:
        said = shown.get(case.key)
        if said is None:
            waits[case.key] = f"Godot ended {ENDS} times before"
        elif why := next((k for k in ("not admitted", "not loaded") if k in said), None):
            waits[case.key] = f"{why}: {reason(said[why])}"
        else:
            seen[case.key] = said
    return waits


def prepare():
    """Makes the project anew that Godot runs."""
    run.index = index

    shutil.rmtree(WORK, ignore_errors=True)
    shutil.copytree(HERE / "steps", WORK)
    shutil.copytree(ROOT / "tests" / "exec" / "project" / "bin", WORK / "bin", ignore=lambda _, names: [n for n in names if not n.endswith((".dll", ".so", ".dylib"))])
    (WORK / ".godot").mkdir()
    (WORK / ".godot" / "extension_list.cfg").write_text("res://petrichor.gdextension\n", encoding="utf-8", newline="\n")


def main():
    options = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    options.add_argument("godot", nargs="?", default=GODOT)
    options.add_argument("--only")
    options.add_argument("--accept", action="store_true")
    options.add_argument("--write", type=pathlib.Path)
    options.add_argument("--against", type=pathlib.Path)
    options.add_argument("--program", type=pathlib.Path, default=run.PROGRAM)
    options.add_argument("--library", type=pathlib.Path, default=run.LIBRARY)
    given = options.parse_args()
    prepare()
    projects = {p.name: p for p in run.cases()}
    every = cases(projects)
    some = [c for c in every if not given.only or given.only in c.program]
    seen, own = {}, {}
    waits = attempt(some, projects, given, seen)
    for case in some:
        if case.key in waits and (project := alone(projects[case.program], case)):
            projects[project.name] = project
            own[case.key] = case._replace(program=project.name)
    if own:
        for key, why in attempt(list(own.values()), projects, given, seen).items():
            # A program that is cut wrongly has errors, and says nothing about the case.
            if not why.startswith("no program: an error"):
                waits[key] = why
    ran, wrong, engine = [c for c in some if c.key in seen], {}, collections.defaultdict(list)
    for case in ran:
        shown = seen[case.key]
        if found := judge(case, shown, Source(projects[own.get(case.key, case).program], case.path)):
            wrong[case.key] = found
        for entries in shown.get("steps", []):
            for kind, text in entries:
                if engine_only(kind, text) and case.key not in engine[text]:
                    engine[text].append(case.key)
        if given.only:
            print(f"\n{case.source}:{case.line} {case.key.split(' | ')[1]}")
            for (step, _), entries in zip(case.steps, shown.get("steps", [])):
                print(f"  {step}", *(f"    {kind}: {text}" for kind, text in lines_of(entries)), sep="\n")

    if engine := {text: keys for text, keys in engine.items() if keys}:
        print("\nthe engine reports by itself, in cases that are not wrong for it:")
        for text, keys in engine.items():
            print(f"  {text}  ({len(keys)}, as in {keys[0]})")

    counts = collections.Counter(c.program for c in ran)
    text = RUNS.read_text(encoding="utf-8").splitlines() if RUNS.exists() else []
    listed = [l for l in text if l and not l.startswith("#")]
    known = {l for l in listed if " | " in l}
    before = {l.rsplit(" ", 1)[0]: int(l.rsplit(" ", 1)[1]) for l in listed if " | " not in l}
    if given.accept and not given.only:
        RUNS.write_text(
            "# How many cases of each program run in Godot. Made by `python tests/cases/steps.py --accept`.\n"
            + "".join(f"{name} {n}\n" for name, n in sorted(counts.items()))
            + "# The cases among them whose result is known to be wrong.\n"
            + "".join(f"{key}\n" for key in sorted(wrong)),
            encoding="utf-8",
            newline="\n",
        )
        known, before = set(wrong), dict(counts)
    if given.only:
        known, before = known & {c.key for c in some}, {n: k for n, k in before.items() if given.only in n}

    at = {c.key: f"{c.source}:{c.line}" for c in some}
    fresh = [key for key in wrong if key not in known]
    for key in fresh[:SHOWN]:
        print(f"\nwrong: {at[key]} {key.split(' | ', 1)[1]}", *(f"  {line}" for line in wrong[key]), sep="\n")
    if len(fresh) > SHOWN:
        print(f"\nand {len(fresh) - SHOWN} more are wrong")
    gone = sorted(known - set(wrong))
    if gone:
        print(f"\nno longer wrong, or not run, and still in {RUNS.name}:", *(f"  {key}" for key in gone), sep="\n")
    moved = [(n, before.get(n, 0), counts[n]) for n in sorted({*before, *counts}) if before.get(n, 0) != counts[n]]
    if moved:
        print(f"\nother numbers of cases than in {RUNS.name}:", *(f"  {n}: {now} run, not {then}" for n, then, now in moved), sep="\n")
    print(f"\n{len(some)} cases with steps in {len({c.program for c in some})} programs")
    print(f"  {len(ran)} run, {sum(c.key in own for c in ran)} of them without the rest of their file")
    print(f"  {len(ran) - len(wrong)} give what they should, {len(wrong)} do not" + (f" ({len(wrong) - len(fresh)} known)" if known else ""))
    print(f"  {len(some) - len(ran)} are not run, by who has to go on and why:")
    table = collections.defaultdict(collections.Counter)
    for case in some:
        if case.key not in seen:
            state, _, why = waits[case.key].partition(": ")
            table[state][why or "-"] += 1
    for state, reasons in sorted(table.items(), key=lambda t: -t[1].total()):
        print(f"{reasons.total():5}  {state} ({OWNER.get(state, 'this runner')})")
        for why, n in reasons.most_common():
            print(f"      {n:5}  {why}")
    came_out = {c.key: ("wrong" if c.key in wrong else "right") if c.key in seen else waits[c.key] for c in some}
    if given.write:
        states.write(given.write, came_out)
    if given.against:
        states.against(given.against, came_out)
    if not given.only:
        reach([c for c in ran if c.key not in wrong], every, sum(c.key in own for c in ran))
    return 1 if fresh or gone or moved else 0


def reach(right, every, cut_out):
    """What the run tests, and what it cannot notice."""
    spec, reasons = index.clauses(index.rules()), index.table("none.txt")
    cites = lambda some: {a for rules in some for a in rules} & set(spec)
    all_cited = cites(case[2] for case in index.cases())
    steps_cited, shown = (cites(c.key.split(" | ")[1].partition(":")[0].split() for c in some) for some in (every, right))
    lines = sum(len(wanted) for c in right for _, wanted in c.steps)
    print(f"\nwhat was seen as it should be: {lines} lines and errors in {len(right)} cases. They cite {len(shown)} clauses of the spec.")
    print(f"  Cases with steps cite {len(steps_cited)}, all cases {len(all_cited)}, of {len(spec)}. What each should show was worked out by hand from the spec.")
    print("  clauses that no case cites (of these, none.txt says why):", end="")
    for chapter in sorted({a[0] for a in spec}):
        bare = [a for a in spec if a[0] == chapter and a not in all_cited]
        print(f" chapter {chapter}: {len(bare)} ({sum(a in reasons for a in bare)})", end=";" if chapter != max(spec)[0] else "\n")
    print("what this run cannot notice:")
    print(f"  - what stands beside a case in its file: {cut_out} cases ran without it")
    print(f"  - another platform than {sys.platform}, a release build, and the steps in another order than the written one")
    print("  - a clause that is cited and not tried: that a case tests what it cites is the word of who wrote it")


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    sys.exit(main())
