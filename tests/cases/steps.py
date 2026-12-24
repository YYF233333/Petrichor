"""Run whole, compiled programs of the spec cases in Godot.

    python tests/cases/steps.py ARTIFACTS [GODOT] [--only TEXT] [--write FILE] [--against FILE]

ARTIFACTS is the directory of projects for this revision. Each project has its
admitted files at PROJECT/PATH.petk and source spans at PROJECT/PATH.pet.places.
A span gives the step, the first byte and the byte just past it.

Each step has to give the prints and ProgramErrors in the order and at the
places written in the case. Dropping the last reference must leave no object
but nodes, which the program frees itself. The host in steps/main.gd also
reports errors that Godot itself issues. An absent program is a missing run.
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
import tempfile
import time

import index
import run
import states

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
GODOT = "C:/godot-official/4.8-stable/Godot_v4.8-stable_win64.exe"
SECONDS = 30  # So long may a case last.
ENDS = 40  # So often may Godot end early before the run gives up.
ERROR = re.compile(r"ProgramError: (\w+)(?: at (\S+))? \(.*?\)(?:: .*)?")
SHOWN = 40
OWNER = {"no program": "the compiler", "not loaded": "the run time"}

# `program` is the project of run.cases() and `path` its file with the steps. `steps` are
# (step, what is to be seen), the first for `new`.
Case = collections.namedtuple("Case", "key program path source line steps")


def cases(projects):
    found = []
    for whole in index.cases():
        path, line, _, _, lines, program = whole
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
            found.append(Case(index.name_of(whole), name, own, source, line, steps))
    return found


def written(value):
    return json.dumps(value, ensure_ascii=False)


def play(some, godot, work):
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
        (work / "cases.gd").write_text("\n".join([*lines, "\t]"]) + "\n", encoding="utf-8", newline="\n")
        out = work / "seen.txt"
        out.write_bytes(b"")
        why = watch([godot, "--headless", "--path", work, "--script", "res://main.gd"], out, work)
        begun = None
        for line in out.read_text(encoding="utf-8").splitlines():
            said = json.loads(line)
            begun = said.get("begin", begun)
            if "case" in said:
                seen[said["case"]] = said
        if begun is None:
            sys.exit(f"Godot begins no case: {why}\n{(work / 'godot.txt').read_text(encoding='utf-8', errors='replace')[-2000:]}")
        if begun not in seen:
            seen[begun] = {"ended": why}
        left = [case for case in left if case.key not in seen]
    return seen


def watch(command, out, work):
    """Runs Godot until it ends, or no case has ended for SECONDS."""
    flags = subprocess.BELOW_NORMAL_PRIORITY_CLASS if sys.platform == "win32" else 0
    with (work / "godot.txt").open("wb") as log:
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

    def __init__(self, project, path, work):
        self.bytes = next(f.bytes for f in project.files if f.path == path)
        places = work / "p" / project.name / f"{path}.places"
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
    if not said:
        return "the script produced no diagnostic"
    said = said[0][1].replace("subset/pending in : ", "")
    said = re.sub(r"^res://\S+ does not load: ", "", said).replace("Σ: ", "")
    said = re.sub(r"(script|class)\.[\w.]+", "C", said)
    # A line of a row stands before what is wrong with it, or it is the row itself.
    said = re.sub(r"^(storage|request|prim) .*?: (?=the run time|C |Array|Dictionary)", "", said)
    return re.sub(r"\d+", "N", said)[:150]


def attempt(some, given, seen, work):
    """Runs the cases that can run and puts what they show into seen. Gives why the others do not: key -> reason."""
    waits, ready = {}, []
    for case in some:
        step = next((s for s, _ in case.steps if not re.match(r"new|frame|call ", s)), None)
        if step:
            waits[case.key] = f"a step that is not written yet: {step}"
        elif not (work / "p" / case.program / f"{case.path}k").is_file():
            waits[case.key] = f"no program: {case.program}/{case.path}k"
        elif not (work / "p" / case.program / f"{case.path}.places").is_file():
            waits[case.key] = f"no source positions: {case.program}/{case.path}.places"
        else:
            ready.append(case)
    shown = play(ready, os.path.abspath(given.godot), work)
    for case in ready:
        said = shown.get(case.key)
        if said is None:
            waits[case.key] = f"Godot ended {ENDS} times before"
        elif "not loaded" in said:
            waits[case.key] = "not loaded: " + reason(said["not loaded"])
        else:
            seen[case.key] = said
    return waits


def check(given, work):
    run.index = index
    projects = {p.name: p for p in run.cases()}
    every = cases(projects)
    some = [c for c in every if not given.only or given.only in c.program]
    if not some:
        sys.exit("no cases with steps matched")
    shutil.copytree(HERE / "steps", work, dirs_exist_ok=True)
    for project in {c.program for c in some}:
        compiled = given.artifacts / project
        if compiled.is_dir():
            shutil.copytree(compiled, work / "p" / project)
    shutil.copytree(ROOT / "tests" / "exec" / "project" / "bin", work / "bin", ignore=lambda _, names: [n for n in names if not n.endswith((".dll", ".so", ".dylib"))])
    (work / ".godot").mkdir()
    (work / ".godot" / "extension_list.cfg").write_text("res://petrichor.gdextension\n", encoding="utf-8", newline="\n")
    seen = {}
    waits = attempt(some, given, seen, work)
    ran, wrong, engine = [c for c in some if c.key in seen], {}, collections.defaultdict(list)
    for case in ran:
        shown = seen[case.key]
        if found := judge(case, shown, Source(projects[case.program], case.path, work)):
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

    came_out = {c.key: ("whole, wrong" if c.key in wrong else "whole") if c.key in seen else waits[c.key] for c in some}
    for case in [c for c in ran if c.key in wrong][:SHOWN]:
        print(f"\nwrong: {case.source}:{case.line} {case.key}", *wrong[case.key], sep="\n")
    print(f"\n{len(some)} cases with steps in {len({c.program for c in some})} programs")
    print(f"  {len(ran)} run, {len(ran) - len(wrong)} give what they should, {len(wrong)} do not")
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
    if given.write:
        states.write(given.write, came_out)
    if given.against:
        states.against(given.against, came_out)
    if not given.only:
        reach([c for c in ran if c.key not in wrong], every)
    return int(bool(wrong or waits))


def reach(right, every):
    """What the run tests, and what it cannot notice."""
    spec, reasons = index.clauses(index.rules()), index.table("none.txt")
    cites = lambda some: {a for rules in some for a in rules} & set(spec)
    all_cited = cites(case[2] for case in index.cases())
    steps_cited, shown = (cites(c.key.split(" | ")[1].partition(":")[0].split() for c in some) for some in (every, right))
    lines = sum(len(wanted) for c in right for _, wanted in c.steps)
    known = states.read(HERE / "seen.txt")
    print(f"\nwhat was seen as it should be: {lines} lines and errors in {len(right)} cases. They cite {len(shown)} clauses of the spec.")
    print(f"  Cases with steps cite {len(steps_cited)}, all cases {len(all_cited)}, of {len(spec)}. What each should show was worked out by hand from the spec.")
    print(f"  In {sum(c.key in known for c in right)} of them the author knew what the program gives (seen.txt), so they show that a repair holds and no second reading of the spec.")
    print("  clauses that no case cites (of these, none.txt says why):", end="")
    for chapter in sorted({a[0] for a in spec}):
        bare = [a for a in spec if a[0] == chapter and a not in all_cited]
        print(f" chapter {chapter}: {len(bare)} ({sum(a in reasons for a in bare)})", end=";" if chapter != max(spec)[0] else "\n")
    print("what this run cannot notice:")
    print(f"  - another platform than {sys.platform}, a release build, and the steps in another order than the written one")
    print("  - a clause that is cited and not tried: that a case tests what it cites is the word of who wrote it")


def main():
    options = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    options.add_argument("artifacts", type=pathlib.Path)
    options.add_argument("godot", nargs="?", default=GODOT)
    options.add_argument("--only")
    options.add_argument("--write", type=pathlib.Path)
    options.add_argument("--against", type=pathlib.Path)
    given = options.parse_args()
    if not given.artifacts.is_dir():
        options.error("give the directory of compiled case projects")
    with tempfile.TemporaryDirectory(dir=ROOT / "build") as folder:
        return check(given, pathlib.Path(folder))


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    sys.exit(main())
