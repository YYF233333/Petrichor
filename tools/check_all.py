"""Runs all checks on one state of the sources, and says later whether a commit has passed them.

    python tools/check_all.py --godot EXE [--only STEP,...] [--against PREVIOUS_RUN [--fail-on-regression]]
    python tools/check_all.py --verify [COMMIT]

SCons uses the repository defaults. PETRICHOR_TEST_JOBS sets the number of independent
projects or compiler test processes per group (default 4). A compiler group running
alone defaults to up to 16 processes, one per available CPU.

A run writes to a folder of its own, build/check/<time>-<tree>: the log of each step, and at
the end result.json with the exit code of each. It counts only for the sources that it began
with: the tracked files are read into a git tree before and after, and a run during which they
changed is worth nothing, whatever its steps say.

A failed prerequisite (generation, Lake or SCons) stops the run with status 2.
By default a complete run with test failures and a partial run both return 1.
Check result.json before reusing artifacts for additional tests.

--against names a previous run folder. It lists changes even within steps that failed
both times. The complete difference goes to changes.txt. Added diagnostics may reflect
changes to the inputs too. No comparison can turn a failing step into a pass.

--fail-on-regression checks exit codes for --only or every current step. When the
same step failed twice it compares case states, diagnostic texts, editor differences
or compiler assertions. Other repeat failures need a passing baseline. Exit 3 means
a new failure or added observations, 2 an incomplete comparison and 0 no additions.
This leaves the actual results for --verify intact. Use matching tools and inputs
and current binaries on both sides. Even a moved line can change the observations.

--verify looks for a run on exactly the tree of COMMIT (HEAD without one) in which every step
below ended with 0. A step that is missing, that failed or that came later into this list is
named, and the exit code is 1. A push of the main line asks for it (skills/merge.md). In a linked
worktree the runs of the main one count too.

What it does not say: anything of another platform (CI has Linux and macOS), of a release
build, or of what a step itself skips. Each step prints that in its log.
"""

import argparse
import collections
import concurrent.futures
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tests/compiler"))
sys.path.insert(0, str(ROOT / "tests/exec"))
from project_jobs import JOBS

RUNS = ROOT / "build" / "check"
EXE = ".exe" if os.name == "nt" else ""
LIBRARY = {"win32": "petrichor_admit*.dll", "darwin": "*petrichor_admit*.dylib"}.get(sys.platform, "libpetrichor_admit*.so")

PY = [sys.executable]


def independent(*steps):
    return steps if JOBS > 1 else [steps]


GENERATORS = {
    "format": [*PY, "src/exec/format_gen.py"],
    "kinds": [*PY, "src/compiler/syntax/gen_lean_kinds.py"],
    "words": [*PY, "src/compiler/language_gen.py"],
    "rows": [*PY, "src/library/gen_library.py"],
}

# Stages, one after another. The steps of a stage run beside each other, those of an inner list in their order.
STAGES = [
    [*GENERATORS.items(), ["grey", [*PY, "-B", "tools/check_context.py"]], ["cpp", [*PY, "-B", "tools/check_cpp.py"]],
     ["tcb", [*PY, "-B", "tcb/run.py"]],
     ["tools", [*PY, "-B", "-m", "unittest", "discover", "-s", "tests/tools", "-v"]]],
    # corek-trace is no default target, and SCons builds it only where it has no cached fixtures.
    [["lake", ["lake", "build"]]],
    [["corek-trace", ["lake", "build", "corek-trace"]]],
    [["front-test", ["lean:front-test", "../build/front-samples"]], ["corek-test", ["lean:corek-test"]], ["coree-test", ["lean:coree-test"]],
     ["fit-test", ["lean:fit-test"]], ["modules", ["cd:lean", *PY, "../tools/check_lean_modules.py"]],
     *([name, [*PY, f"tests/front/{name}.py"]] for name in ("coverage", "diagnostics", "parts")),
     *([f"coree-{name}", [*PY, f"tests/core-e/{name}.py"]] for name in ("coverage", "alive", "catalogue")),
     ["scons", ["scons", "library", "case_reports", "compiler_tests"]]],
    [["generated", [*PY, "tests/core-e/generated.py", "thirdparty/godot-cpp/gdextension/extension_api-4-8.json", "build"]]],
    [["cold", [*PY, "tests/exec/cold.py", "GODOT"]]],
    [["compiler-tests", ["compiler-tests"]],
     [["texts", [*PY, "tests/front/texts.py"]], ["index", [*PY, "tests/cases/index.py"]], ["parsers", [*PY, "tests/cases/run.py", "--parser"]],
      ["grammars", [*PY, "tests/grammar/native.py"]],
      ["grammar-cases", [*PY, "tests/grammar/cases.py"]], ["meaning", [*PY, "tests/cases/meaning.py"]],
      ["cases", [*PY, "tests/cases/run.py"]],
      ["mutants", [*PY, "tests/cases/run.py", "--mutants", "5"]], ["pairs", [*PY, "tests/cases/run.py", "--pairs", "40"]], ["godot", [*PY, "tests/exec/run.py", "GODOT"]],
      ["functions", [*PY, "tests/cases/functions.py", "GODOT"]], ["gdscript", [*PY, "tests/cases/godot.py", "GODOT"]],
      ["scenes", [*PY, "tests/cases/scenes.py", "GODOT"]]],
     *independent(["editor", [*PY, "tests/editor/run.py", "GODOT"]], ["editor-real", [*PY, "tests/editor/run.py", "GODOT", "--reports"]],
                  ["project-load", [*PY, "tests/editor/run.py", "GODOT", "--build"]]),
     ["library", [*PY, "tests/library/run.py", "GODOT"]], ["source", [*PY, "tests/exec/source.py", "GODOT"]],
     *independent(["compile", [*PY, "tests/compile/run.py"]], ["project-lean", [*PY, "tests/exec/project_build.py", "lean"]],
      ["project-godot", [*PY, "tests/exec/project_build.py", "godot", "--exe", "GODOT"]],
      ["project-linked", [*PY, "tests/exec/project_build.py", "godot", "--exe", "GODOT", "--pressure"]],
      ["steps", [*PY, "tests/cases/steps.py", "GODOT"]])],
]


def steps_of(stages):
    for item in stages:
        if isinstance(item[0], str):
            yield item
        else:
            yield from steps_of(item)


STEPS = [name for name, _ in steps_of(STAGES)]
CASES = ("cases", "mutants", "pairs")
RECORD = "See grey/GREY-0007/README.md"
DETAILS = (*CASES, "steps", "texts", "editor-real", "compiler-tests")


def git(*args, stdin=None, **env):
    return subprocess.run(["git", "-C", str(ROOT), *args], input=stdin, capture_output=True, text=True, encoding="utf-8", check=True, env={**os.environ, **env}).stdout.strip()


def tree():
    """The tree of the tracked files as they are on the disk."""
    with tempfile.TemporaryDirectory() as folder:
        index = str(pathlib.Path(folder, "index"))
        git("update-index", "-z", "--index-info", stdin=git("ls-files", "--stage", "-z"), GIT_INDEX_FILE=index)
        git("add", "-u", ".", GIT_INDEX_FILE=index)
        return git("write-tree", GIT_INDEX_FILE=index)


def tool(name):
    if found := shutil.which(name):
        return [found]
    if name == "scons" and (script := pathlib.Path.home() / "scoop/apps/scons/current/scons.py").is_file():
        return [sys.executable, str(script)]
    if name == "lake":
        version = (ROOT / "lean/lean-toolchain").read_text(encoding="utf-8").strip().replace("/", "--").replace(":", "---")
        if (path := pathlib.Path.home() / f".elan/toolchains/{version}/bin/lake{EXE}").is_file():
            return [str(path)]
    raise SystemExit(f"{name} is not on the path")


def run(step, folder, godot, projects=None):
    name, command = step
    cwd, env = ROOT, dict(os.environ)
    command = [godot if part == "GODOT" else part for part in command]
    if command[0] == "cd:lean":
        cwd, command = ROOT / "lean", command[1:]
    elif command[0].startswith("lean:"):
        cwd, command = ROOT / "lean", [str(ROOT / "lean/.lake/build/bin" / (command[0][5:] + EXE)), *command[1:]]
    elif command[0] == "lake":
        cwd, command = ROOT / "lean", [*tool("lake"), *command[1:]]
    elif command[0] == "scons":
        env.pop("TMPDIR", None)
        command = [*tool("scons"), *command[1:]]
    elif command[0] == "compiler-tests":
        library = sorted((ROOT / "tests/exec/project/bin").glob(LIBRARY))
        env.update(PETRICHOR_LEAN_LIBRARY=str(library[0]) if library else "missing", PETRICHOR_FRONT_SAMPLES="build/front-samples",
                   PETRICHOR_FRONT_PROJECTS=projects)
        command = [str(ROOT / "tests/compiler/bin" / ("compiler_tests" + EXE)), *command[1:]]
    elif name in CASES:
        command += ["--full", "--write", str(folder / f"{name}.states")]
    elif name == "steps":
        command += ["--write", str(folder / "steps.states")]
    started = time.monotonic()
    with open(folder / f"{name}.log", "wb") as log:
        try:
            code = subprocess.run(command, cwd=cwd, env=env, stdout=log, stderr=subprocess.STDOUT).returncode
        except OSError as problem:
            log.write(str(problem).encode())
            code = -1
    print(f"{name}: {code} ({time.monotonic() - started:.2f} s)", flush=True)
    return name, code


def compiler_checks(folder, godot, jobs, inputs):
    groups = {
        "recovery": "*test_tree.cpp",
        "project": "*test_project.cpp",
        "front": "*test_front_run.cpp",
    }
    filters = {name: ["--source-file=" + pattern] for name, pattern in groups.items()}
    filters["rest"] = ["--source-file-exclude=" + ",".join(groups.values())]

    def part(name):
        return run(["compiler-" + name, ["compiler-tests", *filters[name]]], folder, godot, inputs)

    status = 0
    with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        with (folder / "compiler-tests.log").open("wb") as log:
            for name, code in pool.map(part, filters):
                log.write(f"== {name} (exit {code})\n".encode())
                log.write((folder / f"{name}.log").read_bytes())
                if code and status in (0, 1):
                    status = code
    return [("compiler-tests", status)]


def chain(item, folder, godot, alone):
    inputs = None
    if item[0][0] == "compiler-tests":
        from real_projects import compiler_projects
        try:
            inputs = compiler_projects()
        except (OSError, ValueError) as problem:
            (folder / "compiler-tests.log").write_text(f"{problem}\n", encoding="utf-8")
            print(f"compiler-tests: {problem}", flush=True)
            return [("compiler-tests", -1)]
        jobs = min(os.cpu_count() or 1, 16) if alone and "PETRICHOR_TEST_JOBS" not in os.environ else JOBS
        if jobs > 1:
            return compiler_checks(folder, godot, jobs, inputs)
    return [run(step, folder, godot, inputs) for step in item]


def marks(path):
    return [line for line in path.read_text(encoding="utf-8").splitlines() if line and not line.startswith("#")]


def observations(folder, name, note):
    """Keep multiplicities. A second report at the same place can itself be the regression."""
    path = folder / f"{name}.log"
    lines = path.read_text(encoding="utf-8", errors="replace").splitlines()
    if name in CASES:
        while lines and not lines[-1].endswith(" gaps"):
            lines.pop()  # What gaps.txt has otherwise.
        totals = re.fullmatch(r"all +(\d+) +(\d+) +(\d+) +(\d+) +(\d+)\n\d+ programs, \d+ without marks; (\d+) errors too much, (\d+) gaps", "\n".join(lines[-2:]))
        if not totals or any(line.startswith("the program ended in ") for line in lines):
            raise ValueError(f"{path}: incomplete run, check for a program that ended early")
        states = folder / f"{name}.states"
        lines = marks(states)
        counts = collections.Counter(line.partition(" | ")[0] for line in lines)
        kinds = ("found", "elsewhere", "missed", "hidden", "waiting", "too much", "gap")
        if counts != {kind: int(n) for kind, n in zip(kinds, totals.groups()) if n != "0"}:
            raise ValueError(f"{states}: counts disagree with {path}, rerun {name}")
        lines = [line for line in lines if not line.startswith("found | ")]
    elif name == "steps":
        # What the run cannot notice stands behind the totals.
        totals = re.findall(r"^(\d+) cases with steps in \d+ programs\n  (\d+) run, (\d+) give what they should, (\d+) do not\n"
                            r"  (\d+) are not run, (\d+) of them for a step that is not written yet\n"
                            r"  (\d+) processes of several cases end as they should not\n(?=(?s:.*)^what this run cannot notice:$)", "\n".join(lines), re.M)
        if len(totals) != 1:
            raise ValueError(f"{path}: incomplete run, no totals of the cases")
        every, ran, right, wrong, waiting, unwritten, ended = map(int, totals[0])
        states = folder / "steps.states"
        lines = marks(states)
        kinds = collections.Counter(line.partition(" | ")[0].partition(": ")[0] for line in lines)
        others = len(lines) - kinds["whole"] - kinds["whole, wrong"] - kinds["too much"]
        if ((kinds["whole"], kinds["whole, wrong"], kinds["a step that is not written yet"], kinds["too much"], others, len(lines) - ended)
                != (right, wrong, unwritten, ended, waiting, every) or ran != right + wrong):
            raise ValueError(f"{states}: counts disagree with {path}, rerun steps")
        # Like the exit code, this leaves out the steps that nobody has written.
        lines = [line for line in lines if not line.startswith(("whole | ", "a step that is not written yet: "))]
    elif name == "texts":
        if not lines or not re.fullmatch(r"\d+ texts of \d+ codes", lines[-1]):
            raise ValueError(f"{path}: missing text totals")
        reports = []
        for line in lines[:-1]:
            if line.startswith("no text for "):
                reports.extend("no text for " + code for code in line.removeprefix("no text for ").split(", "))
            elif not line.endswith(" internal errors in the programs for the diagnostic texts"):
                reports.append(line)
        lines = reports
    elif name == "editor-real":
        projects = {p.stem for p in (ROOT / "tests/front/real").glob("*.txt")}
        finished = {line.partition(":")[0] for line in lines if " resources compared," in line}
        exits = [line.partition(",")[0] for line in lines if ": exit " in line]
        recorded = {line.partition(":")[0] for line in exits}
        if missing := ((projects | {"random"}) - finished) | (projects - recorded):
            raise ValueError(f"{path}: missing project results for {', '.join(sorted(missing))}")
        if "random" not in recorded:
            note(f"{path}: no exit recorded for random, comparing its scene differences only")
        reports = [line for line in lines if ": only in the " in line or ": node: " in line or ": amiss: " in line]
        lines = reports + [line for line in exits if not line.endswith(": exit 0")]
    elif name == "compiler-tests":
        parts = sum(line.startswith("== compiler-") for line in lines) or 1
        if sum(line.startswith("[doctest] Status: ") for line in lines) != parts or any("test case CRASHED:" in line for line in lines):
            raise ValueError(f"{path}: incomplete compiler tests, check the doctest summaries")
        failures, header = [], []
        block = None
        for line in lines:
            if line.startswith("===="):
                header = []
                block = header
            elif ": ERROR:" in line or ": FATAL ERROR:" in line:
                block = [*header, line]
                failures.append(block)
            elif line.startswith(("== compiler-", "[doctest]")) or ": MESSAGE:" in line:
                block = None
                if line.startswith("== compiler-") and not line.endswith(("(exit 0)", "(exit 1)")):
                    failures.append([line])
            elif block is not None and line:
                block.append(line)
        lines = ["\n".join(block) for block in failures]
    return collections.Counter(lines)


def checked_marks(folder, name, *, executable=False):
    path = folder / f"{name}.states"
    if name not in (*CASES, "steps") or not path.is_file():
        return collections.Counter()
    skip = ("too much | ", "a step that is not written yet: ") if executable else ("too much | ",)
    return collections.Counter(line.partition(" | ")[2] for line in marks(path) if not line.startswith(skip))


Run = collections.namedtuple("Run", "folder tree steps")


def recorded(folder, result, scope):
    path = folder / "result.json"
    if not (isinstance(result, dict) and isinstance(result.get("steps"), dict) and isinstance(result.get("not run"), list)
            and isinstance(result.get("tree"), str) and result["tree"]):
        raise ValueError(f"{path}: missing or malformed run metadata, rerun with this version of check_all.py")
    if result["tree"] != result.get("tree at the end"):
        raise ValueError(f"{path}: sources changed or final tree missing, rerun on stable sources")
    if result.get("not in git") != []:
        raise ValueError(f"{path}: not in git: {result.get('not in git', 'unknown, rerun with this version of check_all.py')}")
    for name in scope or ():
        code = result["steps"].get(name)
        if type(code) is not int or name in result["not run"]:
            raise ValueError(f"{path}: {name} was not run or has no valid exit code, rerun this step")
        log = folder / f"{name}.log"
        if not log.is_file() or code == -1:
            raise ValueError(f"{log}: missing log or failed to start, rerun this step")
    return Run(folder, result["tree"], result["steps"])


def changes(before, after, scope):
    with (after.folder / "changes.txt").open("w", encoding="utf-8") as out:
        def note(line):
            print(line)
            print(line, file=out)

        note(f"Comparing {before.folder} ({before.tree}) to {after.folder} ({after.tree})")
        if scope:
            note("Comparing exit codes for " + ", ".join(scope))
        additions = incomplete = False
        for name in scope or STEPS:
            old_code, code = before.steps.get(name), after.steps.get(name)
            if old_code != code:
                note(f"{name}: {before.steps.get(name, 'not run')} -> {after.steps.get(name, 'not run')}")
                additions |= bool(code)
            if old_code is None or code is None:
                continue
            dropped = checked_marks(before.folder, name) - checked_marks(after.folder, name)
            if name == "steps":
                dropped |= checked_marks(before.folder, name, executable=True) - checked_marks(after.folder, name, executable=True)
            if scope and not (old_code and code) and not dropped:
                continue
            if name not in DETAILS:
                if scope:
                    note(f"{name}: only exit codes are comparable, use a passing baseline for this step")
                    incomplete = True
                continue
            try:
                old, new = (observations(before.folder, name, note), observations(after.folder, name, note)) if (old_code and code) else (collections.Counter(), collections.Counter())
            except (ValueError, OSError) as error:
                note(f"{name}: no comparison, {error}")
                incomplete = True
                continue
            if scope and old_code and code and (not old or not new):
                note(f"{name}: step failed without identifiable diagnostics, check both logs")
                incomplete = True
            if (scope and name == "texts" and "+++ these texts" not in old.keys() & new.keys()
                    and any(line.startswith("tests/front/texts.txt does not have") for line in old.keys() & new.keys())):
                note("texts: missing text differences in a failed run, review tests/front/texts.txt")
                incomplete = True
            added, gone = new - old, old - new
            for mark, count in dropped.items():
                added[f"dropped | {mark}"] += count
            additions |= bool(added)
            note(f"{name}: {sum(added.values())} added, {sum(gone.values())} removed")
            for sign, items in (("+", added), ("-", gone)):
                for line in sorted(items.elements()):
                    print(sign, line.replace("\n", f"\n{sign} "), file=out)
        if scope:
            if additions:
                note("Added failures or observations. Check changes.txt and the inputs.")
            if incomplete:
                note("Comparison incomplete. See the steps above.")
                return 2
            if not additions:
                note("No additions in the selected steps. Existing failures still count for --verify.")
            return 3 if additions else 0


def check(godot, only, previous=None, fail_on_regression=False):
    scope = [name for name in STEPS if not only or name in only] if fail_on_regression else None
    old = None
    if previous:
        try:
            old = recorded(previous, json.loads((previous / "result.json").read_text(encoding="utf-8")), scope)
        except (ValueError, OSError) as error:
            print(f"Cannot compare against {previous}: {error}")
            if fail_on_regression:
                return 2
    before, head = tree(), git("rev-parse", "HEAD")
    folder = RUNS / f"{time.strftime('%Y%m%d-%H%M%S', time.gmtime())}-{before[:10]}"
    folder.mkdir(parents=True)
    (ROOT / "build/front-samples").mkdir(parents=True, exist_ok=True)
    print(f"{folder.relative_to(ROOT).as_posix()}: tree {before[:10]}, on {head[:10]}", flush=True)
    codes = {}
    blocked = False
    for stage in STAGES:
        chosen = [[step for step in ([item] if isinstance(item[0], str) else item) if not only or step[0] in only] for item in stage]
        chosen = [item for item in chosen if item]
        with concurrent.futures.ThreadPoolExecutor(len(stage)) as threads:
            for done in threads.map(lambda item: chain(item, folder, godot, len(chosen) == 1), chosen):
                codes.update(done)
        blocked = any(codes.get(name) for name in (*GENERATORS, "lake", "corek-trace", "scons", "generated"))
        if blocked:
            break
    after = tree()
    # A new file that nobody has added is on this disk and in no commit.
    strangers = git("ls-files", "--others", "--exclude-standard", "--", "src", "lean", "tests", "tools", "docs", "grey", "skills", ".github").split("\n")
    result = {"tree": before, "tree at the end": after, "head": head, "finished_ns": time.time_ns(),
              "not in git": [name for name in strangers if name], "steps": codes, "not run": [name for name in STEPS if name not in codes]}
    unfinished = folder / "result.part"
    unfinished.write_text(json.dumps(result, indent=1), encoding="utf-8")
    unfinished.replace(folder / "result.json")
    print("failed:", ", ".join(name for name, code in codes.items() if code) or "none")
    print("not run:", ", ".join(result["not run"]) or "none")
    if after != before:
        print("worth nothing: these changed while it ran:", git("diff", "--name-only", before, after).replace("\n", ", "))
    if blocked and fail_on_regression:
        print("Cannot compare because a prerequisite failed. Check the failed steps above.")
        return 2
    if old:
        try:
            status = changes(old, recorded(folder, result, scope), scope)
        except (ValueError, OSError) as error:
            print(f"Cannot compare {folder}: {error}")
            status = 2
        if fail_on_regression:
            return status
    return 2 if blocked else int(bool(problems(result, before)))


def problems(result, wanted):
    """Why a run does not show that the tree passes: nothing, if it does."""
    found = [] if result["tree"] == result["tree at the end"] == wanted else ["the sources changed while it ran"]
    found += [f"not in git: {name}" for name in result.get("not in git", ["unknown, the result is of an older form"])]
    codes = result["steps"]
    return found + [f"{name} was not run" for name in STEPS if name not in codes] + [f"{name} failed" for name in STEPS if codes.get(name)]


def evidence():
    """The folders of runs of this checkout and, for a linked worktree, of the main one."""
    common = pathlib.Path(git("rev-parse", "--path-format=absolute", "--git-common-dir"))
    return [RUNS, common.parent / "build/check"] if common.name == ".git" and common.parent != ROOT else [RUNS]


def verify(commit):
    wanted = git("rev-parse", f"{commit}^{{tree}}")
    runs = []
    for path in (path for folder in evidence() for path in folder.glob("*/result.json")):
        result = json.loads(path.read_text(encoding="utf-8"))
        if result["tree"] == wanted:
            finished = result["finished_ns"] if "finished_ns" in result else path.stat().st_mtime_ns
            runs.append((finished, path.parent.name, problems(result, wanted)))
    if not runs:
        print(f"{commit}: no run of tools/check_all.py on its tree {wanted[:10]}\n{RECORD}")
        return 1
    # A run of some steps takes nothing back that a full one has shown, unless one of them failed.
    decisive = [run for run in runs if not run[2] or any(why.endswith(" failed") for why in run[2])]
    _, name, wrong = max(decisive or runs)
    print(f"{commit}: {name}: " + ("; ".join(wrong) or "all steps passed") + (f"\n{RECORD}" if wrong else ""))
    return 1 if wrong else 0


def main():
    options = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    options.add_argument("--godot")
    options.add_argument("--against", type=pathlib.Path, help="compare diagnostics with a previous run folder")
    options.add_argument("--fail-on-regression", action="store_true", help="use the comparison exit status with --against")
    options.add_argument("--only", help="names of steps with commas; such a run never counts as a pass")
    options.add_argument("--verify", nargs="?", const="HEAD", metavar="COMMIT")
    given = options.parse_args()
    if given.fail_on_regression and (not given.against or given.verify):
        options.error("--fail-on-regression requires --against and cannot be combined with --verify")
    if given.verify:
        return verify(given.verify)
    if not given.godot:
        options.error("--godot EXE, the engine that the tests run in")
    if given.against and not (given.against / "result.json").is_file():
        options.error("--against needs a run folder with result.json")
    only = set(given.only.split(",")) if given.only else set()
    if unknown := only - set(STEPS):
        options.error(f"no such step: {', '.join(sorted(unknown))}; there are {', '.join(STEPS)}")
    return check(given.godot, only, given.against, given.fail_on_regression)


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    sys.exit(main())
