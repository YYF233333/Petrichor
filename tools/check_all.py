"""Runs all checks on one state of the sources, and says later whether a commit has passed them.

    python tools/check_all.py --godot EXE [--only STEP,...] [--against PREVIOUS_RUN]
    python tools/check_all.py --verify [COMMIT]

SCons uses the repository defaults. PETRICHOR_TEST_JOBS sets the number of independent
projects or compiler test processes per group (default 4). A compiler group running
alone defaults to up to 16 processes, one per available CPU.

A run writes to a folder of its own, build/check/<time>-<tree>: the log of each step, and at
the end result.json with the exit code of each. It counts only for the sources that it began
with: the tracked files are read into a git tree before and after, and a run during which they
changed is worth nothing, whatever its steps say.

A failed prerequisite (generation, Lake or SCons) stops the run with status 2.
A complete run with test failures returns 1. Partial runs also return 1.
Check result.json before reusing artifacts for additional tests.

--against names a previous run folder. It lists changes even within steps that failed
both times. The complete difference goes to changes.txt. Added diagnostics may reflect
changes to the inputs too. No comparison can turn a failing step into a pass.

--verify looks for a run on exactly the tree of COMMIT (HEAD without one) in which every step
below ended with 0. A step that is missing, that failed or that came later into this list is
named, and the exit code is 1. A push of the main line asks for it (skills/merge.md).

What it does not say: anything of another platform (CI has Linux and macOS), of a release
build, or of what a step itself skips. Each step prints that in its log.
"""

import argparse
import collections
import concurrent.futures
import json
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tests/exec"))
from project_jobs import JOBS

RUNS = ROOT / "build" / "check"
EXE = ".exe" if os.name == "nt" else ""
INPUTS = "tests/compiler/syntax-inputs"
PROJECTS = ";".join(f"{INPUTS}/{name}" + (f"={original}" if original else "") for name, original in (
    ("deck", "thirdparty/deck_builder_tutorial"), ("fps", "thirdparty/starter-kit-fps"), ("ring", "thirdparty/ring"), ("project", "")))
LIBRARY = {"win32": "petrichor_admit*.dll", "darwin": "*petrichor_admit*.dylib"}.get(sys.platform, "libpetrichor_admit*.so")

PY = [sys.executable]


def independent(*steps):
    return steps if JOBS > 1 else [steps]


FORMAT = [*PY, "src/exec/format_gen.py"]
# Stages, one after another. The steps of a stage run beside each other, those of an inner list in their order.
STAGES = [
    [["format", FORMAT], ["kinds", [*PY, "src/compiler/syntax/gen_lean_kinds.py"]], ["words", [*PY, "src/compiler/language_gen.py"]], ["rows", [*PY, "src/library/gen_library.py"]],
     ["grey", [*PY, "-B", "tools/check_context.py"]], ["tools", [*PY, "-B", "-m", "unittest", "discover", "-s", "tests/tools", "-v"]]],
    # corek-trace is no default target, and SCons builds it only where it has no cached fixtures.
    [["lake", ["lake", "build"]]],
    [["corek-trace", ["lake", "build", "corek-trace"]]],
    [["front-test", ["lean:front-test", "../build/front-samples"]], ["corek-test", ["lean:corek-test"]], ["coree-test", ["lean:coree-test"]],
     ["fit-test", ["lean:fit-test"]], ["decl-test", ["lean:decl-test"]], ["modules", ["cd:lean", *PY, "../tools/check_lean_modules.py"]],
     *([name, [*PY, f"tests/front/{name}.py"]] for name in ("coverage", "diagnostics", "parts")),
     *([f"coree-{name}", [*PY, f"tests/core-e/{name}.py"]] for name in ("coverage", "alive")),
     ["scons", ["scons", "library", "case_reports", "compiler_tests"]]],
    [["generated", [*PY, "tests/core-e/generated.py", "thirdparty/godot-cpp/gdextension/extension_api-4-8.json", "build"]],
     ["cold", [*PY, "tests/exec/cold.py", "GODOT"]]],
    [[["compiler-tests", ["compiler-tests"]], ["syntax-check", ["lean:syntax-check", "../build/syntax-bytes"]], ["front-check", ["lean:front-check", "../build/front-facts"]]],
     [["texts", [*PY, "tests/front/texts.py"]], ["index", [*PY, "tests/cases/index.py"]], ["cases", [*PY, "tests/cases/run.py"]],
      ["mutants", [*PY, "tests/cases/run.py", "--mutants", "5"]], ["pairs", [*PY, "tests/cases/run.py", "--pairs", "40"]], ["godot", [*PY, "tests/exec/run.py", "GODOT"]]],
     *independent(["editor", [*PY, "tests/editor/run.py", "GODOT"]], ["editor-real", [*PY, "tests/editor/run.py", "GODOT", "--reports"]],
                  ["project-load", [*PY, "tests/editor/run.py", "GODOT", "--build", "--without-dialogue"]]),
     ["library", [*PY, "tests/library/run.py", "GODOT"]], ["source", [*PY, "tests/exec/source.py", "GODOT"]],
     *independent(["compile", [*PY, "tests/compile/run.py"]], ["project-lean", [*PY, "tests/exec/project_build.py", "lean"]],
      ["project-godot", [*PY, "tests/exec/project_build.py", "godot", "--exe", "GODOT"]],
      ["project-linked", [*PY, "tests/exec/project_build.py", "godot", "--exe", "GODOT", "--pressure"]])],
]


def steps_of(stages):
    for item in stages:
        if isinstance(item[0], str):
            yield item
        else:
            yield from steps_of(item)


STEPS = [name for name, _ in steps_of(STAGES)]
CASES = ("cases", "mutants", "pairs")


def git(*args, **env):
    return subprocess.run(["git", "-C", str(ROOT), *args], capture_output=True, text=True, encoding="utf-8", check=True, env={**os.environ, **env}).stdout.strip()


def tree():
    """The tree of the tracked files as they are on the disk."""
    with tempfile.TemporaryDirectory() as folder:
        index = str(pathlib.Path(folder, "index"))
        git("read-tree", "HEAD", GIT_INDEX_FILE=index)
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


def run(step, folder, godot):
    name, command = step
    cwd, env = ROOT, dict(os.environ)
    command = [godot if part == "GODOT" else part for part in command]
    if command[0] == "cd:lean":
        cwd, command = ROOT / "lean", command[1:]
    elif command[0].startswith("lean:"):
        if name == "front-check":
            env["LEAN_NUM_THREADS"] = str(JOBS)
        cwd, command = ROOT / "lean", [str(ROOT / "lean/.lake/build/bin" / (command[0][5:] + EXE)), *command[1:]]
    elif command[0] == "lake":
        cwd, command = ROOT / "lean", [*tool("lake"), *command[1:]]
    elif command[0] == "scons":
        env.pop("TMPDIR", None)
        command = [*tool("scons"), *command[1:]]
    elif command[0] == "compiler-tests":
        library = sorted((ROOT / "tests/exec/project/bin").glob(LIBRARY))
        env.update(PETRICHOR_SYNTAX_BYTES="build/syntax-bytes", PETRICHOR_LEAN_LIBRARY=str(library[0]) if library else "missing", PETRICHOR_FRONT_SAMPLES="build/front-samples",
                   PETRICHOR_FRONT_FACTS="build/front-facts", PETRICHOR_FRONT_PROJECTS=PROJECTS)
        command = [str(ROOT / "tests/compiler/bin" / ("compiler_tests" + EXE)), *command[1:]]
    elif name in CASES:
        command += ["--full", "--write", str(folder / f"{name}.states")]
    started = time.monotonic()
    with open(folder / f"{name}.log", "wb") as log:
        try:
            code = subprocess.run(command, cwd=cwd, env=env, stdout=log, stderr=subprocess.STDOUT).returncode
        except OSError as problem:
            log.write(str(problem).encode())
            code = -1
    print(f"{name}: {code} ({time.monotonic() - started:.2f} s)", flush=True)
    return name, code


def compiler_checks(steps, folder, godot, jobs):
    # Each capture has one writer. Start its Lean reader as soon as that process exits.
    groups = {
        "front-check": "*test_facts.cpp",
        "syntax-check": "*test_tree_wire.cpp",
        "state": "*test_state.cpp",
        "recovery": "*test_tree.cpp",
        "project": "*test_project.cpp",
        "front": "*test_front_run.cpp",
        "solver": "*test_solver.cpp",
    }
    filters = {name: ["--source-file=" + pattern] for name, pattern in groups.items()}
    filters["rest"] = ["--source-file-exclude=" + ",".join(groups.values())]
    filters["front-check"].append("--test-suite-exclude=table-reuse")
    filters["table-reuse"] = ["--test-suite=table-reuse"]
    # Keep the whole edit history of each project on one solver.
    filters["state"].append("--test-suite-exclude=edit-reports")
    projects = ("project", "deck", "breakout")
    for name in projects:
        filters["edits-" + name] = ["--test-suite=edit-reports", "--subcase=*/" + name]
    filters["edits-rest"] = ["--test-suite=edit-reports", "--subcase-exclude=" + ",".join("*/" + name for name in projects)]

    def part(name):
        producer = ["compiler-" + name, ["compiler-tests", *filters[name]]]
        result = run(producer, folder, godot)
        readers = [run(step, folder, godot) for step in steps if step[0] == name]
        return result, readers

    codes = {"compiler-tests": 0}
    with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        with (folder / "compiler-tests.log").open("wb") as log:
            for (name, code), readers in pool.map(part, filters):
                log.write(f"== {name} (exit {code})\n".encode())
                log.write((folder / f"{name}.log").read_bytes())
                if code and codes["compiler-tests"] in (0, 1):
                    codes["compiler-tests"] = code
                codes.update(readers)
    return codes.items()


def chain(item, folder, godot, alone):
    if item[0][0] == "compiler-tests":
        (ROOT / "build/syntax-bytes").unlink(missing_ok=True)
        shutil.rmtree(ROOT / "build/front-facts")
        jobs = min(os.cpu_count() or 1, 16) if alone and "PETRICHOR_TEST_JOBS" not in os.environ else JOBS
        if jobs > 1:
            return compiler_checks(item[1:], folder, godot, jobs)
    return [run(step, folder, godot) for step in item]


def observations(folder, name):
    """Keep multiplicities. A second report at the same place can itself be the regression."""
    path = folder / (name + (".states" if name in CASES else ".log"))
    if not path.is_file():
        return None
    lines = path.read_text(encoding="utf-8", errors="replace").splitlines()
    if name in CASES:
        return collections.Counter(line for line in lines if not line.startswith(("found | ", "#")))
    if name == "editor-real":
        lines = [line for line in lines if ": only in the " in line or ": exit " in line]
    elif name == "compiler-tests":
        # Keep a failure with its project and captured item, even if another one fails the same assertion.
        failures = []
        in_failure = False
        for line in lines:
            if ": ERROR:" in line or ": FATAL ERROR:" in line:
                failures.append(line)
                in_failure = True
            elif line.startswith("====") or ": MESSAGE:" in line:
                in_failure = False
            elif in_failure and line.startswith(("  values:", "  logged:", "          of :=")):
                failures[-1] += " " + line.strip()
        lines = failures
    return collections.Counter(lines)


def changes(previous, folder, result):
    before = json.loads((previous / "result.json").read_text(encoding="utf-8"))
    if any(r["tree"] != r["tree at the end"] or r.get("not in git") for r in (before, result)):
        print("Cannot compare runs with changing or untracked sources.")
        return
    with (folder / "changes.txt").open("w", encoding="utf-8") as out:
        def note(line):
            print(line)
            print(line, file=out)

        note(f"Comparing {previous} ({before['tree']}) to {folder} ({result['tree']})")
        for name in STEPS:
            old_code, code = before["steps"].get(name), result["steps"].get(name)
            if old_code != code:
                note(f"{name}: {before['steps'].get(name, 'not run')} -> {result['steps'].get(name, 'not run')}")
            if name not in (*CASES, "texts", "editor-real", "compiler-tests") or old_code is None or code is None:
                continue
            old, new = observations(previous, name), observations(folder, name)
            if old is None or new is None:
                note(f"{name}: no comparison, missing results")
                continue
            added, gone = new - old, old - new
            note(f"{name}: {sum(added.values())} added, {sum(gone.values())} removed")
            for sign, items in (("+", added), ("-", gone)):
                for line in sorted(items.elements()):
                    print(sign, line, file=out)


def check(godot, only, previous=None):
    before, head = tree(), git("rev-parse", "HEAD")
    folder = RUNS / f"{time.strftime('%m%d-%H%M%S')}-{before[:10]}"
    folder.mkdir(parents=True)
    for name in ("front-samples", "front-facts"):
        (ROOT / "build" / name).mkdir(parents=True, exist_ok=True)
    print(f"{folder.relative_to(ROOT).as_posix()}: tree {before[:10]}, on {head[:10]}", flush=True)
    codes = {}
    blocked = False
    for stage in STAGES:
        chosen = [[step for step in ([item] if isinstance(item[0], str) else item) if not only or step[0] in only] for item in stage]
        chosen = [item for item in chosen if item]
        with concurrent.futures.ThreadPoolExecutor(len(stage)) as threads:
            for done in threads.map(lambda item: chain(item, folder, godot, len(chosen) == 1), chosen):
                codes.update(done)
        blocked = any(codes.get(name) for name in ("format", "kinds", "words", "rows", "lake", "corek-trace", "scons"))
        if blocked:
            break
    after = tree()
    # A new file that nobody has added is on this disk and in no commit.
    strangers = git("ls-files", "--others", "--exclude-standard", "--", "src", "lean", "tests", "tools", "docs", "grey", "skills", ".github").split("\n")
    result = {"tree": before, "tree at the end": after, "head": head, "not in git": [name for name in strangers if name], "steps": codes, "not run": [name for name in STEPS if name not in codes]}
    unfinished = folder / "result.part"
    unfinished.write_text(json.dumps(result, indent=1), encoding="utf-8")
    unfinished.replace(folder / "result.json")
    print("failed:", ", ".join(name for name, code in codes.items() if code) or "none")
    print("not run:", ", ".join(result["not run"]) or "none")
    if after != before:
        print("worth nothing: these changed while it ran:", git("diff", "--name-only", before, after).replace("\n", ", "))
    if previous:
        changes(previous, folder, result)
    if blocked:
        return 2
    return int(bool(problems(result, before)))


def problems(result, wanted):
    """Why a run does not show that the tree passes: nothing, if it does."""
    found = [] if result["tree"] == result["tree at the end"] == wanted else ["the sources changed while it ran"]
    found += [f"not in git: {name}" for name in result.get("not in git", ["unknown, the result is of an older form"])]
    codes = result["steps"]
    return found + [f"{name} was not run" for name in STEPS if name not in codes] + [f"{name} failed" for name in STEPS if codes.get(name)]


def verify(commit):
    wanted = git("rev-parse", f"{commit}^{{tree}}")
    runs = []
    for path in sorted(RUNS.glob("*/result.json")):
        result = json.loads(path.read_text(encoding="utf-8"))
        if result["tree"] == wanted:
            runs.append((path.parent.name, problems(result, wanted)))
    if not runs:
        print(f"{commit}: no run of tools/check_all.py on its tree {wanted[:10]}")
        return 1
    # A run of some steps takes nothing back that a full one has shown, unless one of them failed.
    name, wrong = ([run for run in runs if not run[1] or any(why.endswith(" failed") for why in run[1])] or runs)[-1]
    print(f"{commit}: {name}: " + ("; ".join(wrong) or "all steps passed"))
    return 1 if wrong else 0


def main():
    options = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    options.add_argument("--godot")
    options.add_argument("--against", type=pathlib.Path, help="compare diagnostics with a previous run folder")
    options.add_argument("--only", help="names of steps with commas; such a run never counts as a pass")
    options.add_argument("--verify", nargs="?", const="HEAD", metavar="COMMIT")
    given = options.parse_args()
    if given.verify:
        return verify(given.verify)
    if not given.godot:
        options.error("--godot EXE, the engine that the tests run in")
    if given.against and not (given.against / "result.json").is_file():
        options.error("--against needs a run folder with result.json")
    only = set(given.only.split(",")) if given.only else set()
    if unknown := only - set(STEPS):
        options.error(f"no such step: {', '.join(sorted(unknown))}; there are {', '.join(STEPS)}")
    return check(given.godot, only, given.against)


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    sys.exit(main())
