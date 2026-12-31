"""Run whole, compiled programs of the spec cases in Godot.

    python tests/cases/steps.py [GODOT] [--only TEXT] [--apart] [--write FILE] [--against FILE] [--accept]

Godot's editor builds the programs, as `--build-solutions` does for any project, with the
libraries that `scons library` makes. Those of one file go into a few projects together. One with
a class_name has a project of its own, as others may have a class of that name, and so has each
program of several files. --apart gives every program its own, which must not change a result.

The cases of a project share a process, in which each loads the .petk of its program by itself. A
program that runs only with the other parts of its project, or that has several files, is a script
of the project, with a process for each case.

Each step has to give the prints and ProgramErrors in the order of the case. An error has to name
the file and the line of the piece that the case has for it. Any other error is wrong unless ENGINE
has it. Three frames after the last reference is gone, no object may be left, nor a layer of a
value that contains itself unless LAYERS has it. What the program prints later than that is wrong
unless KEPT has it. Godot has to end with 0 and without a report.

A case whose program needs something that the compiler does not support is counted in gaps.txt,
which --accept writes. Another number than it has there fails the run.

PETRICHOR_TEST_JOBS sets how many Godots run at once (default 4).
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
import threading
import time

import index
import run
import states

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.append(str(ROOT / "tests" / "exec"))  # Behind this folder, as both have a run.py.
from artifact import read_artifact
from project_jobs import FLAGS, GODOT, JOBS, own_settings, without_console

SECONDS = 30  # So long may a case last.
BUILD_SECONDS = 600
ENDS = 40  # So often may Godot end early before the run gives up.
SHOWN = 40
OWNER = {"no program": "the compiler", "not loaded": "the run time"}
OVER = "=== the cases are over"
PART = "runs only with the other parts"  # src/exec/domain.cpp
UNWRITTEN = "a step that is not written yet"
# Errors that the engine reports where a case makes it do so: (case, text) -> why.
ENGINE = {
    ("ch6/shared.pet | a bare signal answers with a code where a typed one fails",
     "Signal 'told' is already connected to given callable '<Petrichor function>' in that object."):
        "the second connect reports the duplicate and returns ERR_INVALID_PARAMETER (6b1d992 core/object/object.cpp:1630)",
    **{(f"ch6/rpc.pet | {case}", "RPC 'elsewhere' on yourself is not allowed by selected mode."):
       "both forms of rpc_id target peer 1 here, and elsewhere does not allow a local call"
       for case in ("a remote call answers whether it was sent, and runs here only if the method says so",
                    "the call through the name of the method does the same, also behind an object and as a plain Callable")},
    ("ch6/engine.pet | what the engine promises and does not give is an error", 'Parameter "data.tree" is null.'):
        "`get_tree` of a node outside the tree reports this and gives null",
    **{("ch6/engine.pet | what cannot be loaded is `None`", text): "the file is not there, and each part of the engine's loader says so"
       for text in ("Cannot open file 'res://none.tres'.", "Failed loading resource: res://none.tres.", "Error loading resource: 'res://none.tres'.")},
    ("ch6/leaf-scenes/main.pet | of an array with a wrong item the engine itself reports it, and gives a leaf an empty one like a member",
     "Unable to convert array index 1 from 'String' to 'int'."):
        "the engine converts the array of the scene to the type of the one that it reads first (6b1d992 core/variant/array.cpp:259)",
    **{("ch6/stored-values/main.pet | of a container that it cannot convert, the engine reports it and leaves an empty one with the tag", text):
       "the engine converts what the scene stores to the type of the container that it reads first (6b1d992 scene/resources/packed_scene.cpp:526)"
       for text in ("Unable to convert array index 1 from 'int' to 'String'.", "Cannot assign contents of 'Array[int]' to 'Array[String]'.",
                    'Unable to convert value at key "a" from "String" to "int".')},
    **{("ch6/loaded-types/main.pet | what the engine cannot convert for them it reports itself, and leaves an empty one with the tag", text):
       "the engine converts what the scene stores to the type of the container that it reads first (6b1d992 scene/resources/packed_scene.cpp:526)"
       for text in ("Unable to convert array index 1 from 'String' to 'int'.", 'Unable to convert value at key "a" from "String" to "int".',
                    'Unable to convert key from "int" to "String".')},
    **{("ch3/constants-known.pet | a quaternion or a basis that is no turn gives in a constant what it gives at run time", text): "the engine checks that it is a turn"
       for text in ("The quaternion (1, 2, 3, 4) must be normalized.",
                    "Basis [X: (2.0, 0.0, 0.0), Y: (0.0, 2.0, 0.0), Z: (0.0, 0.0, 2.0)] must be normalized in order to be casted to a Quaternion. "
                    "Use get_rotation_quaternion() or call orthonormalized() if the Basis contains linearly independent vectors.")},
    ("ch6/rpc-sent.pet | `.rpc` does what `rpc` with the name does, so the object needs no more than to be there",
     'Unable to get the RPC configuration for the function "hurt" at path: "/root/Bare". This happens when the method is missing or not marked for RPCs in the local script.'):
        "the node has no script any more, and the engine finds no such method",
    ("ch6/rpc-sent.pet | outside the tree nothing is sent, and the engine's answer is all that is said of it",
     'Condition "!is_inside_tree()" is true. Returning: ERR_UNCONFIGURED'):
        "the engine sends only from nodes in the tree",
    **{("ch6/rpc-sent.pet | arguments that the published method does not take come to no call, and only the engine speaks of it",
        f"rpc() aborted in script local call:  - 'Node::hit': {text}."): "the engine reports a call that is turned away at its own end"
       for text in ("Cannot convert argument 1 from float to int", "Cannot convert argument 1 from String to int",
                    "Method expected 1 argument(s), but called with 0", "Method expected 1 argument(s), but called with 2")},
    ("ch6/rpc-ends/main.pet | who is not the authority of the node at the other end is turned away there, and only the engine says so",
     "RPC 'only' is not allowed on node /root/C/N from: 1. Mode is \"authority\", authority is 7."):
        "the engine reports who may not call",
    **{("ch6/rpc-ends/main.pet | arguments that do not fit are turned away where they arrive, and only the engine says so", f"RPC - 'Node::{text}"):
       "the engine reports a call that is turned away where it arrives"
       for text in ("one': Cannot convert argument 1 from float to int", "one': Cannot convert argument 1 from String to int",
                    "one': Cannot convert argument 1 from Nil to int", "one': Method expected 1 argument(s), but called with 0",
                    "one': Method expected 1 argument(s), but called with 2", "go': Cannot convert argument 1 from int to int")},
    **{("ch6/rpc-ends/main.pet | an override keeps the settings and the arguments of its base, or has its own by an annotation", text): why
       for text, why in (("rpc() aborted in script local call:  - 'Node::kept': Method expected 1 argument(s), but called with 2.", "the base publishes one argument, at the end that sends"),
                         ("RPC - 'Node::kept': Method expected 1 argument(s), but called with 2", "and at the one that receives"),
                         ("RPC 'again' is not allowed on node /root/C/N from: 1. Mode is \"authority\", authority is 7.", "the override is for the authority alone"))},
    **{("ch6/rpc-ends/main.pet | an object arrives as its number, a function as an empty one, and neither is an error of the sender",
        f"RPC - 'Node::{name}': Cannot convert argument 1 from Object to Object"): "what arrives is an EncodedObjectAsID, and no Node"
       for name in ("node", "shown")},
    ("ch5/swap-in-init.pet | an abstract script is not put on, and the one that is there stays with its members",
     "Cannot set object script. Script '' should not be abstract."):
        "the engine turns an abstract script away before it takes the old one off (6b1d992 core/object/object.cpp:1057)",
    **{("ch5/swap-parts/main.pet | a script for another class of the engine leaves the object without any",
        f"{name} in res://main.pet extends {base}, so it can't be assigned to an object of type {owner}."):
        "the host attachment checks the native base before it creates an instance (§5.1.2 point 2)"
       for name, base, owner in (("Wide", "Control", "Node"), ("WideCounted", "Resource", "RefCounted"))},
    **{("ch5/swap-parts/main.pet | one of GDScript that comes last does not stay, but nothing of it is left and it is said",
        f"res://other.gd is taken off again: the _init or a member's value of {name} in res://main.pet put it on, and Godot cannot keep a script of another language then."):
        "Godot overwrites the instance with the return value, and the extension cannot return a GDScript instance (6b1d992 core/object/object.cpp:1068)"
       for name in ("Swaps", "CountedSwaps")},
    **{("ch6/rpc-ends/main.pet | the other end can be GDScript, with methods of the same names in any order", f"RPC - 'Node::{text}"): why
       for text, why in (("alpha': Cannot convert argument 2 from int to int", "the enum has no case 5"),
                         ("mid': Cannot convert argument 2 from Array to Array", "the array that arrives has no type"))},
    ("ch6/freed-connections.pet | a method of a script turns the object away itself, so the others get the signal",
     "Error calling from signal 'plain' to callable: 'Node::takes': Cannot convert argument 1 from Object to Object."):
        "the engine sends the signal, so it reports who does not take it",
    **{(f"ch6/freed-in-arrays.pet | {case}", 'Required object "p_child" is null.'): "`add_child` gets no object, as the one in the array is gone"
       for case in ("`call_thread_safe`", "`call_deferred_thread_group`", "`call_group`", "`call_group_flags`", "`rpc` that runs here", "`rpc` with settings that came after a call that failed", "`rpc` of the MultiplayerAPI",
                    "`propagate_call` for a node and the one below", "`propagate_call` of `callv`", "`propagate_call` by its name", "`propagate_call` through a bare Callable",
                    "the inputs of an Expression", "a list bound to a Callable that a Tween calls", "a list bound to a Callable on a signal that the engine sends",
                    "an object bound to a Callable that a Tween calls", "a list with a type, and one that is locked")},
    ("ch6/freed-callables.pet | the method gets no object from a Callable that goes to the engine later", 'Required object "p_child" is null.'): "`add_child` gets no object",
    ("ch6/created-callables.pet | with nothing gone it does what the engine's own does, and a call that cannot be is an error",
     "Error calling method from 'map': '': Instance is null."):
        "the engine still calls `map`, with an empty Callable, after it has found that 5 is none (6b1d992 core/variant/binder_common.h:554)",
    **{(f"ch6/freed-copies.pet | {case}", 'Required object "p_child" is null.'): "`add_child` gets no object, as the one in the Callable, the list or the answer is gone"
       for case in ("a Callable with the object bound can be given away in any way",
                    "also when the engine takes several lists apart before it gets to the object, or gives the last name itself",
                    "also behind another signal, or when the lists lie in each other under a name that the engine gives",
                    "a group is asked for its nodes when the engine calls it, not when it gets the Callable",
                    "the arguments of a custom monitor", "the arguments in the key of a method track, whether it is new or changed",
                    "also in such a key that a connection holds until the engine sends its signal",
                    "what the engine reads from a script or gets back from it", "so it is with what the hooks of a script answer", "a Callable in a property of the engine")},
    ("ch6/freed-in-arrays.pet | `rpc` with settings that came after a call that failed", "Trying to call an RPC while no multiplayer peer is active."): "the first call is to fail",
    ("ch6/freed-in-arrays.pet | `call_recursive` of a TreeItem", 'Parameter "p_item" is null.'): "and so does `move_before`",
    ("ch6/gdscript-functions/main.pet | one of GDScript does not reach a function that wants a signature, and all others get it",
     "Error calling from signal 'asked' to callable: 'Node(main.pet)::hears': Cannot convert argument 1 from Callable to Callable."):
        "the engine reports a function that a signal could not call (6b1d992 core/object/object.cpp:1384)",
}
# What a case still holds when Godot ends, by the spec: case -> (the lines that are printed then, why).
KEPT = {
    "ch4/release.pet | a member, a static variable, an item and an entry let the old value go at the assignment too":
        (("drop in place of temp 2",), "Keeper.shared is a static variable and holds its new Item until Godot exits"),
}
# The layers of values that contain themselves (src/exec/node.cpp) that a case leaves: case -> (how many, why).
LAYERS = {
    "ch4/within-itself.pet | circles through an array end, beside parts that are held by value":
        (1, "the key has a copy of an array that holds itself, and nothing frees such a circle (spec §4.2.2)"),
}

# `program` is the project of run.cases() and `path` its file with the steps. `steps` are
# (step, what is to be seen), the first for `new`.
Case = collections.namedtuple("Case", "key rules program path source line steps needs_godot", defaults=(False,))
SLOTS = threading.Semaphore(JOBS)


def unnumbered(name):
    """A name of index.name_of without the numbers of its rules, which change with the spec."""
    return re.sub(rf" \| (?:(?:{index.ADDRESS} ?)+|{index.GODOT}): ", " | ", name, count=1)


def steps_of(lines):
    steps = [("new", [])]
    for _, body in lines:
        if body.startswith("   "):
            steps[-1][1].append(body[3:])
        elif body == " new":
            pass
        elif body not in (index.NEEDS, *index.WRITTEN):
            steps.append((body[1:], []))
    return steps


def cases(projects):
    found = []
    for whole in index.cases():
        path, line, rules, _, lines, program = whole
        steps = steps_of(lines)
        if len(steps) == 1 and not steps[0][1]:
            continue  # It is about the checker.
        source = path.relative_to(HERE).as_posix()
        if isinstance(program, tuple):
            name = f"{source.removesuffix('.pet')}#{program[1]}"
        else:
            name = (program.relative_to(HERE).as_posix()).removesuffix(".pet")
        own = path.name if isinstance(program, tuple) or program == path else path.relative_to(program).as_posix()
        if not projects[name].marks:
            found.append(Case(unnumbered(index.name_of(whole)), rules, name, own, source, line, steps,
                              any(body == index.NEEDS for _, body in lines)))
    return found


# The projects.


def several(project):
    """Whether it has files of its own beside the one with the steps."""
    return sum(not f.path.startswith("lib/") for f in project.files) > 1


def place(project, path):
    """Where a file of the program stands in the Godot project. Several files name each other from its root."""
    return path if several(project) or path.startswith("lib/") else f"p/{project.name}/{path}"


def grouped(projects, apart):
    """name -> the programs that share a Godot project."""
    own, rest = {}, []
    for project in projects:
        if apart or several(project) or re.search(rb"^class_name ", project.files[0].bytes, re.M):
            own[project.name] = [project]
        else:
            rest.append(project)
    return {**{f"group {n + 1}": some for n in range(JOBS) if (some := rest[n::JOBS])}, **own}


def launch(godot, folder, name, *arguments, seconds, told=None):
    """How Godot ends, and what it wrote to stdout and to stderr. It is stopped when nothing has
    come to the file `told` for so many seconds."""
    out, err = folder / f"{name}.out", folder / f"{name}.err"
    command = [godot, "--headless", "--path", folder, "--log-file", folder / f"{name}.log", *arguments]
    with SLOTS, out.open("wb") as into, err.open("wb") as errors:
        process = subprocess.Popen(command, stdout=into, stderr=errors, env=own_settings(folder.parent), creationflags=FLAGS)
        size, since = 0, time.monotonic()
        while True:
            try:
                why = f"Godot ends with {process.wait(0.1)}"
                break
            except subprocess.TimeoutExpired:
                if told and (now := told.stat().st_size) != size:
                    size, since = now, time.monotonic()
                if time.monotonic() - since > seconds:
                    process.kill()
                    process.wait()
                    why = f"no end after {seconds} s"
                    break
    return (why, *(path.read_text(encoding="utf-8", errors="replace") for path in (out, err)))


def build(programs, godot, folder):
    """(program, path) -> why there is no code for the script, or None if there is."""
    shutil.copytree(HERE / "steps", folder)
    shutil.copytree(ROOT / "tests" / "exec" / "project" / "bin", folder / "bin", ignore=lambda _, names: [n for n in names if not n.endswith((".dll", ".so", ".dylib"))])
    (folder / ".godot").mkdir()
    (folder / ".godot" / "extension_list.cfg").write_text("res://petrichor.gdextension\n", encoding="utf-8", newline="\n")
    scripts = {}
    for project in programs:
        for file in project.files:
            path = folder / place(project, file.path)
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(file.bytes)
            if file.path.endswith(".pet"):
                scripts[project.name, file.path] = place(project, file.path)
    why, *said = launch(godot, folder, "build", "--build-solutions", "--quit", seconds=BUILD_SECONDS)
    made = {name: read_artifact(folder, path + "k") for name, path in scripts.items()}
    done = all(m.state == "done" for m in made.values())
    if any(m.state == "no file" for m in made.values()) or why != f"Godot ends with {int(not done)}":
        print(f"\nthe build of {', '.join(p.name for p in programs)}: {why}", *said, sep="\n")
        count = sum(m.state == "done" for m in made.values())
        return dict.fromkeys(made, f"the build of its project: {why}, with {count} programs for {len(made)} scripts")
    return {name: None if m.state == "done" else reason(m.errors[0]) for name, m in made.items()}


# The runs.


def play(some, godot, folder, name):
    """Lets Godot take the steps of the cases one after another. Gives key -> what it wrote, and
    what is wrong with the end of a process that several cases shared."""
    seen, amiss, left = {}, [], list(some)
    for n in range(ENDS):
        if not left:
            break
        lines = ["static func all() -> Array:", "\treturn ["]
        for case, path in left:
            steps = []
            for step, _ in case.steps[1:]:
                called = re.fullmatch(r"call (\w+)\((.*)\)", step)
                steps.append(f'["call", "{called[1]}", [{called[2]}]]' if called else f'["{step}"]')
            lines.append(f"\t\t[{written(case.key)}, {written(path)}, [{', '.join(steps)}]],")
        own = f"{name}-{n}"
        (folder / f"{own}.gd").write_text("\n".join([*lines, "\t]"]) + "\n", encoding="utf-8", newline="\n")
        told = folder / f"{own}.seen"
        told.write_bytes(b"")
        why, out, err = launch(godot, folder, own, "--script", "res://main.gd", "--", f"res://{own}.gd", f"res://{own}.seen", OVER, seconds=SECONDS, told=told)
        begun = None
        for line in told.read_text(encoding="utf-8").splitlines():
            said = json.loads(line)
            begun = said.get("begin", begun)
            if "case" in said:
                seen[said["case"]] = said
        if begun is None:
            seen.update({case.key: {"ended": f"{why} before a case begins: {err.strip()[-2000:]}"} for case, _ in left})
        elif begun not in seen:
            seen[begun] = {"ended": why}
        elif found := unclean(why, out, err, [line for case, _ in left if "not loaded" not in seen.get(case.key, ("not loaded",)) for line in KEPT.get(case.key, ((),))[0]]):
            if len(left) == 1:
                if why != "Godot ends with 0":
                    seen[begun] = {"ended": why}
                seen[begun]["exit"] = found
            else:
                amiss.append(f"{name}, process {n + 1} of {len(left)} cases: {'; '.join(found)}")
        left = [(case, path) for case, path in left if case.key not in seen]
    seen.update({case.key: {"ended": f"Godot ended {ENDS} times before"} for case, _ in left})
    return seen, amiss


def written(value):
    return json.dumps(value, ensure_ascii=False)


def unclean(why, out, err, kept):
    """What is wrong with how Godot ends after its last case. `kept` is what may be printed only then."""
    found = [] if why == "Godot ends with 0" else [why]
    (_, over, printed), (_, reached, reported) = (text.partition(OVER + "\n") for text in (out, err))
    if not over or not reached:
        return [*found, "Godot does not come to the end of the cases"]
    late, kept = collections.Counter(filter(None, printed.splitlines())), collections.Counter(kept)
    found += [f"printed only as Godot ends: {line}" for line in (late - kept).elements()]
    found += [f"KEPT has a line that is not printed as Godot ends: {line}" for line in (kept - late).elements()]
    if reported.strip():
        found.append("reported as Godot ends: " + " ".join(reported.split()))
    return found


def attempt(name, programs, some, godot, work):
    """Builds the programs of a project and runs their cases. Gives why some do not run, what the
    others show, and what is wrong with the processes that they shared."""
    waits, ready, projects = {}, [], {p.name: p for p in programs}
    with tempfile.TemporaryDirectory(dir=work) as own:
        folder = pathlib.Path(own, "game")
        made = build(programs, godot, folder)
        for case in some:
            step = next((s for s, _ in case.steps if not re.match(r"new|frame|call ", s)), None)
            if step:
                waits[case.key] = f"{UNWRITTEN}: {step}"
            elif why := made[case.program, case.path]:
                waits[case.key] = f"no program: {why}"
            else:
                ready.append(case)
        at = lambda case: place(projects[case.program], case.path)
        alone = [c for c in ready if not several(projects[c.program])]
        seen, amiss = play([(c, f"res://.godot/petrichor/{at(c)}k") for c in alone], godot, folder, "alone")
        parts = [c for c in ready if several(projects[c.program]) or any(PART in e[1] for e in seen[c.key].get("not loaded", []))]
        with concurrent.futures.ThreadPoolExecutor(JOBS) as pool:
            for shown, _ in pool.map(lambda n, c: play([(c, f"res://{at(c)}")], godot, folder, f"part{n}"), range(len(parts)), parts):
                seen.update(shown)
    for case in ready:
        if "not loaded" in seen[case.key]:
            waits[case.key] = "not loaded: " + reason(next((e[1] for e in seen.pop(case.key)["not loaded"]), "the script produced no diagnostic"))
    return waits, seen, [f"{name}, {what}" for what in amiss]


def reason(said):
    """A reason without the names and numbers of one program."""
    said = re.sub(r"^res://\S+ does not load: |^res://[^:]*(?::\d+:\d+)?: ", "", said).replace("Σ: ", "")
    said = re.sub(r"(script|class)\.[\w.]+", "C", said)
    # A line of a row stands before what is wrong with it, or it is the row itself.
    said = re.sub(r"^(storage|request|prim) .*?: (?=the run time|C |Array|Dictionary)", "", said)
    return re.sub(r"\d+", "N", " ".join(said.split()))[:150]


# What they show.


class Source:
    """The scripts of a program, and where Godot says that they are."""

    def __init__(self, project, path):
        scripts = sorted((f for f in project.files if f.path.endswith(".pet")), key=lambda f: f.path != path)
        self.lines = {f"res://{place(project, f.path)}": f.bytes.splitlines() for f in scripts}

    def piece(self, text):
        """The file and the line of the piece of a case. The file with its steps comes first."""
        before = rb"(?<!\w)(?<!func )" if re.match(r"\w", text) else b""
        after = rb"(?!\w)" if re.search(r"\w$", text) else b""
        for file, lines in self.lines.items():
            for number, line in enumerate(lines, 1):
                if not line.lstrip().startswith(b"#") and re.search(before + re.escape(text.encode()) + after, line):
                    return file, number
        return None

    def excerpt(self, file, line):
        lines = self.lines.get(file, [])
        return f"`{lines[line - 1].decode(errors='replace').strip()[:60]}`" if 0 < line <= len(lines) else f"no line of the program ({file}:{line})"


def lines_of(entries):
    """What is seen as (kind, text, file and line of an error), with a print for each line."""
    found, text = [], ""
    for kind, said, *at in [*entries, ["end", ""]]:
        if kind == "print":
            text += said
            continue
        if text:
            found += [("print", line, []) for line in text.removesuffix("\n").split("\n")]
            text = ""
        if kind != "end":
            found.append((kind, said.strip(), at))
    return found


def differs(wanted, got, source):
    """None if the line that is seen is the one that the case has, or else what it is."""
    kind, said, at = got
    expected = index.FAILURE.fullmatch(wanted)
    if kind == "print":
        return None if wanted == said and not expected else said
    failed = re.match(r"ProgramError: (\w+)", said)
    if kind != "error" or not failed:
        return f"{kind}: {said}"
    if expected and expected[1] in (failed[1], "?") and source.piece(expected[2]) == tuple(at):
        return None
    return f"! {failed[1]} at {source.excerpt(*at)}"


def judge(case, said, source):
    """What is wrong with what is seen, as lines of text."""
    if "ended" in said:
        return [said["ended"]]
    excused, wrong = {text: 0 for key, text in ENGINE if key == case.key}, []

    def counted(entries):
        for entry in entries:
            if entry[0] == "error" and entry[1] in excused:
                excused[entry[1]] += 1
            else:
                yield entry

    if len(said["steps"]) != len(case.steps):
        wrong.append(f"{len(said['steps'])} steps are taken, not {len(case.steps)}")
    for (step, wanted), entries in zip(case.steps, said["steps"]):
        got = lines_of(counted(entries))
        for n in range(max(len(wanted), len(got))):
            if n >= len(got):
                wrong.append(f"{step}: nothing, not {wanted[n]}")
            elif (shown := differs(wanted[n] if n < len(wanted) else "", got[n], source)) is not None or n >= len(wanted):
                wrong.append(f"{step}: {shown if shown is not None else 'an empty line'}, not {wanted[n] if n < len(wanted) else 'more'}")
            else:
                continue
            break
    wrong += [f"after the last step: {differs('', got, source)}" for got in lines_of(counted(said["released"])) if got[0] != "print"]
    if said["left"]:
        wrong.append(f"{said['left']} objects are left")
    if said["nodes"]:
        wrong.append(f"{said['nodes']} nodes are left outside the tree")
    if said["layers"] != LAYERS.get(case.key, (0,))[0]:
        wrong.append(f"{said['layers']} layers of values that contain themselves are left")
    wrong += [f"ENGINE has an error that is not reported: {text}" for text, times in excused.items() if not times]
    return wrong + said.get("exit", [])


def check(given, work):
    run.index = index
    projects = {p.name: p for p in run.cases()}
    every = cases(projects)
    if strangers := ({key for key, _ in ENGINE} | set(KEPT)) - {c.key for c in every}:
        sys.exit(f"ENGINE or KEPT has no such case: {', '.join(sorted(strangers))}")
    some = [c for c in every if not given.only or given.only in c.program]
    if not some:
        sys.exit("no cases with steps matched")
    groups = grouped([projects[name] for name in dict.fromkeys(c.program for c in some)], given.apart)
    godot = without_console(os.path.abspath(given.godot))
    waits, seen, amiss = {}, {}, []

    def one(name):
        programs = groups[name]
        return attempt(name, programs, [c for c in some if projects[c.program] in programs], godot, work)

    with concurrent.futures.ThreadPoolExecutor(JOBS) as pool:
        for why, shown, found in pool.map(one, groups):
            waits.update(why)
            seen.update(shown)
            amiss += found
    ran, wrong = [c for c in some if c.key in seen], {}
    for case in ran:
        shown = seen[case.key]
        if found := judge(case, shown, Source(projects[case.program], case.path)):
            wrong[case.key] = found
        if given.only:
            print(f"\n{case.source}:{case.line} {case.key.partition(' | ')[2]}")
            for (step, _), entries in zip(case.steps, shown.get("steps", [])):
                print(f"  {step}", *(f"    {kind}: {text}" + (f"  ({at[0]}:{at[1]})" if at else "") for kind, text, at in lines_of(entries)), sep="\n")

    came_out = dict(waits)
    for key, result in seen.items():
        if "ended" in result:
            came_out[key] = "whole, wrong: " + result["ended"].splitlines()[0]
        else:
            came_out[key] = "whole, wrong" if key in wrong else "whole"
    # As with an error without a mark, no case says whose it is.
    came_out.update(dict.fromkeys(amiss, "too much"))
    for case in [c for c in ran if c.key in wrong][:SHOWN]:
        print(f"\nwrong: {case.source}:{case.line} {case.key}", *wrong[case.key], sep="\n")
    for what in amiss:
        print(f"\nwrong as Godot ends: {what}")
    unwritten = [why for why in waits.values() if why.startswith(UNWRITTEN)]
    print("\nwhat does not run, by who has to go on and why:" if waits else "")
    table = collections.defaultdict(collections.Counter)
    for why in waits.values():
        state, _, why = why.partition(": ")
        table[state][why or "-"] += 1
    for state, reasons in sorted(table.items(), key=lambda t: -t[1].total()):
        print(f"{reasons.total():5}  {state} ({OWNER.get(state, 'this runner')})")
        for why, n in reasons.most_common():
            print(f"      {n:5}  {why}")
    print(f"\n{len(some)} cases with steps in {len({c.program for c in some})} programs")
    print(f"  {len(ran)} run, {len(ran) - len(wrong)} give what they should, {len(wrong)} do not")
    print(f"  {len(waits)} are not run, {len(unwritten)} of them for {UNWRITTEN}")
    print(f"  {len(amiss)} processes of several cases end as they should not")
    if given.write:
        states.write(given.write, came_out)
    if given.against:
        states.against(given.against, came_out)
    if not given.only:
        reach([c for c in ran if c.key not in wrong], every)
    lacking = collections.Counter(why.partition(": ")[2] for why in waits.values() if why.startswith("no program: [unsupported] "))
    same = given.only or states.gaps("steps", lacking, given.accept)
    return int(bool(wrong or amiss or not same or len(waits) > len(unwritten) + lacking.total()))


def reach(right, every):
    """What the run tests, and what it cannot notice."""
    spec, reasons = index.clauses(index.rules()), index.table("none.txt")
    cites = lambda some: {a for rules in some for a in rules} & set(spec)
    all_cited = cites(case[2] for case in index.cases())
    steps_cited, shown = (cites(c.rules for c in some) for some in (every, right))
    lines = sum(len(wanted) for c in right for _, wanted in c.steps)
    known = {unnumbered(name) for name in states.read(HERE / "seen.txt")}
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
    print("  - an error of the right kind at another place of the right line, as Godot gives no column")
    print("  - an object that goes too late and prints nothing then, and what a program with several parts leaves but for nodes and what Godot reports as it ends")
    print("  - memory of the run time that is no object of Godot's, but for the layers of values that contain themselves")


def main():
    options = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    options.add_argument("godot", nargs="?", default=GODOT)
    options.add_argument("--only")
    options.add_argument("--apart", action="store_true")
    options.add_argument("--write", type=pathlib.Path)
    options.add_argument("--against", type=pathlib.Path)
    options.add_argument("--accept", action="store_true")
    given = options.parse_args()
    with tempfile.TemporaryDirectory(dir=ROOT / "build") as folder:
        return check(given, pathlib.Path(folder))


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    sys.exit(main())
