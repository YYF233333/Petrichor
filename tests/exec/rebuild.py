"""Build one Godot project five times in the editor and see that the game runs what its scripts say.

    python tests/exec/rebuild.py [godot]

The project is new, in build/exec-rebuild/game. It has count.pet and divide.pet of tests/exec/pet
as they are, a copy of each whose members the host may use by their names, and the scripts in rebuild.
Between the builds one script changes: a first value, the line of a division, an error that the
spec makes certain, and its repair. After each build the game plays both scenes. rebuild/watch.gd
notes what the scripts print, report and hold in each frame. What they should was worked out by
hand from the spec. The logs and notes of each step stay beside the project. In the first step
rebuild/by_name.gd also uses burn.pet by its names, and puts scripts on objects of other classes.

Requires an editor with the script compiler.
"""

import json
import os
import re
import shutil
import subprocess
import sys

from run import GODOT, ROOT, new_project, scene

PET = os.path.join(ROOT, "tests", "exec", "pet")
OWN = os.path.join(ROOT, "tests", "exec", "rebuild")

SCENES = {"plain": ["count", "divide"], "marked": ["count_marked", "divide_marked", "half", "chain"]}
FRAMES = range(1, 12)  # As many as rebuild/watch.gd plays. After the tenth it writes 100 to each hp by its name.
ZERO = "ProgramError: IntDivByZero"
# (rounds, share) of divide.pet after each frame. The second one ends at the division by zero, and
# an int is cut towards zero (spec §3.5.1).
SHARES = [(1, 12), (1, 12), (2, -12), (3, -6), (4, -4), (5, -3), (6, -2), (7, -2), (8, -1), (9, -1), (10, -1)]
# x / 2 / 2.0 for x from 5 down: by an int first, and only then as a float (spec §1.5, §3.5.1).
HALVES = [1.0, 1.0, 0.5, 0.5, 0.0, 0.0, 0.0, -0.5, -0.5, -1.0, -1.0]
# 12 / a / b for a from 1 and b from 3 down. a is 0 in the second frame and b in the fourth, and what
# was there stays.
QUOTIENTS = [4, 4, -12, -12, 4, 1, 0, 0, 0, 0, 0]
# The same for b from 2 down, which is 0 in the third frame.
UPPER_QUOTIENTS = [6, 6, 6, 6, 2, 1, 0, 0, 0, 0, 0]


def read(*path):
    with open(os.path.join(*path), encoding="utf-8", newline="") as file:
        return file.read()


def replaced(text, old, new):
    if text.count(old) != 1:
        raise SystemExit(f"{old!r} stands {text.count(old)} times in a script that this test changes, not once")
    return text.replace(old, new)


def marked(text, *members):
    """The script with `@reflect` before these members, each on the line that it had."""
    for member in members:
        text = replaced(text, f"\nvar {member} ", f"\n@reflect var {member} ")
    return text


def line_of(text, piece):
    return text[: text.index(piece)].count("\n") + 1


def place_of(text, piece):
    """Its line and its column, in characters from 1 on, as an error names them."""
    before = text[: text.index(piece)]
    return f"{before.count(chr(10)) + 1}:{len(before) - before.rfind(chr(10))}"


def built(project, name):
    """The bytes of a file that the editor wrote for a game to load. None if it is not there or
    says why the script has no program (NO_PROGRAM, src/adapter/build.h)."""
    path = os.path.join(project, ".godot", "petrichor", name)
    if not os.path.isfile(path):
        return b""
    with open(path, "rb") as file:
        made = file.read()
    return b"" if made.startswith(b"none\n") else made


def reports(errors):
    """(script, line and column, text) of each error that names a script."""
    return [found.groups() for line in errors if (found := re.search(r"res://(\S+?\.pet)(?::(\d+:\d+))?: (.*)", line))]


class Steps:
    """A new project in build/<name>/game that the editor builds and the game plays, step by step."""

    def __init__(self, godot, name):
        # To end the program with the console on Windows leaves the one that it started running.
        self.godot = godot.replace("_console.exe", ".exe")
        self.work = os.path.join(ROOT, "build", name)
        self.game = os.path.join(self.work, "game")
        self.number = 0
        self.step = ""
        self.failures = 0
        if os.path.exists(self.work):
            shutil.rmtree(self.work)
        new_project(self.game)
        self.write("project.godot", 'config_version=5\n\n[application]\n\nconfig/name="Petrichor source test"\nrun/main_scene="res://watch.tscn"\nconfig/features=PackedStringArray("4.8")\n')
        self.write("watch.gd", read(OWN, "watch.gd"))
        self.write("watch.tscn", '[gd_scene load_steps=2 format=3]\n\n[ext_resource type="Script" path="res://watch.gd" id="1"]\n\n[node name="Watch" type="Node"]\nscript = ExtResource("1")\n')

    def write(self, name, text):
        with open(os.path.join(self.game, name), "w", encoding="utf-8", newline="") as file:
            file.write(text)

    def begin(self, step):
        self.number += 1
        self.step = step

    def check(self, holds, what, shown=""):
        print(f"{'ok  ' if holds else 'FAIL'} {self.number} {self.step}: {what}", flush=True)
        if not holds:
            self.failures += 1
            print(shown, flush=True)

    def same(self, what, got, wanted):
        self.check(got == wanted, what, f"     {got}\nnot  {wanted}")

    def start(self, name, seconds, *args):
        """How Godot ends, None if it does not, and what it writes."""
        log = os.path.join(self.work, f"{self.number}-{name}.log")
        flags = subprocess.BELOW_NORMAL_PRIORITY_CLASS if sys.platform == "win32" else 0
        with open(log, "wb") as out:
            try:
                code = subprocess.run([self.godot, "--headless", "--path", self.game, *args], stdout=out, stderr=out, timeout=seconds, creationflags=flags).returncode
            except subprocess.TimeoutExpired:
                code = None
        with open(log, encoding="utf-8", errors="replace") as file:
            return code, file.read()

    def compile(self):
        """How the editor ends that builds the project, and the errors that it names."""
        # --build-solutions fails if a build callback does (main/main.cpp:5231-5243,
        # editor/editor_node.cpp:7858-7873; 6b1d992).
        code, said = self.start("build", 600, "--build-solutions", "--quit")
        return code, [line for line in said.splitlines() if "ERROR" in line]

    def build(self, right):
        """Builds the project, which has an error unless `right`."""
        code, errors = self.compile()
        held = code == (0 if right else 1)  # Another code is a crash.
        self.check(held, "the editor builds the project" if right else "the build fails", "\n".join([f"Godot ends with {code}", *errors]))
        return held, errors

    def play(self, name, *looks):
        """What rebuild/watch.gd noted of the scene. `looked` is what the script `looks` found before it."""
        notes = os.path.join(self.work, f"{self.number}-{name}.json")
        code, said = self.start(name, 120, "--quit-after", "600", "--", f"res://{name}.tscn", notes.replace("\\", "/"), *looks)
        ended = code == 0 and os.path.isfile(notes)
        self.check(ended, f"the game plays {name}.tscn to its end", f"Godot ends with {code}\n{said[-3000:]}")
        seen = json.loads(read(notes)) if ended else {"prints": [], "errors": [], "held": []}
        self.looked = seen.get("looked")
        return [(frame, text.strip()) for frame, text, _ in seen["prints"]], [tuple(error) for error in seen["errors"]], seen["held"]

    def end(self):
        print(f"{self.failures} failed")
        return int(self.failures > 0)


def plain(steps, first, line):
    """The scripts as they are. hp begins with `first`, and the division stands on `line`, or
    divide.pet has no program."""
    prints, errors, held = steps.play("plain")
    steps.same("count.pet counts down, and goes on so after a write to its hp by name", prints, [(n, str(first - n)) for n in FRAMES])
    if line:
        steps.same("divide.pet divides by zero in the second frame alone, at its line", errors, [(2, ZERO, "_process", "res://divide.pet", line)])
    else:
        refused = [frame == 0 and text.startswith("res://divide.pet does not run: ") for frame, text, *_ in errors]
        steps.check(refused and all(refused), "divide.pet does not run, and the game says so", errors)
    # What is not marked is not there for the host (spec §6.3.1). It says so only of a script that runs.
    runs = {"count": bool(prints)}
    if line:
        runs["divide"] = any(text == ZERO for _, text, *_ in errors)
    found = {(node, name) for frame in held for node in runs for name, (there, _, value) in frame[node].items() if there or value is not None}
    steps.check(all(runs.values()) and not found, f"{' and '.join(runs)} run, and no member is found by its name", f"runs: {runs}\nfound: {sorted(found)}")


def by_name(steps, *looks):
    """The copies that let the host use hp, share and rounds, and the scripts in rebuild."""
    prints, errors, held = steps.play("marked", *looks)

    def members(node):
        return [{name: (kind, value) for name, (there, kind, value) in frame[node].items() if there} for frame in held]

    def zeros(script, function, *divisions):
        """The errors of the script, against one for each (frame, the text at the division)."""
        text, path = read(steps.game, script), f"res://{script}"
        wanted = [(frame, ZERO, function, path, line_of(text, piece)) for frame, piece in divisions]
        return [error for error in errors if error[3] == path], wanted

    left = [10 - n for n in FRAMES[:-1]] + [99]
    steps.same("count_marked.pet counts down, and from 100 after the write by name", prints, [(n, str(hp)) for n, hp in zip(FRAMES, left)])
    steps.same("hp can be read by its name", members("count_marked"), [{"hp": ("int", hp)} for hp in left])
    steps.same("divide_marked.pet divides by zero in the second frame alone", *zeros("divide_marked.pet", "_process", (2, "/ parts")))
    steps.same("share and rounds can be read by their names, and parts cannot", members("divide_marked"), [{"share": ("int", share), "rounds": ("int", rounds)} for rounds, share in SHARES])
    steps.same("half.pet divides by an int and then by a float", members("half"), [{"halved": ("float", half)} for half in HALVES])
    # The place of an operator is its own, also within one expression (spec §4.1.3).
    steps.same("each division of chain.pet names its own line where it is by zero", *zeros("chain.pet", "chain", (2, "/ a"), (4, "/ b")))
    steps.same("chain.pet divides by both in turn", members("chain"), [{"quotient": ("int", quotient)} for quotient in QUOTIENTS])
    known = ["res://divide_marked.pet", "res://chain.pet"]
    if steps.apart:
        steps.same("chain.PET names its own path and lines", *zeros("chain.PET", "chain", (2, "/ a"), (3, "/ b")))
        steps.same("chain.PET runs its own program beside chain.pet", members("chain_upper"), [{"quotient": ("int", quotient)} for quotient in UPPER_QUOTIENTS])
        known.append("res://chain.PET")
    others = [error for error in errors if error[3] not in known]
    steps.check(held and not others, "nothing else reports an error", others)


def burning(steps):
    """What rebuild/by_name.gd did (spec §6.3.1, §6.3.2). burn.pet burns 3 hp for each half second."""
    seen = steps.looked or {}
    steps.same("`in` finds what burn.pet has marked, and nothing else", seen.get("found"), ["hp", "advance"])
    steps.same("a String for hp is refused, and the old value stays", seen.get("left"), 10)
    ran = seen.get("states") == [["ready", 10], ["burning", 4], ["burning", 1], ["down", 0], ["down", 0]]
    steps.check(ran, "the method that `get` gives runs on its object, also after a write to its name", seen.get("states"))
    # It belongs to the binding that it was read from (spec §4.2.2 point 2).
    steps.check(ran and seen["again"] == [None, 10], "that method leaves alone the next instance on the same object", seen.get("again"))
    # burn.pet on an AnimationPlayer, press.pet on a Button and on a Panel, count.pet on a Button.
    steps.same("a script goes on an object unless its class has a member, or a hook, by a name that the script makes known", seen.get("attached"), [False, False, True, True])
    # Written by the engine, a refusal stands at the declaration, and so does a name that clashes (spec §4.1.3, §6.3.2).
    wanted = [("WriteRefused", "burn.pet", "@reflect func advance"), ("WriteRefused", "burn.pet", "@reflect var hp"), ("MemberClash", "burn.pet", "@reflect func advance"), ("MemberClash", "press.pet", "@reflect func _pressed")]
    said = [(error.split()[:2], path, line) for error, path, line in seen.get("errors", [])]
    steps.same("each refusal is said once, at the declaration", said, [(["ProgramError:", kind], f"res://{script}", line_of(read(OWN, script), member)) for kind, script, member in wanted])


def main(godot):
    count, divide = read(PET, "count.pet"), read(PET, "divide.pet")
    moved = replaced(divide, "\nfunc _process", "\n# Three lines\n# above the\n# division.\nfunc _process")
    broken = replaced(moved, "share = 12 / parts", 'share = "twelve"')
    steps = Steps(godot, "exec-rebuild")
    steps.write("count.pet", count)
    steps.write("divide.pet", divide)
    steps.write("count_marked.pet", marked(count, "hp"))
    steps.write("divide_marked.pet", marked(divide, "share", "rounds"))
    for name in ("half.pet", "chain.pet", "burn.pet", "press.pet", "by_name.gd"):
        steps.write(name, read(OWN, name))
    for name, scripts in SCENES.items():
        steps.write(name + ".tscn", scene(*scripts))
    played = [f"{script}.pet" for scripts in SCENES.values() for script in scripts]
    # Two scripts whose paths differ only in case, with the divisions on other lines.
    steps.apart = not os.path.exists(os.path.join(steps.game, "chain.PET"))
    if steps.apart:
        upper = replaced(read(OWN, "chain.pet"), "var b := 4", "var b := 3")
        steps.write("chain.PET", replaced(upper, "\nfunc chain", "\n# Two lines more\n# than chain.pet has.\nfunc chain"))
        text = replaced(scene(*SCENES["marked"]), '\n[node name="Main"', '[ext_resource type="Script" path="res://chain.PET" id="upper"]\n\n[node name="Main"')
        steps.write("marked.tscn", text + '\n[node name="chain_upper" type="Node" parent="."]\nscript = ExtResource("upper")\n')
        played.append("chain.PET")
    else:
        print("     chain.PET is left out, as this file system takes it for chain.pet")
    # What changes, the first value of hp then, and the text of divide.pet if it can be compiled.
    changes = [
        ("as written", {}, 10, divide),
        ("another first value", {"count.pet": replaced(count, "var hp := 10", "var hp := 20")}, 20, divide),
        ("a division that moved", {"divide.pet": moved}, 20, moved),
        ("a String for an int", {"divide.pet": broken}, 20, None),
        ("repaired", {"divide.pet": moved}, 20, moved),
    ]
    for name, files, first, right in changes:
        steps.begin(name)
        for file, text in files.items():
            steps.write(file, text)
        before = built(steps.game, "divide.petk")
        held, errors = steps.build(right)
        if right:
            missing = [script + end for script in played for end in ("k", "k.lines") if not built(steps.game, script + end)]
            steps.check(not missing, "each script has a program and its lines", missing)
        else:
            steps.same("a String is no int, and it says nothing else of the scripts", reports(errors), [("divide.pet", place_of(broken, '"twelve"'), 'Expected "int", found "String".')])
            left = [name for name in ("divide.petk", "divide.petk.lines") if built(steps.game, name)]
            steps.check(before and not left, "the program of the build before and its lines are not there any more", f"{len(before)} bytes were there before, and now there are {left}")
        plain(steps, first, line_of(right, "/ parts") if right else None)
        if steps.number == 1:
            by_name(steps, "res://by_name.gd")
            burning(steps)
        else:
            by_name(steps)
        if not held:
            print(f"not run, as this build came out otherwise: {', '.join(name for name, *_ in changes[steps.number:]) or 'nothing'}")
            break
    return steps.end()


if __name__ == "__main__":
    sys.exit(main(sys.argv[1] if len(sys.argv) > 1 else GODOT))
