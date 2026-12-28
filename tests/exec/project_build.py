"""Build projects of several scripts, and look for what one script takes from another.

    python tests/exec/project_build.py lean [--exe BUILD_TEST] [--pressure]
    python tests/exec/project_build.py godot [--exe GODOT] [--pressure]

lean    runs what `lake build build-test` makes (lean/BuildTest.lean). It compiles as the editor
        does, but it has its own small table of engine classes, so this says nothing of what C++
        hands over.
godot   builds through the editor (--build-solutions) and plays the result. Needs `scons library`.

--pressure takes legal programs that need the code of another script instead. One is accepted
only when a game prints what the spec gives. Until then the run ends with 1 and says how far each
one came. PETRICHOR_TEST_JOBS sets the number of simultaneous Godot projects (default 4).
"""

import argparse
import concurrent.futures
import copy
import itertools
import os
import pathlib
import re
import subprocess
import sys
import tempfile
from typing import NamedTuple

from artifact import Made, in_source, read_artifact
from project_jobs import JOBS
from run import FLAGS, GODOT, ROOT, amiss, copy_project

ROOT = pathlib.Path(ROOT)
HERE = ROOT / "tests" / "exec" / "project_build"
CASES = ROOT / "tests" / "cases"
PENDING = ROOT / "tests" / "core-e" / "pending"
FRAMES = 8


class Lean:
    def __init__(self, exe):
        self.exe = pathlib.Path(exe or ROOT / "lean" / ".lake" / "build" / "bin" / ("build-test.exe" if sys.platform == "win32" else "build-test")).resolve()
        if not self.exe.is_file():
            raise SystemExit(f"{self.exe} is not there: `lake build build-test` in lean/ makes it")

    def build(self, files):
        """Gives the compiler the scripts in their order here."""
        files = {name: text for name, text in files.items() if name.endswith(".pet")}
        with tempfile.TemporaryDirectory() as folder:
            project, out = pathlib.Path(folder, "project"), pathlib.Path(folder, "out")
            write(project, files)
            run = subprocess.run([self.exe, out, project, *files], timeout=600, capture_output=True, encoding="utf-8", errors="replace")
            answers, said = [], []
            for line in run.stdout.splitlines():
                state, tab, rest = line.partition("\t")
                if state in ("done", "invalid", "unsupported") and tab:
                    answers.append((rest, Made(state, [], None)))
                elif not state and tab:
                    # A warning or a hint is no error (§7.1.2). tests/compile/run.py looks at them.
                    said = [] if rest.startswith(("warning\t", "hint\t")) else answers[-1][1].errors
                    said.append(rest)
                else:
                    said[-1] += "\n" + line
            if run.returncode or [path for path, _ in answers] != [f"res://{name}" for name in files]:
                raise SystemExit(f"build-test ended with {run.returncode} and did not answer once for each of {', '.join(files)}:\n{run.stdout}{run.stderr}")
            for path, made in answers:
                if made.state != ("invalid" if in_source(made.errors) else "unsupported" if made.errors else "done"):
                    raise SystemExit(f"{path} is {made.state}, which does not fit its errors:\n{run.stdout}")
            return {
                name: made._replace(program=((out / f"{i}.txt").read_text(encoding="utf-8"), (out / f"{i}.lines").read_bytes())) if made.state == "done" else made
                for i, (name, (_, made)) in enumerate(zip(files, answers))
            }


class Godot:
    def __init__(self, exe):
        self.exe = exe or os.environ.get("GODOT") or GODOT
        self.project = ROOT / "build" / "exec-project-build"

    def run(self, *arguments):
        ran = subprocess.run([self.exe, "--headless", "--path", self.project, *arguments], timeout=600, creationflags=FLAGS, capture_output=True, encoding="utf-8", errors="replace")
        return ran.returncode, ran.stdout, ran.stderr

    def build(self, files):
        copy_project(self.project)
        write(self.project, files)
        code, printed, reported = self.run("--build-solutions", "--quit")
        said = printed + reported
        made = {}
        for name in files:
            if not name.endswith(".pet"):
                continue
            made[name] = read_artifact(self.project, name + "k", said)
        if (code == 0) != all(m.state == "done" for m in made.values()):
            raise SystemExit(f"--build-solutions ended with {code}, which does not fit {[(n, m.state) for n, m in made.items()]}:\n{said}")
        return made

    def play(self, refusal=None):
        """The lines that main.tscn prints in its first frames, all that the game says, and whether
        it came to its end with nothing amiss (run.py) but the `refusal` that a test wants."""
        # Games with the same application name share the default log (6b1d992,
        # core/os/os.cpp:336-350, main/main.cpp:2313-2340).
        code, printed, reported = self.run("--no-header", "--log-file", self.project / ".godot/game.log", "--quit-after", str(FRAMES), "res://main.tscn")
        found = amiss(reported, refusal)
        said = "\n".join([f"{printed}{reported}", f"the game ended with {code}", *(f"diagnostic: {text}" for text in found)])
        return [line.strip() for line in printed.splitlines() if line.strip()], said, code == 0 and not found


def scene(nodes):
    """main.tscn with a node for each of the scripts, in this order."""
    text = f"[gd_scene load_steps={len(nodes) + 1} format=3]\n\n"
    text += "".join(f'[ext_resource type="Script" path="res://{name}" id="{i}"]\n' for i, name in enumerate(nodes))
    text += '\n[node name="Main" type="Node"]\n'
    text += "".join(f'\n[node name="N{i}" type="Node" parent="."]\nscript = ExtResource("{i}")\n' for i, _ in enumerate(nodes))
    return {"main.tscn": text}


def write(folder, files):
    for name, text in files.items():
        path = pathlib.Path(folder, name)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(text.encode())


failures = 0


def check(holds, what, *detail):
    global failures
    failures += not holds
    print(f"{'ok  ' if holds else 'FAIL'} {what}" + ("" if holds else "".join(f"\n     {d}" for d in detail)), flush=True)


def told(made):
    """What a build gave, for a failed check."""
    return [f"{name}: {m.state}" + "".join(f"\n       {e}" for e in m.errors) for name, m in made.items()]


def place(text, piece):
    """The line and column of a piece that stands in the text once. A column counts code points."""
    [at] = [m.start() for m in re.finditer(rf"(?<!\w){re.escape(piece)}(?!\w)", text)]
    return text.count("\n", 0, at) + 1, at - (text.rfind("\n", 0, at) + 1) + 1


def swapped(text, old, new):
    """The text with one piece changed, which has to be there once."""
    assert text.count(old) == 1, (old, text)
    return text.replace(old, new)


# Members of another file (§2.4.1).


def savings():
    """The case of ch2/declarations.pet about `pub` with every line where it stands there, once
    with the refused lines and once without, and the place and name of each refusal."""
    lines = (CASES / "ch2" / "declarations.pet").read_text(encoding="utf-8").split("\n")
    first = next(i for i, line in enumerate(lines) if line.startswith("#> 2.4.1a:"))
    last = next(i for i in range(first + 1, len(lines)) if lines[i].startswith("#>"))
    refused, legal, marks = [], [], []
    for number, line in enumerate(lines[:last], 1):
        code, _, mark = (line if number > first else "").partition("  #! ")
        refused.append(code)
        legal.append("" if mark else code)
        if mark:
            [name] = re.fullmatch(r"not_pub at `(\w+)`", mark).groups()
            marks.append((number, place(code, name)[1], name))
    assert [name for _, _, name in marks] == ["balance", "secret"], marks
    return "\n".join(refused) + "\n", "\n".join(legal) + "\n", marks


def account(tool):
    """The two reads from outside are refused where they stand, for being no `pub` member of
    Account, and all else is legal. Whether the legal part gets a program is not asked here."""
    lib = (CASES / "lib" / "account.pet").read_text(encoding="utf-8")
    refused, legal, marks = savings()

    def built(files, text):
        """The project with the text as look.pet, and all errors in its sources, in any file."""
        made = tool.build({**files, "look.pet": text})
        return made, in_source([e for m in made.values() for e in m.errors])

    def only(what, files, wanted):
        made, errors = built(files, refused)
        starts = [f'res://look.pet:{line}:{column}: "{name}" is not pub' for line, column, name in wanted]
        exact = len(errors) == len(starts) and all(sum(e.startswith(start) and '"Account"' in e for e in errors) == 1 for start in starts)
        check(exact and made["look.pet"].state == "invalid", f"account: {what}", *told(made))

    made, errors = built({"account.pet": lib}, legal)
    print("     the legal part of account:", *told(made), sep="\n     ")
    check(not errors and all(m.state in ("done", "unsupported") for m in made.values()), "account: the uses in Savings, of owner_name and of Account.open are no errors", *errors)
    only("the reads of balance and secret from outside are refused, each at its word, and nothing else", {"account.pet": lib}, marks)
    if isinstance(tool, Godot):
        return

    # That the legal part gets no error shows something only if it is looked at. So each use in
    # it is put where its type does not fit, and the message has the type from Account's file.
    for old, new, is_, wants in [
        ("balance += secret()", "balance = owner_name", "String", "int"),
        ("balance += secret()", "owner_name = secret()", "int", "String"),
        ("print(a.owner_name, Account.open())", "var n: int = a.owner_name", "String", "int"),
        ("print(a.owner_name, Account.open())", "var n: int = Account.open()", "Account", "int"),
    ]:
        text = swapped(legal, old, new)
        line = text[: text.index(new)].count("\n") + 1
        made, errors = built({"account.pet": lib}, text)
        check(len(errors) == 1 and errors[0].startswith(f"res://look.pet:{line}:") and f'Expected "{wants}", found "{is_}"' in errors[0], f"account: `{new}` is refused, for the type in Account's file", *told(made))

    # Whose member it is, and what this build's text of its file says of it.
    decoy = 'class_name Decoy\n\npub var balance := ""\npub var secret := 1\n\npub func look() -> String:\n\treturn balance\n'
    only("the same with look.pet first", {"look.pet": "", "account.pet": lib}, marks)
    only("the same before a class with pub members of these names", {"account.pet": lib, "decoy.pet": decoy}, marks)
    only("the same behind that class", {"decoy.pet": decoy, "account.pet": lib}, marks)
    only("the same with more text before the members", {"account.pet": swapped(lib, "class_name Account\n", "class_name Account\n# 余额只在本文件里改。\n\n\n")}, marks)
    for i, declared in enumerate(["var balance", "static func secret"]):
        only(f"`pub {declared}` leaves only the other refused", {"account.pet": swapped(lib, "\n" + declared, "\npub " + declared)}, marks[:i] + marks[i + 1 :])


# Scripts with the same names (§2.3.3, §8.1.2).


def scripts():
    """Texts, each with the three numbers that it prints first. Two differ from north.pet in one
    number: `east` has every word at the same byte, and `west` none, with a byte order mark,
    CR LF and longer characters before them (§1.1)."""
    north, south = ((HERE / name).read_text(encoding="utf-8") for name in ("north.pet", "south.pet"))
    east, west = (swapped(north, "100", start) for start in ("500", "900"))
    west = "\ufeff" + ("# 与 north.pet 同名\n" + west).replace("\n", "\r\n")
    return {"north": (north, (103, 106, 109)), "south": (south, (796, 792, 788)), "east": (east, (503, 506, 509)), "west": (west, (903, 906, 909))}


def names_lean(tool):
    files = {f"{folder}/gauge.pet": text for folder, (text, _) in scripts().items()}
    alone = {name: tool.build({name: text})[name] for name, text in files.items()}
    check(all(made.state == "done" for made in alone.values()), "names: each script alone gets a program", *told(alone))
    if any(made.state != "done" for made in alone.values()):
        return
    north = alone["north/gauge.pet"].program[0]
    for folder, start in ("east", "500"), ("west", "900"):
        text = alone[f"{folder}/gauge.pet"].program[0].replace(folder, "north").replace(start, "100")
        check(text == north, f"names: `{folder}` gets the program of `north` but for its number")
    orders = list(itertools.permutations(files))
    differ = [(order, name) for order in orders for name, made in tool.build({n: files[n] for n in order}).items() if made != alone[name]]
    check(not differ, f"names: in each of {len(orders)} orders every script gets the program and lines that it gets alone", *differ[:4])
    # The column counts the character before it once, and the line the CR LF once.
    broken = swapped(files["west/gauge.pet"], "print(add(3))", 'print("数", missing)')
    line, column = place(broken, "missing")
    for order in list(files), list(files)[::-1]:
        made = tool.build({n: broken if n == "west/gauge.pet" else files[n] for n in order})
        west = made["west/gauge.pet"]
        check(west.state == "invalid" and len(west.errors) == 1 and west.errors[0].startswith(f'res://west/gauge.pet:{line}:{column}: "missing"'), "names: an error in `west` stands at its word", *told(made))
        check(all(m == alone[n] for n, m in made.items() if m is not west), "names: the others keep their programs beside it", *told(made))
    # Two files with one class_name (§2.1.1.2): both places are told, whichever file is found first.
    twins = {name: "class_name Twin extends Node\n" for name in ("one.pet", "two.pet")}
    made, turned = (tool.build(dict(files)) for files in (twins.items(), reversed(twins.items())))
    check(all(m.state == "invalid" and m.errors[0].startswith(f"res://{name}:1:12: ") for name, m in made.items()) and made == turned, "names: two files with one class_name are both refused at it, in both orders", *told(made), *told(turned))


def names_godot(tool):
    """Each text once in the folder that comes first by its path and once in the last."""
    texts = scripts()
    for which in list(texts.values()), list(texts.values())[::-1]:
        project = dict(zip([f"{folder}/gauge.pet" for folder in sorted(texts)], which))
        made = tool.build({path: text for path, (text, _) in project.items()})
        done = all(m.state == "done" for m in made.values())
        check(done, "names: every script gets a program", *told(made))
        if not done:
            continue
        # A node for the first path, two for the next: how often a number comes says whose it is.
        write(tool.project, scene([path for i, path in enumerate(project, 1) for _ in range(i)]))
        printed, said, ended = tool.play()
        check(ended, "names: the game comes to its end", said)
        numbers = [int(line) for line in printed if re.fullmatch(r"\d+", line)]
        for i, (path, (_, first)) in enumerate(project.items(), 1):
            check([numbers.count(n) for n in first] == [i] * len(first), f"names: each node with {path} ({i}) counts {first} for itself", said)


# Names that something other than a .pet script has (§2.1.1.2).


def outside_godot(tool):
    """An autoload and two GDScript classes have names that scripts take too. Each error is said of
    its own script, and the one without an error runs. A GDScript asks one with an error for an
    object (§2.1.1.2, §5.1.2)."""
    settings = (ROOT / "tests" / "exec" / "project" / "project.godot").read_text(encoding="utf-8")
    refused = {
        "music.pet": ("class_name Music\nextends Node\n", "1:12"),
        # The GDScript with the name comes first by its path, and then last.
        "early.pet": ("class_name Early\nextends Node\n", "1:12"),
        "late.pet": ("class_name Late\nextends Node\n", "1:12"),
        "wrong.pet": ('class_name BadVolume extends Node\n\nvar volume: int = "loud"\n', "3:19"),
    }
    made = tool.build({
        "project.godot": settings + '\n[autoload]\n\nMusic="*res://player.gd"\n',
        "player.gd": "extends Node\n",
        "a.gd": "class_name Early\nextends Node\n",
        "z.gd": "class_name Late\nextends Node\n",
        "asks.gd": "extends Node\n\nfunc _ready() -> void:\n\tprint(BadVolume.new())\n",
        # A parameter is nearer than an autoload (§2.3.3).
        "volume.pet": "extends Node\n\nfunc louder(Music: int) -> int:\n\treturn Music * 2\n\nfunc _ready() -> void:\n\tprint(louder(21))\n",
        **{name: text for name, (text, _) in refused.items()},
    })
    for name, (_, at) in refused.items():
        errors = in_source(made[name].errors)
        check(errors and all(e.startswith(f"res://{name}:{at}: ") for e in errors), f"outside: {name} is refused at {at}", *told({name: made[name]}))
    done = made["volume.pet"].state == "done"
    check(done, "outside: volume.pet beside them gets its program", *told({"volume.pet": made["volume.pet"]}))
    if done:
        write(tool.project, scene(["volume.pet", "asks.gd"]))
        printed, said, ended = tool.play("res://wrong.pet does not run: " + "\n".join(made["wrong.pet"].errors))
        check(ended and printed[:1] == ["42"], "outside: and it runs", said)
        # What ClassDB says where it is asked for a class that is not there (core/object/class_db.cpp:575; 6b1d992).
        check(printed[1:] == ["<null>"] and "Cannot get class" not in said and "res://wrong.pet makes no object" in said,
              "outside: wrong.pet gives no object, and does not ask the engine for one of no class", said)


# What no text tells: a scene that the engine has saved as a binary file (§7.1.2).


def binary_godot(tool):
    """A build reads the scene as the editor does, and refuses the node that it does not have."""
    made = tool.build({
        **scene(["save.gd"]),
        "gate.pet": "extends Node2D\n\nfunc open() -> void:\n\t$Door.queue_free()\n",
        "save.gd": "extends Node\n\nfunc _ready():\n\tvar gate = load(\"res://gate.pet\").new()\n\tvar packed := PackedScene.new()\n"
                   "\tprint(packed.pack(gate), ResourceSaver.save(packed, \"res://gate.scn\"))\n\tgate.free()\n",
    })
    printed, said, ended = tool.play()
    check(ended and printed == ["00"], "binary: the game saves gate.scn", *told(made), said)
    code, printed, reported = tool.run("--build-solutions", "--quit")
    check(code != 0 and re.search(r"res://gate\.pet:4:\d+: [^\n]*Door", printed + reported), f"binary: the build ends with {code} for the node that gate.scn lacks", printed + reported)


# Programs that need the code of another script.


class Program(NamedTuple):
    files: dict  # Its own main.tscn is among them, if the nodes of the scene need more than a script.
    nodes: list  # The scripts that a node each gets, in this order, where it has no main.tscn.
    prints: list  # All that the game prints.
    faults: tuple = ()  # Kind, script and line of each ProgramError, in the order they arise.
    engine: bool = False  # It uses members of engine classes that build-test does not know.


def folder(name):
    return {path.name: path.read_text(encoding="utf-8") for path in sorted((HERE / name).iterdir())}


def attack():
    """One scene for both the editor build and the exported game. Grunt and Boss start at (0, 7)
    with speed 2.5. Their first attacks use their own defaults of 1 and 2. The second attacks
    both take 3. Only x changes (§3.3, §4.3.2, §6.5)."""
    return Program(folder("attack"), [], [
        "FIRST Grunt (2.5, 7.0)", "NEXT Grunt (10.0, 7.0)",
        "FIRST Boss (5.0, 7.0)", "NEXT Boss (12.5, 7.0)",
    ], engine=True)


def loot():
    """The type arguments come from the call or are written there. Potion is a class of the script
    that calls. The two uses of `count` have the same signature, and only their bodies differ: the
    potion alone is a Potion, and it and the hero are both a Node (§2.7.3, §3.5.4).
    Only growing asks for a default, which int has and Potion lacks (§4.5.1)."""
    files = folder("loot")
    line = files["chest.pet"][:files["chest.pet"].index("items.resize(slots)")].count("\n") + 1
    return Program(files, ["hero.pet"], ["9", "empty", "5", "true", "1", "2", "4 0 0"],
                   (("NoDefault", "chest.pet", line),))


def deliveries():
    """Explicit arguments precede omitted fields (§5.1.2). Each new slot and each missing
    key gets a new value, also for a type parameter and a generic struct (§2.2.3, §2.7.3, §4.5.1).
    Paid has no default, even though its only field has type int."""
    files = folder("deliveries")
    line = files["store.pet"][:files["store.pet"].index("rows.resize(size)")].count("\n") + 1
    return Program(files, ["store.pet"], ["2 1", "3 4 5 6 []", "2 2 [42]", "7 8", "9 10 []", "11 [7]", "12", "13", "14 [5]", "15 16", "0"],
                   (("NoDefault", "store.pet", line),))


def stash():
    """The arguments tell the type of the first stash, and the variable that of the second. The third
    has it from an alias, and counts with the second alone. Another script tells the slots of the two
    types apart (§2.7.3 point 3, §3.5.4)."""
    return Program(folder("stash"), ["camp.pet"], ["4", "15", "7", "2", "1", "coins", "other"])


def pressure():
    """The programs `dispatch` and `child` are those of the cases, and only get a `_ready` that
    starts them."""
    pending = {name: (PENDING / f"{name}.pet").read_text(encoding="utf-8") for name in ("dispatch", "child")}
    shared, parent, crate = ((HERE / name).read_text(encoding="utf-8") for name in ("shared.pet", "parent.pet", "crate.pet"))
    _, look, _ = savings()
    fighters = folder("fighter")
    stats = {p.name: p.read_text(encoding="utf-8") for p in (CASES / "ch6/project").glob("stats.*")}
    # The class that extends the other one is loaded first, and look.gd is ready after both.
    fight = ["armored.pet", "fighter.pet", "look.gd"]
    host = "extends Node\n\nfunc _ready() -> void:\n\tfor fighter in get_parent().get_children().slice(0, 2):\n"
    tasks = (CASES / "ch5/tasks.pet").read_text(encoding="utf-8")
    failure = tasks[:tasks.index("1 / zero")].count("\n") + 1
    parts = fighters["fighter.pet"][: fighters["fighter.pet"].index("total / parts")].count("\n") + 1
    return {
        "constructors": Program({"constructors.pet": (HERE / "constructors.pet").read_text(encoding="utf-8")},
            ["constructors.pet"], ["0 0 0 0.0 false", "[4] 7", "[] 0 [0, 1]", "1 2 true true", "[1, 2, 3] [9, 2]", "Node true true", "1.0 true true false"], engine=True),
        # Only a type comes from the other script, and none of its code runs (§2.3.5).
        "type": Program(
            {"parent.pet": parent,
             "holder.pet": "extends Node\n\nvar held: Parent? = null\n\nfunc has(p: Parent?) -> bool:\n\treturn p != null\n\nfunc _ready() -> void:\n\tprint(1 if has(held) else 2)\n"},
            ["holder.pet"], ["2"]),
        # The engine enters Fighter's _ready on both, which takes 4. Armored's hurt gives half of it
        # to Fighter's, and a script of the host reads the hp of each (§2.6.3.3, §6.3.1).
        "fighter": Program({**fighters, "look.gd": host + '\t\tprint(fighter.get("hp"))\n'}, fight, ["8", "6"]),
        # The host calls the method that both have from Fighter: 2 of 4, then a part of 4 in none,
        # which ends that call alone, at its line in Fighter's file (§4.1.3, §6.3.2).
        "bleed": Program(
            {**fighters, "look.gd": host + '\t\tfighter.callv("bleed", [4, 2])\n\t\tfighter.callv("bleed", [4, 0])\n\t\tprint(fighter.get("hp"))\n'},
            fight, ["7", "4"], (("IntDivByZero", "fighter.pet", parts),) * 2),
        "attack": attack(),
        # Ring's component writes through its owner. Clearing it changes the loose
        # result immediately and the next promised read must fail (§6.6.2).
        "relatives": Program(folder("relatives"), [], ["0.5", "true"], (("ParentType", "part.pet", 10),), engine=True),
        # Ring writes through Control's hidden setter. OptionButton's takes a
        # 32-bit index, so it must never receive the truncated 1 (§6.2).
        "anchor": Program(folder("anchor"), ["anchor.pet", "select.pet"], ["(-1280.0, -720.0)", "(-1278.0, -720.0)"],
            (("NarrowInt", "select.pet", 6),), engine=True),
        "loot": loot(),
        "deliveries": deliveries(),
        "stash": stash(),
        "rewards": Program({"rewards.pet": (HERE / "rewards.pet").read_text(encoding="utf-8")},
            ["rewards.pet"], ["cancelled", "opening", "Coin", "Pass"], engine=True),
        # A failed read and an empty file return the same native values. Both
        # the String and packed array must use this call's error code (§6.2).
        "reads": Program({**folder("reads"), "empty.txt": "", "message.txt": "yes"}, ["reads.pet"], [
            "Err(7)", 'Ok("")', 'Ok("yes")', "Err(7)", "Ok([])", "Ok([121, 101, 115])",
        ], engine=True),
        # Circle's _init loads itself by its absolute path. Stats comes from the file until another
        # resource takes its path, when only the literal load promises Stats (§6.6.3).
        "resources": Program({
            "resources.pet": (HERE / "resources.pet").read_text(encoding="utf-8"),
            **stats,
            **{p.name: p.read_text(encoding="utf-8") for p in (CASES / "ch6/paths").glob("circle.*")},
        }, ["resources.pet"], ["true", "9", "9", "true"], (("LoadCycle", "circle.pet", 5), ("ResourceType", "resources.pet", 15)), engine=True),
        # A literal class filter gives writable MeshInstance3D elements, even though the
        # engine labels its array Node (§6.2).
        "filter": Program({"filter.pet": (HERE / "filter.pet").read_text(encoding="utf-8")}, ["filter.pet"], ["2 2"], engine=True),
        "selection": Program({"selection.pet": (HERE / "selection.pet").read_text(encoding="utf-8")},
            ["selection.pet"], ["[0.25, 0.75]"]),
        "packing": Program({"packing.pet": (HERE / "packing.pet").read_text(encoding="utf-8")},
            ["packing.pet"], ["[1, 2] [3, 4]", "[255, 0]"], (("ElementType", "packing.pet", 13),)),
        "inherited": Program({"inherited.pet": (HERE / "inherited.pet").read_text(encoding="utf-8")},
            ["inherited.pet"], ["true"]),
        # Loading the script must hold its room before anyone calls the method, even if another
        # scene takes over the same path before the call (§6.6.3).
        "preload": Program(folder("preload"), ["watch.gd"], ["false", "true", "Room", "Room"], engine=True),
        # Reading a scene from another class's constant sets that class up first. By its own type, as
        # a Resource, from a local constant and in a table it is one resource, and each read of the
        # table gives the same one (§3.6.3, §6.6.3). main.tscn has the visitor in it, which names that
        # scene only where a constant rules it out.
        "constants": Program({**folder("constants"), "room.tscn": (HERE / "preload/room.tscn").read_text(encoding="utf-8")},
            ["visitor.pet"], ["visitor", "gallery", "Room", "true true", "true true", "true false"], engine=True),
        # The resource held by the script calls Depot again in PREDELETE, and its
        # retired member still sees Depot's preloaded scene before shutdown drops it (§6.6.3).
        "closing": Program({**folder("closing"), "room.tscn": (HERE / "preload/room.tscn").read_text(encoding="utf-8")},
            ["actor.pet", "holder.pet"], ["res://room.tscn", "dropping", "res://room.tscn", "true"], engine=True),
        # Closures stored on a preloaded resource keep their own preloaded scenes cached
        # through shutdown regardless of script release order (§6.6.3).
        "closure_closing": Program({
            **folder("closure_closing"),
            "room_a.tscn": (HERE / "preload/room.tscn").read_text(encoding="utf-8"),
            "room_b.tscn": (HERE / "preload/room.tscn").read_text(encoding="utf-8"),
        }, ["first.pet", "vault.pet", "last.pet"], ["true", "true"], engine=True),
        # A closure returned from a standalone .petk keeps its preloaded scene cached
        # after the script reference drops, and releases it once the closure goes (§6.6.3).
        # So does one that only starts a task whose body preloads the scene.
        "closure_artifact": Program({
            **folder("closure_artifact"),
            "room.tscn": (HERE / "preload/room.tscn").read_text(encoding="utf-8"),
        }, ["watch.gd"], ["before true", "valid true cached true", "after false"] * 2, engine=True),
        # Repacking changes the actual root for both aliases. Only the typed alias still promises
        # Node3D, and it must refuse to deliver the Node2D (§6.6.3).
        "spawn": Program({
            "spawn.pet": (HERE / "spawn.pet").read_text(encoding="utf-8"),
            "room.tscn": (HERE / "preload/room.tscn").read_text(encoding="utf-8"),
        }, ["spawn.pet"], ["Room", "true"], (("SceneRoot", "spawn.pet", 14),), engine=True),
        # The array names its resource script. A saved dictionary of nodes must point to the new
        # scene's target after instantiation (§6.5.1).
        "roster": Program({**stats, **folder("roster")}, [], ["9", "true 24/17:Stats", "true"], engine=True),
        # A predeclared enum and its alias expose the same typed, read-only dictionary
        # to callers in different scripts (§2.1.4, §2.6.1).
        "reason": Program(folder("reason"), ["policy.pet", "other.pet", "watch.gd"], [
            '["REQUESTED", "OWNER_FREED", "AWAITED_FREED"]', "[0, 1, 2]", "1", "true", "true true", "true true",
        ]),
        # The table keeps both names of 3. The history uses a checked constant from another
        # file, and the inspector and a call by name see the same numbers (§2.1.4, §6.1.2, §6.5.1).
        "gate": Program(folder("gate"), ["gate.pet", "history.pet", "watch.gd"], [
            '["SHUT", "HALF_OPEN", "AJAR", "OPEN"]', "[3, 0] true 4", "0",
            "0 <null>", "3", "3 0", "true Shut:0,Half Open:3,Ajar:3,Open:4",
        ]),
        # Sub has the method of Base for an interface that gives `int?`: 3 + 1, and Some of it where
        # the call goes through the interface (§2.6.3.2).
        "score": Program(folder("score"), ["judge.pet"], ["4", "Some(4)"]),
        # grow adds the 4 of secret() to the first balance, 0 (account.pet). Purse is there to read it.
        "account": Program(
            {"account.pet": (CASES / "lib" / "account.pet").read_text(encoding="utf-8"),
             "look.pet": "extends Node" + look + "\nclass Purse extends Savings:\n\tfunc count() -> int:\n\t\tgrow()\n\t\treturn balance\n\nfunc _ready() -> void:\n\tprint(Purse.new().count())\n"},
            ["look.pet"], ["4"]),
        # results.txt, dispatch: hp 10 gives 9 by Enemy's own default and then 6, together 15. The
        # same call enters Crate's method, in another file: 8 gives 6 by its default, 2, and then 3.
        "dispatch": Program(
            {"shared.pet": shared, "crate.pet": crate,
             "strike.pet": "extends Node\n\n" + pending["dispatch"] + "\nfunc _ready() -> void:\n\tvar foe := Enemy.new()\n\tprint(strike(foe))\n\tprint(foe.hp)\n\tfoe.free()\n\tvar crate := Crate.new()\n\tprint(strike(crate))\n\tprint(crate.planks)\n\tcrate.free()\n"},
            ["strike.pet"], ["15", "6", "9", "3"]),
        # results.txt, child: Child's hurt gives half of 5 to Parent's, and Shield keeps 2 of 5.
        "child": Program(
            {"parent.pet": parent,
             "child.pet": pending["child"] + "\nfunc _ready() -> void:\n\tprint(twice(5))\n\tvar shield := Shield.new()\n\tprint(shield.absorb(5))\n\tshield.free()\n"},
            ["child.pet"], ["8", "2"]),
        # Two of WOOD come to the 2 that are there, and STONE is a new key (§4.5.1). The variable
        # `shown` has the same dictionary, so its 4 more are in `carried` (§4.2.1). `picked` begins
        # as an array of its own (§2.2.3) and gets each of the three drops. Going back through
        # those in reverse (§4.5.2), the last WOOD was at index 1.
        "bag": Program(folder("bag"), ["bag.pet"], ["4", "1", "5", "3", "1"]),
        # The same actor cannot enter the queue twice. Cancelling an actor is visible through
        # both names, and an empty queue has no next actor (§4.2.1 and §4.5.1).
        "turns": Program(folder("turns"), ["turns.pet"], ["false", "Some(3)", "Some(9)", "None"]),
        # A price update converts names and values before resolving duplicate keys (§4.5.1).
        # Only the merged copy takes the cheaper price. Assignment is visible to the old alias.
        "shipment": Program(folder("shipment"), ["shipment.pet"], [
            "[2.5, 4.0]", "[2.0, 4.0]", '["milk", "tea"]', "[4.0, 2.0]", "[0.5, 1.0, 2.0]", "[1.0, 2.0]"]),
        # The host releases its last copy during the callback. Its item stays
        # until the call ends, and the tween still runs its method (§6.3.3).
        "tween": Program({"item.pet": (CASES / "lib" / "item.pet").read_text(encoding="utf-8"), **folder("tween")},
            ["actor.pet", "host.gd"], ["true", "slot 3", "cleared", "token", "drop token", "changed"], engine=True),
        # All three targets receive the first hit. Disconnecting the second affects
        # only future hits. Binding a label does not keep the popup alive, and
        # disconnecting a method whose RefCounted receiver has gone fails (§5.3.5).
        "health": Program(folder("health"), ["battle.pet"],
            ["first false", "ice 2", "popup ice 2", "false", "defeated", "false"],
            (("ConnectFailed", "battle.pet", 33),), engine=True),
        # Reads of hide in two files are one function, which does not hold the node (§4.2.3, §5.3.5).
        # The header is internal, and get_index leaves it out by default (§3.3, §6.2).
        # The count does not keep its RefCounted alive either. Both calls come too late (§4.2.3).
        "engine_methods": Program(folder("engine_methods"), ["panel.pet", "rows.pet", "owners.pet"],
            ["true true false", "false 5", "false", "true true", "false", "0 1", "true"],
            (("ObjectFreed", "panel.pet", 17), ("ObjectFreed", "owners.pet", 20), ("ObjectFreed", "owners.pet", 14)), engine=True),
        # The bound 10 is the damage or the scale. Each call makes the default that it leaves out (§3.3).
        "left_out": Program({"left_out.pet": (HERE / "left_out.pet").read_text(encoding="utf-8")}, ["left_out.pet"],
            ["a 10 0.5", "b 2 10.0", "c 2 0.5", "c 10 0.5", "true false", "2", "d 3 0.5", "e 4 0.5"], engine=True),
        # The scene also connects revived, which no script reads. Only @reflect
        # exposes a name and the parameters to the host (§6.3.1, §6.3.2).
        "hud": Program(folder("hud"), [], ["hud 6 shield", "self 6 shield", "true false", "value true source true",
            "hud 9 potion", "self 9 potion", "revived"], engine=True),
        # print_debug evaluates the arguments once, from left to right, and names the call
        # (6b1d992, modules/gdscript/gdscript_utility_functions.cpp:350-363).
        "debug_print": Program(folder("debug_print"), ["damage.pet"], ["hp 10 -> 7", "At: res://damage.pet:10:take_damage()"]),
        # A suspended task returns a pair. Each side of the result matches a different first field (§3.8, §5.3).
        "pair_match": Program({"pair_match.pet": (HERE / "pair_match.pet").read_text(encoding="utf-8")},
            ["pair_match.pet"], ["8 gold", "gold", "silver", "pending"], engine=True),
        # Explicit and inferred cases of a generic payload enum match across two instantiations (§2.7, §3.8).
        "offer_match": Program({"offer_match.pet": (HERE / "offer_match.pet").read_text(encoding="utf-8")},
            ["offer_match.pet"], ["potion", "9", "none", "4", "potion", "empty"]),
        # The score stops before the scoreboard is freed. Its cancellation decides the race (§5.3.4).
        "task_race": Program({"race.pet": (HERE / "task_race.pet").read_text(encoding="utf-8")}, ["race.pet"], ["reason 0", "end"], engine=True),
        # Awaiting an error adds no report. Only the detached failure lets its parent publish 5 (§5.3.2, §5.3.4).
        "task_failure": Program(
            {"tasks.pet": tasks, "item.pet": (CASES / "lib/item.pet").read_text(encoding="utf-8"),
             "watch.gd": """extends Node
func _ready():
    var t = load("res://tasks.pet").new()
    t.through_helper()
    t.awaits_failed()
    t.child_failed()
    t.child_failed_detached()
"""},
            ["watch.gd"], ["a starts", "drop helper", "after", "drop a", "drop own",
                           "failing", "before", "drop own", "failing", "goes on", "failing", "goes on", "5"],
            (("IntDivByZero", "tasks.pet", failure),) * 3, engine=True),
        # The connection matches the method but can never return its result.
        # The same method returned by signature or as a Variant can (§6.3.3).
        "signal_result": Program(folder("signal_result"), ["actor.pet", "host.gd"],
            ["true", "1", "true", "3", "false", "true true", "4", "5", "6"], engine=True),
        # The dropped result needs no native form, and a freed target is skipped (§3.3, §6.3.4).
        "deferred": Program(
            {"item.pet": (CASES / "lib" / "item.pet").read_text(encoding="utf-8"), **folder("deferred")},
            ["chest.pet"], ["ready", "open", "drop sword", "closed"], engine=True),
        # Reading the coordinates and metadata of the route needs the folded values
        # of both the typed and Variant elements (§3.6.3).
        "route": Program(folder("route"), ["route.pet"], ["(5.0, 7.0)", "0.5", "3", "1.5", "(3.0, 6.0)"], engine=True),
        # The result alone keeps the RefCounted alive. A missing receiver and a
        # released node both give None on lookup (§4.2.2, §6.2).
        "lookup": Program(folder("lookup"), ["lookup.pet"], ["true"] * 4, engine=True),
        # Both files see the same method, a fresh lambda and 2 + 4 + 8 in its body (§3.3, §4.2.3).
        # The value before the static method of a struct runs once, as the method is taken (§4.1.1).
        "functions": Program(folder("functions"), ["callbacks.pet", "turns.pet", "prices.pet"],
            ["true", "6", "false", "15", "16", "7 3 2", "2 3 7", "93", "2 true", "7 2"]),
        # Adding an async declaration elsewhere keeps existing sync function-value behavior (§8.2.3).
        "functions_async": Program(
            {**folder("functions"), "idle_async.pet": (HERE / "mixed_functions/idle_async.pet").read_text(encoding="utf-8")},
            ["callbacks.pet", "turns.pet"], ["true", "6", "false", "15", "16", "7 3 2", "2 3 7"]),
        # A method leaves the receiver unheld. A bind adapter adds no layer
        # to the 1024 that include _ready and the calls of again (§4.1.3).
        "call_lifetime": Program(
            {"item.pet": (CASES / "lib" / "item.pet").read_text(encoding="utf-8"), **folder("call_lifetime")},
            ["lifetime.pet", "depth.pet"], ["a", "drop a", "b", '["a", "b"]', "drop gone", "drop b", "0"],
            (("BindingTerminated", "lifetime.pet", 21), ("CallDepth", "depth.pet", 6)), engine=True),
        "call_lifetime_async": Program(
            {"item.pet": (CASES / "lib" / "item.pet").read_text(encoding="utf-8"), **folder("call_lifetime"),
             "idle_async.pet": (HERE / "mixed_functions/idle_async.pet").read_text(encoding="utf-8")},
            ["lifetime.pet", "depth.pet"], ["a", "drop a", "b", '["a", "b"]', "drop gone", "drop b", "0"],
            (("BindingTerminated", "lifetime.pet", 21), ("CallDepth", "depth.pet", 6)), engine=True),
        # Async tasks calling sync function values return normally and propagate stop with LIFO cleanup (§5.3.2, §8.2.3).
        "async_functions": Program(
            {"item.pet": (CASES / "lib" / "item.pet").read_text(encoding="utf-8"),
             "relay.pet": (HERE / "functions/relay.pet").read_text(encoding="utf-8"),
             "async_ok.pet": (HERE / "mixed_functions/async_ok.pet").read_text(encoding="utf-8"),
             "async_stop.pet": (HERE / "mixed_functions/async_stop.pet").read_text(encoding="utf-8")},
            ["async_ok.pet", "async_stop.pet"],
            ["sync 11", "15 17 7 22", "drop ok_task", "sum 61",
             "mixed returned 5", "drop mid_frame", "sync 5",
             "direct waiting", "cancel direct 1", "drop direct_cb", "drop direct_task",
             "mixed waiting", "cancel mixed 2", "drop mixed_cb", "drop mid_frame", "drop mixed_task",
             "relay waiting", "cancel relay 3", "drop relay_cb", "drop relay_task",
             "after emit"], engine=True),
        # The queued step keeps its own position and the shared path. The deep
        # copy keeps neither edit, even when encoded for the host (§4.2.1, §4.5.1, §6.4.1).
        "orders": Program(folder("orders"), ["turn.pet"], [
            "3 (2, 3) [(2, 4)]", "free", "wait", '{ "gate": { "pos": (2, 3), "path": [] } }',
        ], engine=True),
        # What an argument makes lives until the end of its statement, and what a variable holds as
        # long as the variable (§4.3.1). Worked out as `arguments` in ch4/release.pet and
        # `conditional` in ch4/holders-kept.pet. Item says when the last hold on it is gone.
        # A guard removes the first item. On failure its binding ends before the next
        # branch rereads the array. Retrying the second alternative would print "available" (§4.5.3).
        "held": Program(
            {"item.pet": (CASES / "lib" / "item.pet").read_text(encoding="utf-8"), **folder("held")},
            ["held.pet"],
            ["use ab", "result 1", "drop b", "drop a",
             "result 2", "after", "drop kept",
             "result 2", "drop made", "after", "drop kept",
             "removed used", "drop used", "next fresh", "drop fresh"], engine=True),
        # A standalone .petk loses its only script while its code runs. The code still reads its
        # preloaded scene, entered by name, by a method value and by a closure. The last closure
        # outlives the script and loads it anew for an object of its own (§6.6.3).
        "running_artifact": Program({
            **folder("running_artifact"),
            "room.tscn": (HERE / "preload/room.tscn").read_text(encoding="utf-8"),
        }, ["watch.gd"], ["res://room.tscn"] * 4, engine=True),
        # Depot preloads the room and the resource that gets a script. As the game ends, that one's
        # PREDELETE comes from its base and reads the room by a method of its own. That it could also
        # ask Depot for itself does not keep it longer than the room (§6.6.3).
        "closing_item": Program({
            **folder("closing_item"),
            "room.tscn": (HERE / "preload/room.tscn").read_text(encoding="utf-8"),
        }, ["watch.pet"], ["res://room.tscn"] * 2, engine=True),
        # Taking a static method of a struct loads the file that has its code, though nothing there
        # is called by its name (§3.3, §6.6.3). A direct call does the same.
        **{f"struct_method_{way}": Program({
            **folder("struct_method"),
            "room.tscn": (HERE / "preload/room.tscn").read_text(encoding="utf-8"),
        }, [f"{way}.pet"], ["res://room.tscn"], engine=True) for way in ("value", "direct")},
        # A preloaded resource holds an object that preloads it, in another file's code or its own.
        # As the game ends, the object's PREDELETE still reads it, and nothing is left over (§6.6.3).
        **{f"closing_{way}": Program(folder("closing_circle"), [f"{way}.pet"], ["bye", "res://registry.tres"], engine=True)
           for way in ("indirect", "direct")},
        # The engine keeps another enemy longer than any script. Its PREDELETE then asks for a
        # resource that has gone, which is an error and no crash (§6.1.1).
        "closing_kept": Program(folder("closing_circle"), ["indirect.pet", "kept.gd"], ["bye", "res://registry.tres", "bye"],
            (("ObjectFreed", "depot.pet", 5),), engine=True),
        # Two resources can each ask Depot for the other, so neither can wait for it. The room has no
        # code, and stays for both. One that asks for itself as it goes gets an error (§6.6.3, §6.1.1).
        **{f"closing_{way}": Program({
            **folder("closing_pair"),
            "room.tscn": (HERE / "preload/room.tscn").read_text(encoding="utf-8"),
        }, [f"{way}.pet"], prints, faults, engine=True) for way, prints, faults in (
            ("both", ["res://room.tscn"] * 2, ()), ("alone", ["bye"], (("ObjectFreed", "depot.pet", 5),)))},
        # A task of a standalone .petk sleeps while only its node has the script. The body reads the
        # preloaded scene as it wakes, and so does the object in its frame as that goes, also after
        # the task is cancelled or the node freed. Then nobody holds the scene (§5.3.2, §6.6.3).
        "waiting_artifact": Program({
            **folder("waiting_artifact"),
            "room.tscn": (HERE / "preload/room.tscn").read_text(encoding="utf-8"),
        }, ["watch.gd"], [
            "asleep true", "woke res://room.tscn", "drop res://room.tscn", "resume false",
            "asleep true", "drop res://room.tscn", "cancel false",
            "asleep true", "free true", "drop res://room.tscn",
        ], engine=True),
        # The tag says itself what its text is, and writes to the item behind it meanwhile. The array
        # is shown as it was when that began (§4.1.2, §6.4.2).
        "tag_text": Program({"tag_text.pet": (HERE / "tag_text.pet").read_text(encoding="utf-8")},
            ["tag_text.pet"], ['[tag, "before"]', "tag after"], engine=True),
        "host_keys": Program(folder("host_keys"), ["watch.gd"], ["true false", "true false"], engine=True),
        # An error in `_to_string` ends whoever asked for the text, also of an array, and is told once.
        # The engine gets an empty text. An object still shows itself in its PREDELETE (§4.1.3, §4.2.2).
        "text_faults": Program(folder("text_faults"), ["watch.gd"], ["[]", "before last", "last", "counted counted", "counted"],
            (("IntDivByZero", "tags.pet", 7),) * 3 + (("HoldRefused", "tags.pet", 24),), engine=True),
        # The engine keeps an object whose code can ask for the config. No circle leads through the
        # config, which goes with all its members, and before the atlas that it reads (§6.6.3).
        "closing_outside": Program(folder("closing_outside"), ["watch.pet", "kept.gd"], ["ok", 'ok ["a"] atlas'], engine=True),
        # The node of a standalone .petk is gone. A closure that another one made still reads the scene,
        # and so does the object that one makes, through the slot of a class above it (§6.6.3).
        "nested_artifact": Program({
            **folder("nested_artifact"),
            "room.tscn": (HERE / "preload/room.tscn").read_text(encoding="utf-8"),
        }, ["watch.gd"], ["true res://room.tscn"] * 2 + ["false"], engine=True),
    }


def try_program(tool, name, program):
    files, nodes, prints, faults, engine = program
    if engine and isinstance(tool, Lean):
        return False, f"WAIT {name}: not built, as build-test does not know the members of the engine that it uses"
    made = tool.build({**scene(nodes), **files})
    report = "\n     ".join([f"     {name}:", *told(made)]) + "\n"
    if any(m.state == "invalid" for m in made.values()):
        return False, report + f"FAIL {name}: the source is legal, and is refused"
    if any(m.state != "done" for m in made.values()):
        return False, report + f"WAIT {name}: no program yet"
    if isinstance(tool, Lean):
        return False, report + f"WAIT {name}: it has programs, and only a game shows whether it prints {prints}"

    printed, said, ended = tool.play()
    errors = tuple((kind, script, int(line)) for kind, script, line in re.findall(
        r"ProgramError: (\w+)[^\n]*\n\s*at: [^\n]*\(res://([^\s():]*\.pet):(\d+)\)", said))
    # Any other error is one that the game should not have.
    right = ended and printed == prints and said.count("ERROR: ") == len(faults) and errors == faults
    wanted = f"{prints}" + (f" with {faults}" if faults else " without an error")
    return right, report + (f"ok   {name}: the game prints {wanted}" if right else f"FAIL {name}: the game does not print {wanted}:\n{said}")


def games(tool, programs):
    tool.project.parent.mkdir(parents=True, exist_ok=True)

    def play(item):
        with tempfile.TemporaryDirectory(dir=tool.project.parent, prefix=tool.project.name + "-") as folder:
            game = copy.copy(tool)
            game.project = pathlib.Path(folder, "game")
            return try_program(game, *item)

    with concurrent.futures.ThreadPoolExecutor(JOBS) as pool:
        yield from pool.map(play, programs.items())


def press(tool):
    accepted, programs = 0, pressure()
    results = (try_program(tool, *item) for item in programs.items()) if isinstance(tool, Lean) else games(tool, programs)
    for right, report in results:
        accepted += right
        print(report, flush=True)
    print(f"{accepted} of {len(programs)} accepted")
    return int(accepted < len(programs))


def main():
    options = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    options.add_argument("entry", choices=("lean", "godot"))
    options.add_argument("--exe")
    options.add_argument("--pressure", action="store_true")
    given = options.parse_args()
    tool = (Lean if given.entry == "lean" else Godot)(given.exe)
    if given.pressure:
        return press(tool)
    account(tool)
    if given.entry == "lean":
        names_lean(tool)
    else:
        names_godot(tool)
        outside_godot(tool)
        binary_godot(tool)
    print(f"{failures} failed")
    return int(failures > 0)


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    sys.exit(main())
