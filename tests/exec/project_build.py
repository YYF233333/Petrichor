"""Build projects of several scripts, and look for what one script takes from another.

    python tests/exec/project_build.py lean [--exe BUILD_TEST] [--pressure]
    python tests/exec/project_build.py godot [--exe GODOT] [--pressure]

lean    runs what `lake build build-test` makes (lean/BuildTest.lean). It compiles as the editor
        does, but it has its own small table of engine classes, so this says nothing of what C++
        hands over.
godot   builds through the editor (--build-solutions) and plays the result. Needs `scons library`.

--pressure takes legal programs that need the code of another script instead. One is accepted
only when a game prints what the spec gives. Until then the run ends with 1 and says how far each
one came.
"""

import argparse
import itertools
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
from typing import NamedTuple

from run import GODOT, ROOT, copy_project

ROOT = pathlib.Path(ROOT)
HERE = ROOT / "tests" / "exec" / "project_build"
CASES = ROOT / "tests" / "cases"
PENDING = ROOT / "tests" / "core-e" / "pending"
FRAMES = 8


class Made(NamedTuple):
    state: str  # "done", "invalid" or "unsupported", or "no file" where the editor wrote none
    errors: list  # "res://path:line:column: message"
    program: object  # What two builds of one script are compared by.


def in_source(errors):
    """Those that say something against the source, and not that the compiler cannot do it yet."""
    return [e for e in errors if not re.match(r"res://[^:]*(:\d+:\d+)?: \[unsupported\] ", e)]


class Lean:
    def __init__(self, exe):
        self.exe = pathlib.Path(exe or ROOT / "lean" / ".lake" / "build" / "bin" / ("build-test.exe" if sys.platform == "win32" else "build-test")).resolve()
        if not self.exe.is_file():
            raise SystemExit(f"{self.exe} is not there: `lake build build-test` in lean/ makes it")

    def build(self, files):
        """Gives the compiler the files in their order here."""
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
        said = subprocess.run([self.exe, "--headless", "--path", self.project, *arguments], timeout=600, capture_output=True, encoding="utf-8", errors="replace")
        return said.returncode, said.stdout + said.stderr

    def build(self, files):
        shutil.rmtree(self.project, ignore_errors=True)
        copy_project(self.project)
        write(self.project, files)
        code, said = self.run("--build-solutions", "--quit")
        made = {}
        for name in files:
            if not name.endswith(".pet"):
                continue
            artifact = self.project / ".godot" / "petrichor" / (name + "k")
            data = artifact.read_bytes() if artifact.is_file() else b""
            # src/adapter/build.h: an artifact without a program has its errors behind this line.
            if data.startswith(b"none\n"):
                errors = re.split(r"\n(?=res://)", data.decode(errors="replace").removeprefix("none\n"))
                made[name] = Made("invalid" if in_source(errors) else "unsupported", errors, None)
            else:
                made[name] = Made("done", [], data) if data else Made("no file", [said], None)
        if (code == 0) != all(m.state == "done" for m in made.values()):
            raise SystemExit(f"--build-solutions ended with {code}, which does not fit {[(n, m.state) for n, m in made.items()]}:\n{said}")
        return made

    def play(self, nodes):
        """What a scene with a node for each of the scripts says in its first frames, and whether
        the game came to its end."""
        text = f"[gd_scene load_steps={len(nodes) + 1} format=3]\n\n"
        text += "".join(f'[ext_resource type="Script" path="res://{name}" id="{i}"]\n' for i, name in enumerate(nodes))
        text += '\n[node name="Main" type="Node"]\n'
        text += "".join(f'\n[node name="N{i}" type="Node" parent="."]\nscript = ExtResource("{i}")\n' for i, _ in enumerate(nodes))
        write(self.project, {"main.tscn": text})
        code, said = self.run("--quit-after", str(FRAMES), "res://main.tscn")
        return said + f"\nthe game ended with {code}", code == 0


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
        said, ended = tool.play([path for i, path in enumerate(project, 1) for _ in range(i)])
        check(ended, "names: the game comes to its end", said)
        numbers = [int(line) for line in said.splitlines() if re.fullmatch(r"\d+", line.strip())]
        for i, (path, (_, first)) in enumerate(project.items(), 1):
            check([numbers.count(n) for n in first] == [i] * len(first), f"names: each node with {path} ({i}) counts {first} for itself", said)


# Names that something other than a .pet script has (§2.1.1.2).


def outside_godot(tool):
    """An autoload and two GDScript classes have names that scripts take too. Each error is said of
    its own script, and the one without an error runs."""
    settings = (ROOT / "tests" / "exec" / "project" / "project.godot").read_text(encoding="utf-8")
    refused = {
        "music.pet": ("class_name Music\nextends Node\n", "1:12"),
        # The GDScript with the name comes first by its path, and then last.
        "early.pet": ("class_name Early\nextends Node\n", "1:12"),
        "late.pet": ("class_name Late\nextends Node\n", "1:12"),
        "wrong.pet": ('extends Node\n\nvar volume: int = "loud"\n', "3:19"),
    }
    made = tool.build({
        "project.godot": settings + '\n[autoload]\n\nMusic="*res://player.gd"\n',
        "player.gd": "extends Node\n",
        "a.gd": "class_name Early\nextends Node\n",
        "z.gd": "class_name Late\nextends Node\n",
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
        said, ended = tool.play(["volume.pet"])
        check(ended and "\n42\n" in said.replace("\r", ""), "outside: and it runs", said)


# Programs that need the code of another script.


def pressure():
    """name -> its scripts, the one that a node gets, and what the game prints. The programs are
    those of the cases, and only get a `_ready` that starts them."""
    pending = {name: (PENDING / f"{name}.pet").read_text(encoding="utf-8") for name in ("dispatch", "child")}
    shared, parent = ((HERE / name).read_text(encoding="utf-8") for name in ("shared.pet", "parent.pet"))
    _, look, _ = savings()
    return {
        # Only a type comes from the other script, and none of its code runs (§2.3.5).
        "type": (
            {"parent.pet": parent,
             "holder.pet": "extends Node\n\nvar held: Parent? = null\n\nfunc has(p: Parent?) -> bool:\n\treturn p != null\n\nfunc _ready() -> void:\n\tprint(1 if has(held) else 2)\n"},
            "holder.pet", ["2"]),
        # grow adds the 4 of secret() to the first balance, 0 (account.pet). Purse is there to read it.
        "account": (
            {"account.pet": (CASES / "lib" / "account.pet").read_text(encoding="utf-8"),
             "look.pet": "extends Node" + look + "\nclass Purse extends Savings:\n\tfunc count() -> int:\n\t\tgrow()\n\t\treturn balance\n\nfunc _ready() -> void:\n\tprint(Purse.new().count())\n"},
            "look.pet", ["4"]),
        # results.txt, dispatch: hp 10 gives 9 by Enemy's own default and then 6, together 15.
        "dispatch": (
            {"shared.pet": shared,
             "strike.pet": "extends Node\n\n" + pending["dispatch"] + "\nfunc _ready() -> void:\n\tvar foe := Enemy.new()\n\tprint(strike(foe))\n\tprint(foe.hp)\n\tfoe.free()\n"},
            "strike.pet", ["15", "6"]),
        # results.txt, child: Child's hurt gives half of 5 to Parent's, and Shield keeps 2 of 5.
        "child": (
            {"parent.pet": parent,
             "child.pet": pending["child"] + "\nfunc _ready() -> void:\n\tprint(twice(5))\n\tvar shield := Shield.new()\n\tprint(shield.absorb(5))\n\tshield.free()\n"},
            "child.pet", ["8", "2"]),
    }


def press(tool):
    accepted, programs = 0, pressure()
    for name, (files, start, prints) in programs.items():
        made = tool.build(files)
        print(f"     {name}:", *told(made), sep="\n     ")
        if any(m.state == "invalid" for m in made.values()):
            print(f"FAIL {name}: the source is legal, and is refused")
        elif any(m.state != "done" for m in made.values()):
            print(f"WAIT {name}: no program yet")
        elif isinstance(tool, Lean):
            print(f"WAIT {name}: it has programs, and only a game shows whether it prints {prints}")
        else:
            said, ended = tool.play([start])
            right = ended and [line.strip() for line in said.splitlines() if re.fullmatch(r"-?\d+", line.strip())] == prints and "ProgramError" not in said
            accepted += right
            print(f"ok   {name}: the game prints {prints}" if right else f"FAIL {name}: the game does not print {prints}:\n{said}")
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
    print(f"{failures} failed")
    return int(failures > 0)


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    sys.exit(main())
