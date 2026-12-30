"""Whether tests/cases/steps.py notices what is wrong with what Godot shows, without Godot.

    python tests/tools/test_steps.py
"""

import argparse
import contextlib
import importlib
import io
import json
import pathlib
import re
import sys
import tempfile
import unittest
from unittest import mock

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
import check_all


def runner():
    """tests/cases/steps.py with the run.py beside it, which no other test may get by its name."""
    with mock.patch.dict(sys.modules), mock.patch.object(sys, "path", [str(ROOT / "tests/cases"), *sys.path]):
        for name in ("index", "run", "states", "artifact", "project_jobs"):
            sys.modules.pop(name, None)
        module = importlib.import_module("steps")
    module.run.index = module.index
    return module


STEPS = runner()
MAIN = b"""extends RefCounted
# far(1) in a comment
func far(n: int) -> int:
	return 1 / n
func go() -> void:
	print(far(0))
	print(few[-1]\\
		[near(few)])
"""
TOWER = b"class_name Tower\n\nfunc top() -> int:\n\treturn floors[9]\n"
KEY = "ch9/tower.pet | a title"
AT = "res://p/ch9/tower/tower.pet"


def project(*files):
    return STEPS.run.Project("ch9/tower", [STEPS.run.File(path, text, 1, path) for path, text in (("lib/item.pet", b"class_name Item\n"), *files)], [])


ONE = project(("tower.pet", MAIN))
TWO = project(("main.pet", MAIN), ("tower.pet", TOWER))


def case(*steps, key=KEY):
    return STEPS.Case(key, ["9.1"], "ch9/tower", "tower.pet", "ch9/tower.pet", 1, [("new", []), *steps])


def said(*steps, **more):
    return {"steps": [[], *steps], "released": [], "left": 0, "nodes": 0, "layers": 0, **more}


def error(text, file=AT, line=4):
    return ["error", text, file, line]


def show(text):
    return ["print", text + "\n"]


class Places(unittest.TestCase):
    def wrong(self, wanted, *got, project=ONE, path="tower.pet"):
        return STEPS.judge(case(("call go()", wanted)), said(list(got)), STEPS.Source(project, path))

    def test_line_of_the_piece(self):
        wanted = ["1", "! IntDivByZero at `1 / n`", "2"]
        self.assertEqual(self.wrong(wanted, show("1"), error("ProgramError: IntDivByZero"), show("2")), [])
        self.assertEqual(self.wrong(["! ? at `1 / n`"], error("ProgramError: IntDivByZero: with a text")), [])
        for got in (error("ProgramError: IntDivByZero", line=6), error("ProgramError: CallDepth")):
            with self.subTest(got):
                self.assertEqual(len(self.wrong(wanted, show("1"), got, show("2"))), 1)

    def test_a_split_statement_has_two_lines(self):
        wanted, text = ["! IndexOutOfRange at `few[-1]`"], "ProgramError: IndexOutOfRange"
        self.assertEqual(self.wrong(wanted, error(text, line=7)), [])
        self.assertIn("[near(few)])", self.wrong(wanted, error(text, line=8))[0])

    def test_neither_a_comment_nor_a_declaration_is_the_piece(self):
        source = STEPS.Source(ONE, "tower.pet")
        self.assertEqual(source.piece("far(0)"), (AT, 6))
        self.assertIsNone(source.piece("far(1)"))
        self.assertIsNone(source.piece("far(n: int)"))

    def test_piece_in_another_file(self):
        wanted, text = ["! IndexOutOfRange at `floors[9]`"], "ProgramError: IndexOutOfRange"
        self.assertEqual(self.wrong(wanted, error(text, "res://tower.pet"), project=TWO, path="main.pet"), [])
        for file in ("res://main.pet", "tower.pet", "res://other/tower.pet", AT):
            with self.subTest(file):
                self.assertEqual(len(self.wrong(wanted, error(text, file), project=TWO, path="main.pet")), 1)

    def test_error_without_a_place(self):
        text = "ProgramError: IntDivByZero at tower.pet:4 (script.Tower.func.go)"
        for file, line in (("", 0), (AT, 0), (AT, -1), (AT, 99), ("core/variant/variant_utility.cpp", 4)):
            with self.subTest(file=file, line=line):
                self.assertIn("no line of the program", self.wrong(["! IntDivByZero at `1 / n`"], error(text, file, line))[0])

    def test_steps_that_are_not_told(self):
        self.assertEqual(STEPS.judge(case(("frame", []), ("frame", [])), said([]), STEPS.Source(ONE, "tower.pet")), ["2 steps are taken, not 3"])


class Reports(unittest.TestCase):
    TREE = 'Parameter "data.tree" is null.'

    def wrong(self, *got, key=KEY, **more):
        return STEPS.judge(case(("call go()", ["1"]), key=key), said([*got, show("1")], **more), STEPS.Source(ONE, "tower.pet"))

    def test_other_errors(self):
        for text in (self.TREE, "the run of script.A.func.go did what admission rules out (a stop without a stop arm, or a park in sync(i)) and is dropped",
                     "There is no script of res://p/a.pet.", "Invalid call. Nonexistent function 'go' in base 'RefCounted'."):
            with self.subTest(text):
                self.assertIn(text, self.wrong(error(text, "scene/main/node.h"))[0])
                self.assertIn(text, self.wrong(released=[show("drop a"), error(text, "scene/main/node.h")])[0])
        self.assertEqual(self.wrong(released=[show("drop a")]), [])
        self.assertEqual(len(self.wrong(["to stderr", "a warning"])), 1)

    def test_listed_error_of_one_case(self):
        listed = error(self.TREE, "scene/main/node.h")
        with mock.patch.object(STEPS, "ENGINE", {(KEY, self.TREE): "the engine says it"}):
            self.assertEqual(self.wrong(listed), [])
            self.assertEqual(len(self.wrong(error(self.TREE + " Really.", "scene/main/node.h"))), 2)
            self.assertIn("not reported", self.wrong()[0])
            self.assertEqual(len(self.wrong(listed, key="ch9/tower.pet | another")), 1)

    def test_what_is_left(self):
        self.assertEqual(self.wrong(left=2, nodes=1), ["2 objects are left", "1 nodes are left outside the tree"])
        self.assertTrue(self.wrong(layers=1))


class Ends(unittest.TestCase):
    """What Godot writes and how it ends, in place of launch()."""

    OVER = STEPS.OVER + "\n"
    GOOD = "Godot ends with 0"
    BOTH = [{"begin": "a"}, {"case": "a"}, {"begin": "b"}, {"case": "b"}]

    def play(self, *runs, cases=2, kept=()):
        """Each run is the lines that the host writes, stdout, stderr and how Godot ends."""
        left = iter(runs)

        def launch(godot, folder, name, *arguments, told, **options):
            lines, out, err, why = next(left)
            told.write_text("".join(json.dumps(line) + "\n" for line in lines), encoding="utf-8")
            return why, f"early\n{out}", err

        with (tempfile.TemporaryDirectory(dir=ROOT / "build") as folder, mock.patch.object(STEPS, "launch", launch),
              mock.patch.object(STEPS, "KEPT", {"a": (kept, "a static variable")})):
            seen, amiss = STEPS.play([(case(key=key), f"{AT}k") for key in ("a", "b")[:cases]], "godot", pathlib.Path(folder), "alone")
        self.assertIsNone(next(left, None))
        return seen, amiss

    def test_what_comes_behind_the_last_case(self):
        self.assertEqual(self.play((self.BOTH, self.OVER, self.OVER, self.GOOD))[1], [])
        leaked = self.OVER + "WARNING: 2 ObjectDB instances were leaked at exit.\n   at: cleanup (core/object/object.cpp:2609)\n"
        for name, end, shown in (("late", (self.OVER + "drop a\n", self.OVER, self.GOOD), "printed only as Godot ends: drop a"),
                                 ("leak", (self.OVER, leaked, self.GOOD), "2 ObjectDB instances were leaked"),
                                 ("error", (self.OVER, self.OVER + "ERROR: ProgramError: ObjectFreed\n", self.GOOD), "ProgramError: ObjectFreed"),
                                 ("crash", (self.OVER, self.OVER, "Godot ends with -11"), "-11"),
                                 ("hangs", ("", "", "no end after 30 s"), "no end after 30 s"),
                                 ("quits", ("", "", self.GOOD), "does not come to the end")):
            with self.subTest(name):
                seen, [what] = self.play((self.BOTH, *end))
                self.assertIn(shown, what)
                self.assertFalse(any("exit" in told for told in seen.values()))
                seen, amiss = self.play((self.BOTH[:2], *end), cases=1)
                self.assertEqual(amiss, [])
                self.assertIn(shown, STEPS.judge(case(key="a"), said(exit=seen["a"]["exit"]), STEPS.Source(ONE, "tower.pet"))[0])

    def test_listed_lines_have_to_come(self):
        for late, wrong in (("drop a\n", 0), ("", 1), ("drop a\ndrop a\n", 1)):
            with self.subTest(late):
                self.assertEqual(len(self.play((self.BOTH, self.OVER + late, self.OVER, self.GOOD), kept=("drop a",))[1]), wrong)

    def test_a_case_that_is_not_loaded_keeps_nothing(self):
        lines = [{"begin": "a"}, {"case": "a", "not loaded": []}, *self.BOTH[2:]]
        self.assertEqual(self.play((lines, self.OVER, self.OVER, self.GOOD), kept=("drop a",))[1], [])

    def test_a_case_that_ends_godot(self):
        seen, amiss = self.play((self.BOTH[:1], "", "", "Godot ends with -11"), (self.BOTH[2:], self.OVER, self.OVER, self.GOOD))
        self.assertEqual((seen, amiss), ({"a": {"ended": "Godot ends with -11"}, "b": {"case": "b"}}, []))
        self.assertEqual(STEPS.judge(case(key="a"), seen["a"], None), ["Godot ends with -11"])

    def test_no_case_begins(self):
        seen, _ = self.play(([], "", "the extension is not there", "Godot ends with 1"))
        self.assertTrue(all("the extension is not there" in told["ended"] for told in seen.values()))


class Parts(unittest.TestCase):
    def test_which_cases_run_as_scripts_of_the_project(self):
        part = "res://p/a.pet does not load: it is a part of a program, and runs only with the other parts"
        alone = "res://p/a.pet does not load: it takes rows of res://lib/item.pet, and is loaded by itself"
        played = []

        def play(some, godot, folder, name):
            played.append([path for _, path in some])
            told = {c.key: {"not loaded": [error(said)]} if path.endswith("k") and (said := {"a": part, "b": alone}.get(c.key)) else said_ for c, path in some}
            return told, []

        said_ = said()
        some = [case(key=key) for key in "abc"]
        with mock.patch.multiple(STEPS, play=play, build=lambda *args: {("ch9/tower", "tower.pet"): None}):
            waits, seen, _ = STEPS.attempt("one", [ONE], some, "godot", ROOT / "build")
            self.assertEqual(played, [[f"res://.godot/petrichor/{AT[6:]}k"] * 3, [AT]])
            self.assertEqual((list(waits), list(seen)), (["b"], ["a", "c"]))
            self.assertIn("is loaded by itself", waits["b"])
            played.clear()
            STEPS.attempt("one", [TWO], some[:2], "godot", ROOT / "build")
            self.assertEqual(played, [[], ["res://tower.pet"], ["res://tower.pet"]])


class Totals(unittest.TestCase):
    """The log and the states of a run with made-up results, as tools/check_all.py reads them."""

    def check(self, change=lambda *found: None):
        def attempt(name, programs, some, godot, work):
            waits, seen, amiss = {}, {}, []
            for c in some:
                if any(step == "release build" for step, _ in c.steps):
                    waits[c.key] = f"{STEPS.UNWRITTEN}: release build"
                else:
                    seen[c.key] = {"right": True}
            change(name, waits, seen, amiss)
            return waits, seen, amiss

        given = argparse.Namespace(godot="godot", only=None, apart=False, write=self.folder / "steps.states", against=None, accept=False)
        log = io.StringIO()
        gaps = self.folder / "gaps.txt"
        gaps.write_text("# The numbers.\n\n## steps\n", encoding="utf-8")
        with (mock.patch.object(STEPS.states, "GAPS", gaps), mock.patch.multiple(STEPS, attempt=attempt, judge=lambda case, said, source: [] if said["right"] else ["wrong"]),
              contextlib.redirect_stdout(log)):
            code = STEPS.check(given, self.folder)
        (self.folder / "steps.log").write_text(log.getvalue(), encoding="utf-8")
        return code, list(check_all.observations(self.folder, "steps", print).elements())

    def setUp(self):
        self.folder = pathlib.Path(self.enterContext(tempfile.TemporaryDirectory(dir=ROOT / "build")))

    def test_only_unwritten_steps_pass(self):
        self.assertEqual(self.check(), (0, []))
        states = (self.folder / "steps.states").read_text(encoding="utf-8")
        self.assertIn(f"{STEPS.UNWRITTEN}: release build | ch4/order.pet | ", states)
        self.assertNotRegex(states, re.compile(rf"\| (?:{STEPS.index.ADDRESS}|{STEPS.index.GODOT})[ :]"))
        written = STEPS.cases({p.name: p for p in STEPS.run.cases()})
        self.assertEqual(check_all.checked_marks(self.folder, "steps"), dict.fromkeys((c.key for c in written), 1))

    def test_gaps_have_to_be_recorded(self):
        def lacks(name, waits, seen, amiss):
            for key in list(seen)[:2]:
                del seen[key]
                waits[key] = "no program: [unsupported] The compiler does not support this yet."

        self.assertEqual(self.check(lacks)[0], 1)
        gaps = STEPS.states.gaps
        with mock.patch.object(STEPS.states, "gaps", lambda run, now, accept: gaps(run, now, True)):
            self.assertEqual(self.check(lacks)[0], 0)
        self.assertRegex((self.folder / "gaps.txt").read_text(encoding="utf-8"), r"(?m)^ +\d+ The compiler does not support this yet\.$")

    def test_each_failure_counts(self):
        def wrong(name, waits, seen, amiss):
            seen[next(iter(seen))] = {"right": False}

        def interrupted(name, waits, seen, amiss):
            seen[next(iter(seen))] = {"right": False, "ended": "Godot ends with -11"}

        def stopped(name, waits, seen, amiss):
            key, _ = seen.popitem()
            waits[key] = "not loaded: a reason"

        def ended(name, waits, seen, amiss):
            amiss.append(f"{name}, process 1: Godot ends with -11")

        for change, state in ((wrong, "whole, wrong | "), (interrupted, "whole, wrong: Godot ends with -11 | "), (stopped, "not loaded: a reason | "), (ended, "too much | ")):
            with self.subTest(change.__name__):
                code, reported = self.check(change)
                self.assertEqual(code, 1)
                self.assertTrue(reported)
                self.assertTrue(all(line.startswith(state) for line in reported))


if __name__ == "__main__":
    unittest.main()
