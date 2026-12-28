"""Offline checks for tools/check_all.py. Run with python -B tests/tools/test_check_all.py."""

import contextlib
import io
import json
import os
import pathlib
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
import check_all as checks


def invoke(*args):
    log = io.StringIO()
    with patch.object(sys, "argv", ["check_all.py", *args]), contextlib.redirect_stdout(log), contextlib.redirect_stderr(log):
        try:
            code = checks.main()
        except SystemExit as end:
            code = end.code
    return code, log.getvalue()


class CheckAll(unittest.TestCase):
    def setUp(self):
        (ROOT / "build").mkdir(exist_ok=True)
        self.root = pathlib.Path(self.enterContext(tempfile.TemporaryDirectory(dir=ROOT / "build")))
        self.enterContext(patch.object(checks, "ROOT", self.root))

    def test_tree_reads_disk_without_changing_the_index(self):
        repo = self.root / ".git"
        with patch.dict(os.environ, GIT_DIR=str(repo), GIT_WORK_TREE=str(self.root), GIT_INDEX_FILE=str(repo / "index")):
            checks.git("init", "--quiet")
            (self.root / "seed.py").touch()
            checks.git("add", "seed.py")
            checks.git("-c", "user.name=Test", "-c", "user.email=test@example.org", "-c", "core.hooksPath=none",
                       "commit", "--no-gpg-sign", "-qm", "Seed")
            added = self.root / "new.py"
            added.write_text("staged", encoding="utf-8")
            checks.git("add", "new.py")
            checks.git("update-index", "--assume-unchanged", "seed.py")
            index = (repo / "index").read_bytes()
            added.write_text("edited on disk", encoding="utf-8")
            (self.root / "seed.py").write_text("changed", encoding="utf-8")
            (self.root / "untracked.py").touch()
            tree = checks.tree()
            self.assertEqual((repo / "index").read_bytes(), index)
            self.assertEqual(checks.git("ls-tree", "--name-only", tree), "new.py\nseed.py")
            self.assertEqual(checks.git("show", f"{tree}:new.py"), "edited on disk")
            self.assertEqual(checks.git("show", f"{tree}:seed.py"), "changed")

    def compare(self, old, new, *flags, **metadata):
        folder = pathlib.Path(self.enterContext(tempfile.TemporaryDirectory(dir=self.root)))
        previous, self.runs = folder / "before", folder / "check"
        previous.mkdir()
        before, after = "a" * 40, "b" * 40

        def write(folder, name, step):
            code, *files = step
            for suffix, text in zip(("log", "states"), files):
                (folder / f"{name}.{suffix}").write_text(text, encoding="utf-8")
            return code

        def chain(item, folder, *args):
            return {name: write(folder, name, new[name]) for name, _ in item}

        record = {"tree": before, "tree at the end": before, "not in git": [], "not run": [],
                  "steps": {name: write(previous, name, step) for name, step in old.items()}, **metadata}
        (previous / "result.json").write_text(json.dumps(record), encoding="utf-8")
        git = lambda cmd, *args: "" if cmd == "ls-files" else after
        with patch.multiple(checks, RUNS=self.runs, git=git, tree=lambda: after, chain=chain):
            code, log = invoke("--godot", "unused", "--only", ",".join(new), "--against", str(previous), *flags)
            self.assertNotIn("unrecognized arguments", log)
            self.assertEqual(invoke("--verify")[0], 1)
            return code, log

    def test_partial_run_keeps_the_original_status(self):
        self.assertEqual(self.compare({"grey": (0, "")}, {"grey": (0, "")})[0], 1)
        self.assertEqual(self.compare({"grey": (0, "")}, {"grey": (0, "")}, "--fail-on-regression")[0], 0)

    def test_verify_across_new_year(self):
        tree = "a" * 40
        full = dict.fromkeys(checks.STEPS, 0)

        midnight = 1_798_761_600  # 2027-01-01 UTC

        def record(stamp, offset, steps, *, copied=False):
            folder = self.root / f"{stamp}-{tree[:10]}"
            folder.mkdir()
            result = {"tree": tree, "tree at the end": tree, "not in git": [], "steps": steps}
            if copied:
                result["finished_ns"] = (midnight + offset) * 1_000_000_000
            path = folder / "result.json"
            path.write_text(json.dumps(result), encoding="utf-8")
            modified = midnight if copied else midnight + offset
            os.utime(path, (modified, modified))

        with patch.multiple(checks, RUNS=self.root, git=lambda *args: tree):
            record("1231-235959", -1, full)
            record("0101-000001", 1, {"compile": 1})
            code, log = invoke("--verify")
            self.assertEqual(code, 1)
            self.assertIn("0101-000001", log)
            self.assertIn("compile failed", log)
            record("20270101-000002", 2, full, copied=True)
            record("20270101-000003", 3, {"compile": 0}, copied=True)
            code, log = invoke("--verify")
            self.assertEqual(code, 0)
            self.assertIn("0101-000002", log)
            record("20270101-000004", 4, {"compile": 1}, copied=True)
            self.assertEqual(invoke("--verify")[0], 1)

    def test_removing_an_old_failure_does_not_clear_the_others(self):
        old = {"texts": (1, "no text for x, y\n2 texts of 2 codes\n"), "cold": (0, "")}
        new = {"texts": (1, "no text for y\n3 texts of 3 codes\n")}
        self.assertEqual(self.compare(old, new, "--fail-on-regression")[0], 0)
        record = json.loads(next(self.runs.glob("*/result.json")).read_text(encoding="utf-8"))
        self.assertIn("finished_ns", record)
        self.assertEqual(record["steps"], {"texts": 1})
        self.assertIn("cold", record["not run"])

    def test_new_failure(self):
        for name, success, failure in (("cold", "ok", "failed"),
                                       ("compiler-tests", "[doctest] Status: SUCCESS!", "test.cpp:2: FATAL ERROR: test case CRASHED: SIGABRT")):
            with self.subTest(name=name):
                code, log = self.compare({name: (0, success)}, {name: (1, failure)}, "--fail-on-regression")
                self.assertEqual(code, 3)
                self.assertIn(name, log)

    def test_repeated_text_failure_needs_the_actual_difference(self):
        def page(diff):
            return {"texts": (1, diff + "tests/front/texts.txt does not have these texts.\n1 texts of 1 codes\n")}

        first = "--- tests/front/texts.txt\n+++ these texts\n-before\n+after\n"
        old = page(first)
        self.assertEqual(self.compare(old, old, "--fail-on-regression")[0], 0)
        self.assertEqual(self.compare(old, page(first + "+extra\n"), "--fail-on-regression")[0], 3)
        self.assertEqual(self.compare(page(""), page(""), "--fail-on-regression")[0], 2)

    def test_second_occurrence_of_the_same_assertion(self):
        error = "test.cpp:7: ERROR: CHECK failed\n  logged: name := project\n"
        end = "[doctest] Status: FAILURE!\n"
        old = {"compiler-tests": (1, error + end)}
        new = {"compiler-tests": (1, error * 2 + end)}
        self.assertEqual(self.compare(old, new, "--fail-on-regression")[0], 3)
        diff = next(self.runs.glob("*/changes.txt")).read_text(encoding="utf-8")
        self.assertIn("+ test.cpp:7:", diff)

    def test_second_report_at_one_place_in_the_editor(self):
        end = "random: exit 0\nrandom: 40 scenes and 0 resources compared, without 0 inner ones that are data\n"
        for line in ("ring: only in the editor: a.pet:3: mismatch at `x`: Expected \"int\", found \"String\".\n",
                     "ring: amiss: ERROR: 2 resources still in use at exit (run with --verbose for details).\n"):
            with self.subTest(line):
                once, twice = ({"editor-real": (1, line * times + end)} for times in (1, 2))
                self.assertEqual(self.compare(once, once, "--fail-on-regression")[0], 0)
                self.assertEqual(self.compare(once, twice, "--fail-on-regression")[0], 3)
                self.assertEqual(self.compare(twice, once, "--fail-on-regression")[0], 0)

    def test_dropped_case_marks_count_as_regression(self):
        old_log = "all  1  0  1  0  0\n2 programs, 0 without marks; 0 errors too much, 0 gaps\n"
        old = {"cases": (1, old_log, "found | ch2/keep\nmissed | ch2/fix\n")}
        fixed = {"cases": (0, "all  2  0  0  0  0\n2 programs, 0 without marks; 0 errors too much, 0 gaps\n", "found | ch2/keep\nfound | ch2/fix\n")}
        self.assertEqual(self.compare(old, fixed, "--fail-on-regression")[0], 0)

        unplugged_red = {"cases": (1, "all  0  0  1  0  0\n1 programs, 0 without marks; 0 errors too much, 0 gaps\n", "missed | ch2/fix\n")}
        self.assertEqual(self.compare(old, unplugged_red, "--fail-on-regression")[0], 3)
        diff = next(self.runs.glob("*/changes.txt")).read_text(encoding="utf-8")
        self.assertIn("+ dropped | ch2/keep", diff)

        unplugged_green = {"cases": (0, "all  1  0  0  0  0\n1 programs, 0 without marks; 0 errors too much, 0 gaps\n", "found | ch2/keep\n")}
        self.assertEqual(self.compare(old, unplugged_green, "--fail-on-regression")[0], 3)

    def steps(self, code, *states, right=None, tail="what this run cannot notice:\n  - more\n"):
        """A run of tests/cases/steps.py that came to these states, and says that it did."""
        kinds = [state.partition(" | ")[0].partition(": ")[0] for state in states]
        ended, unwritten = kinds.count("too much"), kinds.count("a step that is not written yet")
        right, wrong = kinds.count("whole") if right is None else right, kinds.count("whole, wrong")
        cases = len(states) - ended
        log = (f"wrong: something\n\n{cases} cases with steps in 9 programs\n  {right + wrong} run, {right} give what they should, {wrong} do not\n"
               f"  {cases - kinds.count('whole') - wrong} are not run, {unwritten} of them for a step that is not written yet\n"
               f"  {ended} processes of several cases end as they should not\n\nwhat was seen as it should be: 7 lines\n{tail}")
        return {"steps": (code, log, "".join(state + "\n" for state in states))}

    def test_cases_with_steps(self):
        good, wrong, waits = "whole | ch4/a.pet | one", "whole, wrong | ch4/a.pet | two", "not loaded: a reason | ch4/b.pet | three"
        unwritten, ended = "a step that is not written yet: release build | ch4/order.pet | four", "too much | group 1, process 1 of 2 cases: Godot ends with -11"
        skipped = "a step that is not written yet: release build | ch4/a.pet | one"
        old = self.steps(1, good, wrong, waits, unwritten)
        for name, new, wanted, shown in (
            ("the same", old, 0, "steps: 0 added, 0 removed"),
            ("repaired", self.steps(0, good, wrong.replace(", wrong", ""), "whole | ch4/b.pet | three", unwritten), 0, ""),
            ("another reason", self.steps(1, good, wrong, waits.replace("a reason", "another"), unwritten), 3, "+ not loaded: another | ch4/b.pet | three"),
            ("a process", self.steps(1, good, wrong, waits, unwritten, ended), 3, "+ " + ended),
            ("became unwritten", self.steps(1, skipped, wrong, waits, unwritten), 3, "ch4/a.pet | one"),
            ("a dropped failure", self.steps(1, good, waits, unwritten), 3, "+ dropped | ch4/a.pet | two"),
            ("all but one dropped", self.steps(0, good), 3, "+ dropped | ch4/order.pet | four"),
        ):
            with self.subTest(name):
                code, log = self.compare(old, new, "--fail-on-regression")
                self.assertEqual(code, wanted)
                diff = max(self.runs.glob("*/changes.txt"), key=lambda path: path.stat().st_mtime_ns).read_text(encoding="utf-8")
                self.assertIn(shown, diff)
        self.assertEqual(self.compare(self.steps(1, good, wrong, ended), self.steps(1, good, wrong), "--fail-on-regression")[0], 0)

        self.assertEqual(self.compare(self.steps(0, good), self.steps(0, skipped), "--fail-on-regression")[0], 3)

    def test_steps_without_whole_evidence(self):
        states = "whole | ch4/a.pet | one", "whole, wrong | ch4/a.pet | two"
        old = self.steps(1, *states)
        (code, log, listed) = old["steps"]
        for name, new in (("no totals", (code, "Traceback\n", listed)), ("ends behind the totals", self.steps(1, *states, tail="Traceback\n")["steps"]),
                          ("other counts", self.steps(1, *states, right=2)["steps"]), ("no states", (code, log))):
            with self.subTest(name):
                self.assertEqual(self.compare(old, {"steps": new}, "--fail-on-regression")[0], 2)

    def test_cannot_compare(self):
        summary = "all  0  0  2  0  0\n2 programs, 0 without marks; 0 errors too much, 0 gaps\n"
        cases = {"cases": (1, summary, "missed | first\nmissed | second\n")}
        for old, new, metadata, reason in (
            ({}, {"cold": (0, "")}, {}, "cold"),
            ({"cold": (0,)}, {"cold": (0, "")}, {}, "cold.log"),
            ({"cold": (0, "")}, {"cold": (0, "")}, {"tree at the end": "c" * 40}, "changed"),
            ({"cold": (0, "")}, {"cold": (0, "")}, {"not in git": ["new.py"]}, "new.py"),
            ({"cold": (1, "failure")}, {"cold": (1, "failure")}, {}, "cold"),
            (cases, {"cases": (1, summary, "missed | first\n")}, {}, "cases.states"),
            (cases, {"cases": (1, "the program ended in test\n" + summary, "")}, {}, "cases.log"),
            (cases, cases, {"not run": None}, "result.json"),
        ):
            with self.subTest(reason=reason):
                code, log = self.compare(old, new, "--fail-on-regression", **metadata)
                self.assertEqual(code, 2)
                self.assertIn(reason, log)


if __name__ == "__main__":
    unittest.main()
