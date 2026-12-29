"""Whether tests/cases/run.py notices each change in the reports that recovery.txt records.

    python tests/tools/test_cases.py
"""

import collections
import importlib
import importlib.util
import pathlib
import sys
import unittest
from unittest import mock

ROOT = pathlib.Path(__file__).resolve().parents[2]


def runner():
    """tests/cases/run.py, which no other test may get by its name."""
    with mock.patch.dict(sys.modules), mock.patch.object(sys, "path", [str(ROOT / "tests/cases"), *sys.path]):
        spec = importlib.util.spec_from_file_location("cases_run", ROOT / "tests/cases/run.py")
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
        module.index = importlib.import_module("index")
    return module


CASES = runner()


class Recovery(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.written = {program.name: program for program in CASES.cases()}
        cls.programs = CASES.recovered(cls.written.values())
        cls.recorded = sum(len(program.marks) for program in cls.programs)
        cls.parts = CASES.Parts(ROOT / "tests/front", {"lean", "scenes"})

    def states(self, change=lambda first, *others: [first, *others]):
        """How the marks come out if the check gives what is recorded, but for this change in each program."""
        states = {}
        for program in self.programs:
            reports = [CASES.placed(program, m.path, *m.recorded[1], m.recorded[0], m.code, "") for m in program.marks]
            CASES.compare(program, change(*reports), self.parts, collections.Counter(), collections.defaultdict(list), states)
        return collections.Counter(states.values())

    def test_copies_keep_every_place(self):
        self.assertEqual([p.name for p in self.programs], ["recovery/ch2/parts", "recovery/ch2/override", "recovery/ch2/annotations"])
        for program in self.programs:
            with self.subTest(program.name):
                before, after = self.written[program.name.removeprefix("recovery/")].files[0].bytes, program.files[0].bytes
                changed = [(a, b) for a, b in zip(before.split(b"\n"), after.split(b"\n"), strict=True) if a != b]
                self.assertTrue(changed)
                for a, b in changed:
                    self.assertEqual(b, b" " * len(a))

    def test_recorded_reports(self):
        self.assertEqual(self.states(), {"found": self.recorded})

    def test_unsupported_is_a_gap(self):
        unsupported = CASES.Report("parts.pet", 5, 1, "error", "", "[unsupported] The compiler does not support this yet.", None)
        self.assertEqual(self.states(lambda *reports: [*reports, unsupported]), {"found": self.recorded, "gap": 2})

    def test_each_change_shows(self):
        for name, change, expected in (
            ("lost", lambda first, *others: others, {"found": self.recorded - 3, "missed": 3}),
            ("severity", lambda first, *others: [first._replace(severity="hint"), *others], {"found": self.recorded - 3, "missed": 3}),
            ("range", lambda first, *others: [first._replace(span=(first.span[0], first.span[1] + 1)), *others], {"found": self.recorded - 3, "elsewhere": 3}),
            ("code", lambda first, *others: [first._replace(code="internal"), *others], {"found": self.recorded - 3, "elsewhere": 3}),
            ("twice", lambda first, *others: [first, first, *others], {"found": self.recorded, "too much": 3}),
        ):
            with self.subTest(name):
                self.assertEqual(self.states(change), expected)


if __name__ == "__main__":
    unittest.main()
