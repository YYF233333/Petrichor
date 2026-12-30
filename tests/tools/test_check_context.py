"""Offline checks for tools/check_context.py. Run with python -B tests/tools/test_check_context.py."""

import contextlib
import io
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
import check_context

# Apart, so that the check of this repository does not take it for a reference.
RECORD = "grey/" + "GREY-0004"
README = "# GREY-0004 · Title\n\n## 处置\n\n## 边界\n\n## 材料索引\n\n## 本号入口\n"


class CheckContext(unittest.TestCase):
    def setUp(self):
        (ROOT / "build").mkdir(exist_ok=True)
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory(dir=ROOT / "build"))).resolve()
        self.enterContext(patch.dict(os.environ, {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}, clear=True))
        self.enterContext(patch.object(check_context, "ROOT", self.root))
        self.enterContext(patch.object(check_context.grey, "ROOT", self.root))
        self.git("init", "-q")
        self.write({"AGENTS.md": "[task](skills/task.md)", "CLAUDE.md": "@AGENTS.md", "GEMINI.md": "[entry](AGENTS.md)", "skills/task.md": "Task"})

    def git(self, *args):
        subprocess.run(["git", "-C", str(self.root), *args], check=True, capture_output=True)

    def write(self, files):
        for name, text in files.items():
            path = self.root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text, encoding="utf-8", newline="\n")
        self.git("add", "-A")

    def check(self, staged):
        err = io.StringIO()
        with contextlib.redirect_stderr(err):
            code = check_context.check(staged)
        self.assertEqual(code, int(bool(err.getvalue())))
        return err.getvalue()

    def test_staged_deletion_while_target_still_on_disk(self):
        self.write({"src/a": "a", "grey/record.md": "[input](../src/a)"})
        (self.root / "grey/record.md").write_text("unstaged replacement")
        self.assertEqual(self.check(True), "")
        self.git("rm", "--cached", "-q", "src/a")
        self.assertTrue((self.root / "src/a").exists())
        self.assertIn("../src/a", self.check(True))

    def test_record_named_outside_of_the_archive(self):
        for text in (f"See {RECORD}/README.md", f"See {RECORD}."):
            with self.subTest(text):
                self.write({"tools/名 a.py": text})
                for staged in (True, False):
                    self.assertIn(f"tools/名 a.py: missing {RECORD}/README.md", self.check(staged))
        self.write({f"{RECORD}/other.md": "Other"})
        self.assertIn(RECORD, self.check(True))
        self.write({f"{RECORD}/README.md": README})
        self.assertEqual(self.check(True) + self.check(False), "")
        self.write({"tools/more.py": f"See {RECORD}1"})
        self.assertIn(f"missing {RECORD}1/README.md", self.check(True))

    def test_each_mode_reads_its_own_side(self):
        self.write({"tools/a.py": f"See {RECORD}/README.md", f"{RECORD}/README.md": README})
        self.git("rm", "--cached", "-q", f"{RECORD}/README.md")
        self.assertTrue((self.root / RECORD / "README.md").exists())
        self.assertIn(f"tools/a.py: missing {RECORD}", self.check(True))
        self.git("add", "-A")
        (self.root / RECORD / "README.md").unlink()
        self.assertEqual(self.check(True), "")
        self.assertIn(f"tools/a.py: missing {RECORD}", self.check(False))
        (self.root / "tools/a.py").write_text("Nothing")
        self.assertEqual(self.check(False), "")

    def test_what_is_no_reference(self):
        self.write({"thirdparty/a.py": f"See {RECORD}/README.md", "grey/note.md": f"Once in {RECORD}", "a.bin": f"\0{RECORD}", "tools/a.py": "GREY-0004, grey/GREY-NNNN"})
        self.assertEqual(self.check(True) + self.check(False), "")

    def test_hooks_must_be_executable(self):
        self.write({"tools/hooks/pre-commit": "#!/bin/sh\n"})
        self.git("add", "--chmod=-x", "tools/hooks/pre-commit")
        for staged in (True, False):
            self.assertIn("git add --chmod=+x tools/hooks/pre-commit", self.check(staged))
        self.git("add", "--chmod=+x", "tools/hooks/pre-commit")
        self.assertEqual(self.check(True) + self.check(False), "")


if __name__ == "__main__":
    unittest.main()
