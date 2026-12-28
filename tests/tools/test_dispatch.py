"""Exercise dispatch against real worktrees without launching agents."""

import contextlib
import io
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
import dispatch
import check_context


def git(path, *args):
    return subprocess.check_output(["git", "-C", str(path), *args]).decode().strip()


class Dispatch(unittest.TestCase):
    def setUp(self):
        (ROOT / "build").mkdir(exist_ok=True)
        temp = Path(self.enterContext(tempfile.TemporaryDirectory(dir=ROOT / "build"))).resolve()
        self.enterContext(patch.dict(os.environ, {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}, clear=True))
        root = temp / "main"
        root.mkdir()
        git(root, "init", "-q")
        for key, value in {"user.name": "Test", "user.email": "test@example.com", "commit.gpgSign": "false", "core.hooksPath": "none"}.items():
            git(root, "config", key, value)
        self.enterContext(patch.object(dispatch, "ROOT", root))
        self.root = root
        self.a, self.b = temp / "one", temp / "two"
        (root / "src").mkdir()
        (root / "src/a").write_text("a")
        (root / "b").write_text("b")
        self.base = self.commit(root)
        for path in self.a, self.b:
            git(root, "worktree", "add", "-q", "-b", path.name, str(path))
        self.plan = temp / "jobs.json"
        self.out = temp / "jobs.briefs"
        self.one = dict(worktree=str(self.a), slot="linux-1", inputs=["src/a"], goal="one goal", write=["src"], done="one observation", design="writer private")
        self.two = dict(worktree=str(self.b), slot="linux-2", inputs=["b"], goal="two goal", write=["b"], done="two observation")
        self.data = dict(base=self.base, tasks=dict(one=self.one, two=self.two))

    def commit(self, path):
        git(path, "add", "-A")
        git(path, "commit", "-qm", "Checkpoint")
        return git(path, "rev-parse", "HEAD")

    def cli(self, *args, error=None):
        out = io.StringIO()
        with patch.object(sys, "argv", ["dispatch.py", *map(str, args)]), contextlib.redirect_stdout(out):
            if error is None:
                dispatch.main()
                self.assertNotIn("GREY-", out.getvalue())
            else:
                with self.assertRaises(SystemExit) as caught:
                    dispatch.main()
                message = str(caught.exception)
                self.assertIn(error, message)
                if args[0] == "close":
                    self.assertIn("GREY-0007", message)
                else:
                    self.assertEqual("GREY-0006" in message, error in ("worktree", "LINUX-1", "overlap"))
        return out.getvalue()

    def prepare(self, *extra, error=None):
        self.plan.write_text(json.dumps(self.data), encoding="utf-8")
        self.cli("prepare", self.plan, "--seed", 5, *extra, error=error)
        if error:
            self.assertFalse(self.out.exists())

    def test_routing_and_isolation(self):
        self.one["checks"] = ["project-load"]
        self.two["checks"] = ["cold"]
        self.prepare("--check")
        self.assertFalse(self.out.exists())
        self.prepare()
        gaps = (self.out / "gaps.md").read_text(encoding="utf-8")
        self.assertIn(self.base, gaps)
        self.assertNotIn("writer private", gaps)
        self.assertNotIn(self.one["inputs"][0], gaps)
        writers = set()
        for name, task in self.data["tasks"].items():
            lane = self.out / name
            job = dispatch.read(lane / "job.json")
            writers.add(job["writer"])
            self.assertIn(task["goal"], gaps)
            for value in (task["done"], task["worktree"], task["slot"], task["checks"][0]):
                self.assertNotIn(value, gaps)
            for role in ("writer", "reviewer"):
                text = (lane / f"{role}.md").read_text(encoding="utf-8")
                self.assertIn(task["done"], text)
                self.assertIn(task["inputs"][0], text)
                self.assertIn(dispatch.card(role), text)
                self.assertEqual("writer private" in text, name == "one" and role == "writer")
                self.assertNotIn("two goal" if name == "one" else "one goal", text)
                for value in (dispatch.card("operator"), task["slot"], task["checks"][0]):
                    self.assertEqual(value in text, job[role] == "Codex")
        self.assertEqual(writers, {"Codex", "Claude Code"})

    def test_parallel_conflicts_and_unavailable_input(self):
        for key, value, problem in [
            ("worktree", str(self.a), "worktree"), ("slot", "LINUX-1", "LINUX-1"),
            ("write", ["SRC/a"], "overlap"), ("write", ["../src"], "literal"),
            ("inputs", ["missing"], "missing"),
        ]:
            with self.subTest(key=key), patch.dict(self.two, {key: value}):
                self.prepare(error=problem)

    def test_handoff_observations(self):
        self.prepare()
        (self.a / "src/a").write_text("changed")
        head = self.commit(self.a)
        close = ("close", self.out / "one", "--reviewed")
        self.cli(*close, self.base, "--tested", head, error="Reviewed")
        self.cli(*close, head, "--tested", self.base, error="Tested")
        self.cli(*close, head, "--tested", head)
        (self.a / "src/extra").touch()
        self.cli(*close, head, "--tested", head, error="src/extra")
        self.cli("close", self.out / "two", "--reviewed", self.base, "--tested", self.base, error="No changes")

    def test_move_from_outside_scope(self):
        self.prepare()
        git(self.a, "mv", "b", "src/b")
        head = self.commit(self.a)
        self.cli("close", self.out / "one", "--reviewed", head, "--tested", head, error="b outside")

    def test_result_requires_requested_checks_on_stable_tree(self):
        self.one["checks"] = ["cold"]
        self.prepare()
        (self.a / "src/d").touch()
        head = self.commit(self.a)
        tree = dispatch.snapshot(self.a, head)
        result = self.a.parent / "result.json"
        run = {"tree": tree, "tree at the end": tree, "steps": {"editor": 0}, "not in git": [], "not run": ["other"]}
        args = ("close", self.out / "one", "--reviewed", head, "--result", result)
        job = self.out / "one/job.json"
        job.write_text(json.dumps({**dispatch.read(job), "checks": ["lake", "scons", "cold"]}), encoding="utf-8")
        run["steps"]["cold"] = 0
        result.write_text(json.dumps(run))
        self.cli(*args, error="format was not run")
        for stage in ("format", "kinds", "words", "rows", "lake", "scons", "cold"):
            (result.parent / (stage + ".log")).write_text("ok")
            run["steps"][stage] = 0
        del run["steps"]["cold"]
        result.write_text(json.dumps(run))
        self.cli(*args, error="cold was not run")
        for code in (1, 0):
            run["steps"]["cold"] = code
            result.write_text(json.dumps(run))
            self.cli(*args, error="cold: exit 1" if code else None)
        run["tree at the end"] = dispatch.snapshot(self.a, self.base)
        result.write_text(json.dumps(run))
        self.cli(*args, error="sources changed")

    def test_readers_need_current_inputs(self):
        for reader in ("front-check", "syntax-check"):
            self.assertTrue({"front-test", "compiler-tests"} <= set(dispatch.checks([reader])))
        self.assertEqual(dispatch.checks(["compile"]), ["format", "kinds", "words", "rows", "lake", "corek-trace", "scons", "compile"])

    def test_scope_update_preserves_both_roles_and_original_base(self):
        self.prepare()
        (self.a / "extra").touch()
        head = self.commit(self.a)
        previous = self.out
        self.plan = self.plan.with_name("next.json")
        self.out = self.out.with_name("next.briefs")
        self.one["write"].append("b")
        self.prepare("--update", previous, error="overlap")
        self.one["write"][-1] = "extra"
        self.prepare("--update", previous)
        self.cli("close", self.out / "one", "--reviewed", head, "--tested", head)
        for name in ("one", "two"):
            before, after = [dispatch.read(root / name / "job.json") for root in (previous, self.out)]
            self.assertEqual((before["writer"], before["base"]), (after["writer"], after["base"]))

    def test_integration_must_include_only_assigned_work(self):
        self.two.update(integration=True, write=[])
        self.prepare()
        (self.a / "src/a").write_text("changed")
        head = self.commit(self.a)
        args = ("close", self.out / "two", "--reviewed", head, "--tested", head, "--include", head)
        self.cli(*args, error="No changes")
        git(self.b, "merge", "-q", "--ff-only", head)
        self.cli(*args)
        (self.b / "extra").touch()
        self.commit(self.b)
        self.cli(*args, error="Unassigned")

    def test_staged_deletion_while_target_still_on_disk(self):
        with patch.object(check_context, "ROOT", self.root), patch.object(check_context.grey, "ROOT", self.root):
            for name, text in {"AGENTS.md": "[task](skills/task.md)", "CLAUDE.md": "@AGENTS.md", "GEMINI.md": "[entry](AGENTS.md)",
                               "skills/task.md": "Task", "grey/record.md": "[input](../src/a)"}.items():
                path = self.root / name
                path.parent.mkdir(exist_ok=True)
                path.write_text(text, encoding="utf-8")
            self.commit(self.root)
            (self.root / "grey/record.md").write_text("unstaged replacement")
            self.assertEqual(check_context.check(True), 0)
            git(self.root, "rm", "--cached", "-q", "src/a")
            self.assertTrue((self.root / "src/a").exists())
            err = io.StringIO()
            with contextlib.redirect_stderr(err):
                self.assertEqual(check_context.check(True), 1)
            self.assertIn("../src/a", err.getvalue())


if __name__ == "__main__":
    unittest.main()
