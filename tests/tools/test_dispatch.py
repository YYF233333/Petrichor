"""Exercise dispatch leases and conservation gates without launching agents."""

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
import check_commit_msg
import check_context
import check_lean_modules
import dispatch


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
        self.out = temp / "jobs.lanes"
        self.one = dict(worktree=str(self.a), slot="linux-1", inputs=["src/a"], goal="one goal", write=["src"], done="one observation")
        self.two = dict(worktree=str(self.b), slot="linux-2", write=["b"])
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
        self.cli("prepare", self.plan, *extra, error=error)
        if error:
            self.assertFalse(self.out.exists())

    def test_role_free_leases_and_isolation(self):
        self.one["checks"] = ["project-load"]
        self.two["checks"] = ["cold"]
        self.prepare("--check")
        self.assertFalse(self.out.exists())
        self.prepare()
        for name, task in self.data["tasks"].items():
            lane = self.out / name
            self.assertEqual([p.name for p in lane.iterdir()], ["job.json"])
            job = dispatch.read(lane / "job.json")
            self.assertNotIn("writer", job)
            self.assertNotIn("reviewer", job)
            self.assertEqual(job["slot"], task["slot"])
            self.assertIn(task["checks"][0], job["checks"])

    def test_parallel_conflicts_and_unavailable_input(self):
        for key, value, problem in [
            ("worktree", str(self.a), "worktree"), ("slot", "LINUX-1", "LINUX-1"),
            ("write", ["SRC/a"], "overlap"), ("write", ["../src"], "literal"),
            ("inputs", ["missing"], "missing"),
        ]:
            with self.subTest(key=key), patch.dict(self.two, {key: value}):
                self.prepare(error=problem)

    def test_handoff_observations_with_optional_reviewer(self):
        self.prepare()
        (self.a / "src/a").write_text("changed")
        head = self.commit(self.a)
        self.cli("close", self.out / "one", "--tested", self.base, error="Tested")
        self.cli("close", self.out / "one", "--tested", head)
        self.cli("close", self.out / "one", "--reviewed", self.base, "--tested", head, error="Reviewed")
        self.cli("close", self.out / "one", "--reviewed", head, "--tested", head)
        (self.a / "src/extra").touch()
        self.cli("close", self.out / "one", "--tested", head, error="src/extra")
        self.cli("close", self.out / "two", "--tested", self.base, error="No changes")

    def test_move_from_outside_scope(self):
        self.prepare()
        git(self.a, "mv", "b", "src/b")
        head = self.commit(self.a)
        self.cli("close", self.out / "one", "--tested", head, error="b outside")

    def test_result_and_baseline_ratchet_on_stable_tree(self):
        self.one["checks"] = ["cold"]
        self.prepare()
        (self.a / "src/d").touch()
        head = self.commit(self.a)
        tree = dispatch.snapshot(self.a, head)
        run_dir = self.a.parent / "run"
        run_dir.mkdir()
        result = run_dir / "result.json"
        run = {"tree": tree, "tree at the end": tree, "steps": {"editor": 0}, "not in git": [], "not run": ["other"]}
        args = ("close", self.out / "one", "--result", result)
        job = self.out / "one/job.json"
        job.write_text(json.dumps({**dispatch.read(job), "checks": ["lake", "scons", "cold"]}), encoding="utf-8")
        run["steps"]["cold"] = 0
        result.write_text(json.dumps(run))
        self.cli(*args, error="format was not run")
        for stage in ("format", "kinds", "words", "rows", "lake", "scons", "cold"):
            (run_dir / (stage + ".log")).write_text("ok")
            run["steps"][stage] = 0
        del run["steps"]["cold"]
        result.write_text(json.dumps(run))
        self.cli(*args, error="cold was not run")
        for code in (1, 0):
            run["steps"]["cold"] = code
            result.write_text(json.dumps(run))
            self.cli(*args, error="cold: exit 1" if code else None)

        base_dir = self.a.parent / "baseline"
        base_dir.mkdir()
        base_tree = dispatch.snapshot(self.a, self.base)
        job.write_text(json.dumps({**dispatch.read(job), "checks": ["texts"]}), encoding="utf-8")
        for stage in ("format", "kinds", "words", "rows", "lake", "scons"):
            (base_dir / (stage + ".log")).write_text("ok")
        (base_dir / "texts.log").write_text("no text for x, y\n2 texts of 2 codes\n")
        (base_dir / "result.json").write_text(json.dumps({
            "tree": base_tree, "tree at the end": base_tree, "not in git": [], "not run": [],
            "steps": {**dict.fromkeys(("format", "kinds", "words", "rows", "lake", "scons"), 0), "texts": 1},
        }))
        run["steps"]["texts"] = 1
        (run_dir / "texts.log").write_text("no text for y\n3 texts of 3 codes\n")
        result.write_text(json.dumps(run))
        self.cli(*args, "--against", base_dir)
        (run_dir / "texts.log").write_text("no text for y, z\n3 texts of 3 codes\n")
        self.cli(*args, "--against", base_dir, error="Regression")

        run["tree at the end"] = base_tree
        result.write_text(json.dumps(run))
        self.cli(*args, error="sources changed")

    def test_readers_need_current_inputs(self):
        self.assertTrue({"front-test", "compiler-tests"} <= set(dispatch.checks(["syntax-check"])))
        self.assertEqual(dispatch.checks(["compile"]), ["format", "kinds", "words", "rows", "lake", "corek-trace", "scons", "compile"])

    def test_scope_update_preserves_original_base_and_slot(self):
        self.prepare()
        (self.a / "extra").touch()
        head = self.commit(self.a)
        previous = self.out
        self.plan = self.plan.with_name("next.json")
        self.out = self.out.with_name("next.lanes")
        self.one["write"].append("b")
        self.prepare("--update", previous, error="overlap")
        self.one["write"][-1] = "extra"
        self.prepare("--update", previous)
        self.cli("close", self.out / "one", "--tested", head)
        for name in ("one", "two"):
            before, after = [dispatch.read(root / name / "job.json") for root in (previous, self.out)]
            self.assertEqual((before["slot"], before["base"]), (after["slot"], after["base"]))

    def test_integration_must_include_only_assigned_work(self):
        self.two.update(integration=True, write=[])
        self.prepare()
        (self.a / "src/a").write_text("changed")
        head = self.commit(self.a)
        args = ("close", self.out / "two", "--tested", head, "--include", head)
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

    def test_backlog_deletion_requires_verified_settled_anchor(self):
        backlog = self.root / "BACKLOG.md"
        backlog.write_text("# Backlog\n\n- Give default values in get_method_list (§6.3.2).\n  - ch6/shared.pet:41 expects it.\n- Keep existing check.\n", encoding="utf-8")
        anchor = self.commit(self.root)

        backlog.write_text("# Backlog\n\n- Give default values in get_method_list for scripts (§6.3.2).\n  - ch6/shared.pet:41 expects it.\n- Keep existing check.\n", encoding="utf-8")
        git(self.root, "add", "BACKLOG.md")
        self.assertEqual(check_commit_msg.check(["Docs: Clarify method list note"], repo=self.root), [])

        backlog.write_text("# Backlog\n\n- Support named arguments to PackedScene.instantiate() (§6.6).\n- Keep existing check.\n", encoding="utf-8")
        git(self.root, "add", "BACKLOG.md")
        errors = check_commit_msg.check(["Docs: Track remaining scene checks"], repo=self.root)
        self.assertEqual(len(errors), 1)
        self.assertIn("BACKLOG.md retires 1 item(s)", errors[0])

        bad_path = check_commit_msg.check(["Backlog: Retire method list defaults", "", "Settled: build/scratch.py (method_info defaults)"], repo=self.root)
        self.assertTrue(any("neither a commit, a tracked path" in e for e in bad_path))
        bad_hash = check_commit_msg.check(["Backlog: Retire method list defaults", "", "Settled: deadbeef (method_info defaults)"], repo=self.root)
        self.assertTrue(any("neither a commit, a tracked path" in e for e in bad_hash))

        self.assertEqual(check_commit_msg.check(["Backlog: Retire method list defaults", "", f"Settled: {anchor[:8]} (method_info defaults)"], repo=self.root), [])
        self.assertEqual(check_commit_msg.check(["Backlog: Retire method list defaults", "", "Settled: src/a (method_info defaults)"], repo=self.root), [])
        self.assertEqual(check_commit_msg.check(["Backlog: Retire method list defaults", "", "Settled: owner 12-28 (method_info defaults)"], repo=self.root), [])

    def test_compiler_goals_reject_disconnected_lean_modules(self):
        docs = self.root / "docs"
        docs.mkdir()
        disk = {"Admit", "Front.Entry", "Ops", "CoreK.Step", "CoreK.Proof.Soundness", "Front.Solve"}
        imports = {
            "Admit": ["CoreK.Step"],
            "Front.Entry": [],
            "Ops": [],
            "CoreK.Step": [],
            "CoreK.Proof.Soundness": ["CoreK.Step"],
            "Front.Solve": [],
        }
        (docs / "compiler-goals.md").write_text("See [soundness](../lean/CoreK/Proof/Soundness.lean#L1).\n", encoding="utf-8")
        self.assertEqual(list(check_lean_modules.goal_errors(self.root, disk, imports)), [])
        (docs / "compiler-goals.md").write_text("See [toy](../lean/Front/Solve.lean#L99).\n", encoding="utf-8")
        errors = list(check_lean_modules.goal_errors(self.root, disk, imports))
        self.assertEqual(len(errors), 1)
        self.assertIn("shares no module with the production compiler", errors[0])


if __name__ == "__main__":
    unittest.main()
