"""Offline checks for tools/run_pre_commit.py. Run with python -B tests/tools/test_run_pre_commit.py."""

import os
import pathlib
import subprocess
import sys
import tempfile
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
import run_pre_commit


class Settings(unittest.TestCase):
    def listed(self, env):
        with tempfile.TemporaryDirectory() as folder:
            return subprocess.run(["git", "config", "--list", "--null", "--show-scope"], cwd=folder, env=env, capture_output=True, check=True).stdout

    def settings(self, *pairs, **more):
        env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
        for n, (key, value) in enumerate(pairs):
            env.update({f"GIT_CONFIG_KEY_{n}": key, f"GIT_CONFIG_VALUE_{n}": value})
        return {**env, "GIT_CONFIG_COUNT": str(len(pairs)), **more}

    def test_git_reads_the_same(self):
        odd = "it's\n a \"b\" \\ $name `x`! = é"
        for pairs in ([("demo.a", "")], [("demo.a", "1"), ("demo.a", ""), ("demo.a", "2")], [("url.https://x/?a=b's.insteadOf", odd), ("demo.a", ""), ("demo.c", odd)]):
            for more in ({}, {"GIT_CONFIG_PARAMETERS": "'demo.a'='last'"}):
                with self.subTest(pairs=pairs, more=more):
                    before = self.settings(*pairs, **more)
                    after = run_pre_commit.without_empty_values(before)
                    self.assertEqual(self.listed(after), self.listed(before))
                    self.assertNotIn("", [value for name, value in after.items() if name.startswith("GIT_CONFIG")])

    def test_leaves_the_rest_alone(self):
        for env in (self.settings(("demo.a", "1")), {"PATH": "x"}, {"GIT_CONFIG_COUNT": ""}):
            self.assertEqual(run_pre_commit.without_empty_values(env), env)


if __name__ == "__main__":
    unittest.main()
