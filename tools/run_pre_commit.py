"""Runs pre-commit with the checks in tools/pre-commit-config.yaml, for the hooks in tools/hooks.

On Windows, Python takes a variable that is set to the empty string out of the environment of its
process. pre-commit 4.2 sets the environment back after each check (pre_commit/envcontext.py), and
every Git after the first check then fails for want of an empty GIT_CONFIG_VALUE_<n>. pre-commit
compares what `git diff` says before and after a check: with unstaged changes it blames the first
one for edits, and without any it misses the edits of all the later ones. So the settings from the
first empty one on go into GIT_CONFIG_PARAMETERS, where `git -c` keeps its own and which Git reads
right after them. They are missing only while pre-commit installs a check, which drops that variable.
"""

import os
import subprocess
import sys


def quoted(text):
    return "'" + text.replace("'", "'\\''") + "'"


def without_empty_values(env):
    """The same Git settings, in the same order, with no variable for an empty value."""
    env = dict(env)
    count = int(env.get("GIT_CONFIG_COUNT") or 0)
    first = next((n for n in range(count) if env.get(f"GIT_CONFIG_VALUE_{n}") == ""), None)
    if first is None:
        return env
    moved = [f"{quoted(env.pop(f'GIT_CONFIG_KEY_{n}'))}={quoted(env.pop(f'GIT_CONFIG_VALUE_{n}'))}" for n in range(first, count)]
    env["GIT_CONFIG_COUNT"] = str(first)
    env["GIT_CONFIG_PARAMETERS"] = " ".join([*moved, *filter(None, [env.get("GIT_CONFIG_PARAMETERS")])])
    return env


if __name__ == "__main__":
    sys.exit(subprocess.run(["pre-commit", "run", "-c", "tools/pre-commit-config.yaml", *sys.argv[1:]],
                            env=without_empty_values(os.environ) if os.name == "nt" else None).returncode)
