"""Run independent Godot projects, reporting all their output in input order."""

import concurrent.futures
import os
import pathlib
import re
import shutil
import subprocess
import sys

JOBS = int(os.environ.get("PETRICHOR_TEST_JOBS", "4"))
GODOT = "C:/godot-official/4.8-stable/Godot_v4.8-stable_win64_console.exe"
FLAGS = subprocess.BELOW_NORMAL_PRIORITY_CLASS if sys.platform == "win32" else 0


def without_console(godot):
    """The engine itself. On Windows the program with the console only starts it and waits. Stopped at a
    timeout, that one leaves the engine running and a pipe for its output open. The engine by itself
    writes only where it is told to, so each start needs a stdout."""
    return re.sub(r"[._]console\.exe$", ".exe", str(godot))


def own_settings(folder):
    """The environment for a Godot that keeps its settings and its cache in the folder."""
    env = os.environ.copy()
    if sys.platform == "linux":
        # Settings and the help cache can both be written on a first run (Godot 6b1d992,
        # editor/settings/editor_settings.cpp:1583-1590, editor/doc/editor_help.cpp:3144).
        env.update(XDG_CONFIG_HOME=str(folder / "config"), XDG_CACHE_HOME=str(folder / "cache"))
    return env


def projects(script, godot, names, check):
    if JOBS == 1 or len(names) == 1:
        return {name: check(godot, name) for name in names}

    def start(name):
        folder = pathlib.Path(script).resolve().parents[2] / "build" / "project-jobs" / name
        folder.mkdir(parents=True, exist_ok=True)
        log = folder / "output.log"
        with log.open("wb") as out:
            command = [sys.executable, "-uB", script, godot, "--job", name]
            code = subprocess.run(command, env=own_settings(folder), stdout=out, stderr=subprocess.STDOUT).returncode
        return name, code == 0, log

    right = {}
    with concurrent.futures.ThreadPoolExecutor(JOBS) as pool:
        for name, held, log in pool.map(start, names):
            with log.open("rb") as output:
                shutil.copyfileobj(output, sys.stdout.buffer)
            sys.stdout.buffer.flush()
            right[name] = held
    return right
