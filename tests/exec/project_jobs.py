"""Run independent Godot projects, reporting all their output in input order."""

import concurrent.futures
import os
import pathlib
import shutil
import subprocess
import sys


def projects(script, godot, names, check):
    jobs = int(os.environ.get("PETRICHOR_TEST_JOBS", "1"))
    if jobs == 1 or len(names) == 1:
        return {name: check(godot, name) for name in names}

    def start(name):
        folder = pathlib.Path(script).resolve().parents[2] / "build" / "project-jobs" / name
        folder.mkdir(parents=True, exist_ok=True)
        env = os.environ.copy()
        if sys.platform == "linux":
            # Settings and the help cache can both be written on a first run (Godot 6b1d992,
            # editor/settings/editor_settings.cpp:1583-1590, editor/doc/editor_help.cpp:3144).
            env.update(XDG_CONFIG_HOME=str(folder / "config"), XDG_CACHE_HOME=str(folder / "cache"))
        log = folder / "output.log"
        with log.open("wb") as out:
            command = [sys.executable, "-uB", script, godot, "--job", name]
            code = subprocess.run(command, env=env, stdout=out, stderr=subprocess.STDOUT).returncode
        return name, code == 0, log

    right = {}
    with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        for name, held, log in pool.map(start, names):
            with log.open("rb") as output:
                shutil.copyfileobj(output, sys.stdout.buffer)
            sys.stdout.buffer.flush()
            right[name] = held
    return right
