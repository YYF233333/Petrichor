"""Whether the full Lean build has passed on exactly the tree at hand.

    python tools/lean_tree.py build     builds everything, runs the test programs, and
                                        remembers the tree if all of them ended with 0
    python tools/lean_tree.py check     ends with 0 if the tree at hand is that one

A commit that others take is made with

    python tools/lean_tree.py check && git commit ...

The exit codes decide. The output of a build is long, and a filter that shows a part of it can
leave out the error. Build output goes to build/lean-tree.log. `lake` has to be on the PATH.
A change while the build runs is noticed: then nothing is remembered.

It says nothing of the C++ code: neither that it compiles, nor that `scons compiler_tests` and
the tests on the engine pass, nor that the library with the Lean code in it links.
"""

import hashlib
import subprocess
import sys
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
# What the build and the test programs read.
READ = ["lean", "src", "tests/core-e", "tests/front"]
PROGRAMS = ["corek-test", "coree-test", "front-test", "fit-test"]
LOG = REPO / "build/lean-tree.log"
PASSED = REPO / "build/lean-tree.passed"


def tree():
    """A hash of every file that is read, committed or not, by its path and content."""
    out = subprocess.run(["git", "ls-files", "-z", "-co", "--exclude-standard", *READ], cwd=REPO, check=True, capture_output=True).stdout
    h = hashlib.sha256()
    for name in sorted(set(out.split(b"\0")) - {b""}):
        path = REPO / name.decode()
        if path.is_file():
            h.update(name + b"\0" + hashlib.sha256(path.read_bytes()).digest())
    return h.hexdigest()


def build():
    before = tree()
    LOG.parent.mkdir(exist_ok=True)
    declared = (REPO / "lean/lakefile.toml").read_text(encoding="utf-8")
    failed = []
    with LOG.open("wb") as log:
        steps = [["lake", "build"]] + [["lake", "exe", p] for p in PROGRAMS if f'name = "{p}"' in declared]
        for step in steps:
            code = subprocess.run(step, cwd=REPO / "lean", stdout=log, stderr=subprocess.STDOUT).returncode
            print(f"{' '.join(step)}: {code}")
            if code:
                failed.append(step)
                if step == ["lake", "build"]:
                    break
    if failed:
        print(f"failed, see {LOG}")
        return 1
    if tree() != before:
        print("the tree has changed meanwhile, so nothing is known of it")
        return 1
    PASSED.write_text(before, encoding="utf-8")
    print(f"passed: {before[:12]}")
    return 0


def check():
    if PASSED.exists() and PASSED.read_text(encoding="utf-8") == tree():
        return 0
    print("no full build has passed on this tree: python tools/lean_tree.py build")
    return 1


if __name__ == "__main__":
    if sys.argv[1:] not in (["build"], ["check"]):
        sys.exit(__doc__)
    sys.exit(build() if sys.argv[1] == "build" else check())
