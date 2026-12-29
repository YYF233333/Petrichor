"""Build a fresh PET project, then open it again with the cache Godot made.

    python tests/exec/cold.py GODOT

The first scan discovers extensions (editor/file_system/editor_file_system.cpp:331-348,
core/extension/gdextension_manager.cpp:393-415, Godot 6b1d992). Prelisting the extension
as in the other execution tests skips this path. A build can write its program and still
fail as the editor exits.
"""

import pathlib
import shutil
import sys
import tempfile

from project_jobs import without_console
from rebuild import built
from run import GODOT, ROOT, new_project, run


def check(godot):
    with tempfile.TemporaryDirectory(dir=pathlib.Path(ROOT) / "build") as folder:
        project = pathlib.Path(folder) / "game"
        new_project(project, prelist=False)
        source = pathlib.Path(__file__).parent
        shutil.copy(source / "project/project.godot", project)
        shutil.copy(source / "pet/count.pet", project)
        if (project / ".godot").exists():
            raise RuntimeError("The first build needs a project without .godot")
        passed = True
        # On first discovery let deferred documentation work run before teardown
        # (godot#111048, 6b1d992 editor/doc/editor_help.cpp:3116,3447-3450).
        # Keep --quit first to wait for the scan. --quit-after only changes
        # the frame count (6b1d992 main/main.cpp:1752-1760,5207-5217).
        for step, extra in (("first scan", ["--quit-after", "60"]), ("reopen", [])):
            (project / ".godot/petrichor/count.petk").unlink(missing_ok=True)
            code = run([godot, "--headless", "--path", str(project), "--build-solutions", "--quit", *extra], 180)
            made = bool(built(project, "count.petk"))
            print(f"{step}: editor exit {code}, wrote count.petk: {made}", flush=True)
            if code or not made:
                passed = False
        return passed


if __name__ == "__main__":
    sys.exit(0 if check(without_console(sys.argv[1] if len(sys.argv) > 1 else GODOT)) else 1)
