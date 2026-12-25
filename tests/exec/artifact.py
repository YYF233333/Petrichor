"""The program or errors that the editor writes for a script (src/adapter/build.cpp, for_game)."""

import pathlib
import re
from typing import NamedTuple


class Made(NamedTuple):
    state: str  # "done", "invalid" or "unsupported", or "no file" where the editor wrote none
    errors: list  # "res://path:line:column: message"
    program: object  # What two builds of one script are compared by.


def in_source(errors):
    """Those that say something against the source, and not that the compiler cannot do it yet."""
    return [e for e in errors if not re.match(r"res://[^:]*(:\d+:\d+)?: \[unsupported\] ", e)]


def read_artifact(project, name, missing=""):
    path = pathlib.Path(project) / ".godot/petrichor" / name
    data = path.read_bytes() if path.is_file() else b""
    if not data:
        return Made("no file", [missing], None)
    if not data.startswith(b"none\n"):
        return Made("done", [], data)
    errors = re.split(r"\n(?=res://)", data[5:].decode(errors="replace"))
    return Made("invalid" if in_source(errors) else "unsupported", errors, None)
