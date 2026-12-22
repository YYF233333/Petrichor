"""What a generated Lean file starts with, so that a build fails once a source of it has
changed, and says which script to run. Lake builds the file again when such a source
changes, as long as lean/lakefile.toml lists it among the `needs` of the library.
"""

import os
import pathlib


def text_hash(text):
    """FNV-1a over the characters."""
    h = 0xCBF29CE484222325
    for c in text:
        h = ((h ^ ord(c)) * 0x100000001B3) & 0xFFFFFFFFFFFFFFFF
    return h


def lean_check(repo, script, sources, out):
    """The Lean command for the file `out`, which `script` writes from `sources`, all of
    them paths from the root of the repository. It leaves nothing in the module."""
    rows = []
    for path in [*sources, script]:
        text = (pathlib.Path(repo) / path).read_text(encoding="utf-8")
        there = os.path.relpath(pathlib.Path(repo) / path, pathlib.Path(out).parent).replace(os.sep, "/")
        rows.append(f'("{path}", include_str "{there}", 0x{text_hash(text):016X})')
    listed = ",\n    ".join(rows)
    return f"""-- A source that has changed since makes the build fail here.
#eval show IO Unit from do
  let sources : List (String × String × UInt64) := [
    {listed}]
  for (path, text, hash) in sources do
    let mut h : UInt64 := 0xCBF29CE484222325
    for c in text.toList do
      if c != '\\r' then h := (h ^^^ c.val.toUInt64) * 0x100000001B3
    if h != hash then
      throw (IO.userError s!"{{path}} has changed since this file was written. Run `python {script}` in the root of the repository.")
"""


def write(path, text):
    """Unchanged text keeps the file's time, so that nothing is built again for it."""
    path = pathlib.Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    if not path.exists() or path.read_bytes() != text.encode():
        path.write_bytes(text.encode())
