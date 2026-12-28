"""Check Lean module coverage and dependencies between checking and emission.

`lake build` makes the default targets of lean/lakefile.toml and what they
import, and says nothing of a file that none of them reaches: its proofs are
never checked. This follows the imports from those targets and fails on any
other file, unless EXCEPT gives a reason for it.

Usage: python tools/check_lean_modules.py [repository]
"""
from collections import deque
import pathlib
import sys
import tomllib

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1] / "src/exec"))
import format_gen  # noqa: E402
import lean_source  # noqa: E402

PROGRAM = "root of a program that another build makes"
EXCEPT = {
    "AdmitMain": PROGRAM,
    "KTrace": PROGRAM,
    "Ops.Gen": PROGRAM,
}


def modules(folder, lean):
    return {".".join(p.relative_to(lean).with_suffix("").parts) for p in folder.rglob("*.lean")
            if ".lake" not in p.parts}


def roots(lean, config):
    """The modules that the default targets name."""
    found = []
    for block in config["lean_lib"] + config["lean_exe"]:
        if block["name"] not in config["defaultTargets"]:
            continue
        named = block.get("globs") or block.get("roots") or [block.get("root", block["name"])]
        for m in named:
            base = lean / m[:-2].replace(".", "/")
            if m.endswith(".*") and base.with_suffix(".lean").exists():
                found.append(m[:-2])
            found += modules(base, lean) if m.endswith((".*", ".+")) else [m]
    return found


def admission_errors(lean, config):
    needs = next(lib["needs"] for lib in config["lean_lib"] if lib["name"] == "KArtifact")
    declared = {lean / d["path"] / f for d in config["input_dir"] if d["name"] in needs for f in d["filter"]["fileName"]}
    _, inputs = format_gen.admission_files(lean / "CoreK/Invoke.lean")
    for path in sorted(set(map(pathlib.Path, inputs)) - declared):
        yield f"lean/lakefile.toml: KArtifact needs {path.relative_to(lean)} for its admission IDs"


def boundary_errors(imports):
    """Show a shortest import path for each violation of the compiler stage boundary."""
    contract = {"Front.Check.Program.Contract", "Front.Check.Program.Slot", "Front.Check.Form", "Front.Check.Row"}
    source = {"Front.Decls", "Front.Judge", "Front.Resolve", "Front.Tree", "Front.Syntax", "Front.Input",
              "Front.ProgramWire", "Front.Work", "Front.Scene.Wire"}

    def checks(m):
        return m in source or (m.startswith("Front.Check.") and m not in contract)

    def emits(m):
        return m == "Front.Build" or m.startswith("Front.Build.")

    for start, forbidden in (("Front.Build", checks), ("Front.Check.Program", emits)):
        paths = deque([[start]])
        seen = {start}
        while paths:
            path = paths.popleft()
            if forbidden(path[-1]):
                yield "Check and Build must communicate through the checked program. Found " + " -> ".join(path)
                break
            for m in imports.get(path[-1], ()):
                if m not in seen:
                    seen.add(m)
                    paths.append([*path, m])


def main(repository):
    lean = pathlib.Path(repository).resolve() / "lean"
    config = tomllib.loads((lean / "lakefile.toml").read_text(encoding="utf-8"))
    disk, imports, todo = modules(lean, lean), {}, roots(lean, config)
    while todo:
        m = todo.pop()
        if m in disk and m not in imports:
            imports[m] = lean_source.imports(lean / (m.replace(".", "/") + ".lean"))
            todo.extend(imports[m])
    seen = imports.keys()
    errors = [*boundary_errors(imports), *admission_errors(lean, config)]
    for error in errors:
        print(error)
    lost = sorted(disk - seen - EXCEPT.keys())
    stale = sorted(m for m in EXCEPT if m in seen or m not in disk)
    for m in lost:
        print(f"lean/{m.replace('.', '/')}.lean: no default target of lean/lakefile.toml reaches it, so nothing checks it")
    for m in stale:
        print(f"tools/check_lean_modules.py: {m} needs no exception any more")
    print(f"{len(seen)} of {len(disk)} Lean modules are in the default build")
    return 1 if lost or stale or errors else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1] if len(sys.argv) > 1 else pathlib.Path(__file__).resolve().parents[1]))
