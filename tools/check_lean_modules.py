"""Check Lean module coverage, stage boundaries and compiler-goal links.

`lake build` makes the default targets of lean/lakefile.toml and what they
import, and says nothing of a file that none of them reaches: its proofs are
never checked. This follows the imports from those targets and fails on any
other file, unless EXCEPT gives a reason for it, and verifies that every Lean
module linked from docs/compiler-goals.md connects to the production compiler.

Usage: python tools/check_lean_modules.py [repository]
"""
from collections import deque
import pathlib
import re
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
PRODUCTION = ("Admit", "Front.Entry", "Ops")
GOAL_LINK = re.compile(r"\]\(\.\./lean/([^)#\s]+\.lean)(?:#[^)]*)?\)")


def modules(folder, lean):
    return {".".join(p.relative_to(lean).with_suffix("").parts) for p in folder.rglob("*.lean")
            if ".lake" not in p.parts}


def closure(starts, disk, imports):
    seen, todo = set(), list(starts)
    while todo:
        m = todo.pop()
        if m in disk and m not in seen:
            seen.add(m)
            todo.extend(imports.get(m, ()))
    return seen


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


def goal_errors(root, disk, imports):
    goals = root / "docs/compiler-goals.md"
    if not goals.is_file():
        return
    production = closure(PRODUCTION, disk, imports)
    for rel in dict.fromkeys(GOAL_LINK.findall(goals.read_text(encoding="utf-8"))):
        mod = rel[:-5].replace("/", ".")
        if mod not in disk:
            yield f"docs/compiler-goals.md: lean/{rel} does not exist"
        elif not (closure((mod,), disk, imports) & production):
            yield f"docs/compiler-goals.md: lean/{rel} shares no module with the production compiler ({', '.join(PRODUCTION)})"


def main(repository):
    root = pathlib.Path(repository).resolve()
    lean = root / "lean"
    config = tomllib.loads((lean / "lakefile.toml").read_text(encoding="utf-8"))
    disk = modules(lean, lean)
    all_imports = {m: lean_source.imports(lean / (m.replace(".", "/") + ".lean")) for m in disk}
    seen = closure(roots(lean, config), disk, all_imports)
    imports = {m: all_imports[m] for m in seen}
    errors = [*boundary_errors(imports), *admission_errors(lean, config), *goal_errors(root, disk, all_imports)]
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
