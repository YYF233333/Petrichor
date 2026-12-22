"""Checks a solved problem against its manifest.

    python tools/accept_problem.py Problems/P01.json
    python tools/accept_problem.py --manifest-rev <problem-commit> Problems/P01.json
    python tools/accept_problem.py --freeze Problems/P01.json   (setter: record hashes)

Run from lean/. Take the manifest from the problem commit (--manifest-rev), so
that a solver cannot edit the list it is checked against. A manifest names:
  goals     [[theorem, goal]]: each theorem must have exactly the frozen goal's type;
  editable  the files the solver may change or create;
  frozen    path -> SHA-256 of every other file the build reads (lean sources,
            lakefile, toolchain, fixtures, this script), written by --freeze,
            which refuses files git does not track;
  commands  extra commands that must exit 0 (an implementation problem's
            speed line or sample run), each with a time limit in seconds.
Exit status 0 means accepted; every failed check is printed.
"""
import argparse
import hashlib
import json
import os
import pathlib
import re
import signal
import subprocess
import sys
import tempfile

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
ALLOWED_MANIFEST_KEYS = {
    "problem", "statement", "rules", "goals", "editable",
    "depends_files", "frozen", "commands", "export_entries",
}

# Written forms an editable file may not contain (after comments are removed).
FORBIDDEN = [
    (r"\baxiom\b", "axiom"),
    (r"\bsorry\b", "sorry"),
    (r"\badmit\b", "admit"),
    (r"\bnative_decide\b", "native_decide"),
    (r"\bimplemented_by\b", "implemented_by"),
    (r"\bextern\b", "extern"),
    (r"\bunsafe\b", "unsafe"),
    (r"\bpartial\b", "partial"),
    (r"\bopaque\b", "opaque"),
    (r"\bset_option\b", "set_option"),
    (r"\bcsimp\b", "csimp"),
    (r"\brun_cmd\b|\brun_elab\b|\brun_meta\b|#eval\b", "running code at elaboration"),
    (r"^\s*(?:macro|macro_rules|syntax|elab|elab_rules|declare_syntax_cat)\b", "new syntax or elaborator"),
    (r"\bLean\.(?:Elab|Meta|Compiler)\b", "meta-programming"),
    (r"\bprivate\s+import\b|^\s*open\s+private\b", "open private"),
]
ALLOWED_IMPORTS = re.compile(r"^(?:Problems|CoreE|CoreK|Ops|KArtifact|Admit|Types|Front|Migrate|CheckTotal|Std|Init)(?:\.|$)")


def strip_comments(text):
    """Removes `--` line comments, nested `/- -/` block comments and string literals."""
    out, i, depth, n = [], 0, 0, len(text)
    while i < n:
        if depth == 0 and text.startswith("--", i):
            j = text.find("\n", i)
            i = n if j < 0 else j
        elif text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth > 0 and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth > 0:
            i += 1
        elif text[i] == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            out.append('""')
            i = j + 1
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


PROBLEM_FILE = re.compile(r"^lean/Problems/P\d+\.(?:lean|json)$")


def frozen_candidates(repo, depends=()):
    """Every file the build or the tests read, relative to the repository root.
    Other problems' files are left out, except those this problem depends on."""
    lean = repo / "lean"
    files = [p for p in lean.rglob("*.lean") if ".lake" not in p.parts]
    files += [lean / "lakefile.toml", lean / "lean-toolchain", lean / "lake-manifest.json",
              lean / "tools" / "accept_problem.py"]
    for d in ("tests/core-e", "tests/core-k"):
        files += [p for p in (repo / d).rglob("*") if p.is_file()]
    rels = sorted(p.relative_to(repo).as_posix() for p in files)
    return [f for f in rels if not PROBLEM_FILE.match(f) or f in depends]


def run(cmd, cwd, timeout):
    """Ends the whole process tree at the time limit: lake starts lean, which would run on."""
    posix = sys.platform != "win32"
    p = subprocess.Popen(cmd, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                         encoding="utf-8", errors="replace", start_new_session=posix)
    try:
        out, _ = p.communicate(timeout=timeout)
        return p.returncode, out
    except subprocess.TimeoutExpired:
        if posix:
            os.killpg(p.pid, signal.SIGKILL)
        else:
            subprocess.run(["taskkill", "/T", "/F", "/PID", str(p.pid)], capture_output=True)
        p.communicate()
        return None, f"timed out after {timeout} s"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("manifest")
    ap.add_argument("--manifest-rev", help="read the manifest from this commit")
    ap.add_argument("--freeze", action="store_true", help="setter: record the frozen hashes")
    ap.add_argument("--no-build", action="store_true", help="only the static checks")
    args = ap.parse_args()
    lean = pathlib.Path.cwd()
    repo = lean.parent
    mpath = lean / args.manifest
    if args.manifest_rev:
        rel = mpath.relative_to(repo).as_posix()
        text = subprocess.run(["git", "show", f"{args.manifest_rev}:{rel}"], cwd=repo, capture_output=True,
                              text=True, encoding="utf-8", check=True).stdout
        man = json.loads(text)
    else:
        man = json.loads(mpath.read_text(encoding="utf-8"))
    unknown_keys = sorted(set(man.keys()) - ALLOWED_MANIFEST_KEYS)
    if unknown_keys:
        print(f"FAIL unknown manifest keys: {unknown_keys} (allowed: {sorted(ALLOWED_MANIFEST_KEYS)})")
        return 1
    editable = set(man["editable"])

    if args.freeze:
        keep = [f for f in frozen_candidates(repo, man.get("depends_files", [])) if f not in editable]
        # A file outside git (a test's leftover output) is missing from every clean checkout.
        tracked = set(subprocess.run(["git", "ls-files"], cwd=repo, capture_output=True, text=True,
                                     encoding="utf-8", check=True).stdout.splitlines())
        untracked = [f for f in keep if f not in tracked]
        if untracked:
            print("  " + "\n  ".join(untracked))
            print("FAIL nothing is frozen: git does not track these files. Add or remove them first")
            return 1
        man["frozen"] = {f: sha(repo / f) for f in keep}
        mpath.write_text(json.dumps(man, indent=1, ensure_ascii=False) + "\n", encoding="utf-8", newline="\n")
        print(f"froze {len(keep)} files")
        return 0

    fails = []
    # 1. Frozen files are unchanged, and no other file the build reads was added.
    for f, h in man["frozen"].items():
        p = repo / f
        if not p.exists():
            fails.append(f"frozen file missing: {f}")
        elif sha(p) != h:
            fails.append(f"frozen file changed: {f}")
    known = set(man["frozen"]) | editable | {mpath.relative_to(repo).as_posix()}
    for f in frozen_candidates(repo, man.get("depends_files", [])):
        if f not in known:
            fails.append(f"file outside the editable list: {f}")
    # 2. Editable files use none of the forbidden forms and import only the package.
    for f in sorted(editable):
        p = repo / f
        if not p.exists():
            fails.append(f"editable file missing: {f}")
            continue
        code = strip_comments(p.read_text(encoding="utf-8"))
        for pat, what in FORBIDDEN:
            for m in re.finditer(pat, code, re.M):
                line = code.count("\n", 0, m.start()) + 1
                fails.append(f"{f}:{line}: forbidden: {what}")
        for m in re.finditer(r"^\s*import\s+(\S+)", code, re.M):
            if not ALLOWED_IMPORTS.match(m.group(1)):
                fails.append(f"{f}: import {m.group(1)} is outside the package")
    if fails or args.no_build:
        return report(fails)

    # 3. The package, the problem's modules and the tests.
    mods = sorted({f[len("lean/"):-len(".lean")].replace("/", ".") for f in editable if f.endswith(".lean")})
    for cmd in [["lake", "build"]] + [["lake", "build", m] for m in mods]:
        code, out = run(cmd, lean, 3600)
        if code != 0:
            fails.append(f"{' '.join(cmd)} failed:\n{out[-3000:]}")
    for exe in ["corek-test", "coree-test"]:
        code, out = run([f"./.lake/build/bin/{exe}.exe" if sys.platform == "win32" else f"./.lake/build/bin/{exe}"],
                        lean, 600)
        tail = out.strip().splitlines()[-1:] or ["(no output)"]
        if code != 0 or "passed" not in tail[0]:
            fails.append(f"{exe}: {tail[0]}")
    for c in man.get("commands", []):
        code, out = run(c["cmd"], lean, c["timeout"])
        if code != 0:
            fails.append(f"{' '.join(c['cmd'])}: {out[-2000:]}")
    if fails:
        return report(fails)

    # 4. Each theorem has its goal's type and uses only the three standard axioms.
    with tempfile.TemporaryDirectory() as d:
        chk = pathlib.Path(d) / "Check.lean"
        lines = [f"import {m}" for m in mods] + ["import Problems.Goals", ""]
        for thm, goal in man["goals"]:
            lines += [f"example : {goal} := {thm}", f"#print axioms {thm}"]
        for ent in man.get("export_entries", []):
            lines += [f"#print axioms {ent}"]
        chk.write_text("\n".join(lines) + "\n", encoding="utf-8")
        code, out = run(["lake", "env", "lean", str(chk)], lean, 1200)
        if code != 0:
            fails.append(f"goal check failed:\n{out[-3000:]}")
        for thm in [t for t, _ in man["goals"]] + list(man.get("export_entries", [])):
            m = re.search(rf"'{re.escape(thm)}' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])", out)
            if not m:
                fails.append(f"{thm}: no axiom report")
                continue
            used = {a.strip() for a in (m.group(2) or "").split(",") if a.strip()}
            if not used <= ALLOWED_AXIOMS:
                fails.append(f"{thm}: axioms {sorted(used - ALLOWED_AXIOMS)}")
            print(f"{thm}: axioms {sorted(used)}")
    return report(fails)


def report(fails):
    for f in fails:
        print("FAIL", f)
    print("ACCEPTED" if not fails else f"REJECTED ({len(fails)} problems)")
    return 0 if not fails else 1


if __name__ == "__main__":
    sys.exit(main())
