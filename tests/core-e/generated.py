"""Check the actual outputs after SCons, including a switch of Godot API."""

import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "src/library"))
from builtin_rows import rows


def check(api, build):
    expected = [line for _, (line, _) in sorted(rows(json.loads(api.read_text(encoding="utf-8"))).items())]
    lean = ROOT / "build/gen/lean/builtins.e"
    cpp = build / "gen/library/builtins.gen.inc"
    signatures = re.findall(r'^\s*\{ "[^"]+", "([^"]+)", Builtin::', cpp.read_text(encoding="utf-8"), re.M)
    for source, actual in [(lean, lean.read_text(encoding="utf-8").splitlines()), (cpp, signatures)]:
        if not expected or actual != expected:
            first = next((i for i, (a, b) in enumerate(zip(expected, actual)) if a != b), min(len(expected), len(actual)))
            sys.exit(f"{source}: {len(actual)} rows, {api} expects {len(expected)}. Row {first + 1}: "
                     f"{actual[first:first+1]} vs {expected[first:first+1]}. Rebuild the selected API in this tree.")
    print(f"{len(expected)} signatures in both outputs for {api.name}")


if __name__ == "__main__":
    if len(sys.argv) != 3:
        sys.exit("usage: python tests/core-e/generated.py extension_api.json build-directory")
    check(*map(Path, sys.argv[1:]))
