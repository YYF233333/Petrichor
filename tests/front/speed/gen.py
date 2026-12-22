"""Writes the scripts that Speed.lean measures: a body of k groups of statements, and
bodies of one kind of statement, 20 and 400 times, which show what grows.

    python tests/front/speed/gen.py <directory>
"""

import pathlib
import sys

HEAD = """class_name Gen
extends Node

var hp: int = 0
var speed: float = 1.0
var label: String = ""

func hurt(a: int, b: float) -> int:
	return a

func tag(s: String, k: int) -> String:
	return s

func body(x: int, y: int, z: float) -> int:
"""


def mixed(j):
    a = f"a{j}"
    return [f"var {a} := x + 1 - y", f"if {a} < 10:", f"\tx = hurt({a}, x - 2)", f"var t{j} := tag(label, {a} * 3 + y)",
            f"z = z * speed + {a}", "hurt(hp, (z))"]


KINDS = {
    "declare": lambda j: [f"var a{j} := x + 1 - y"],
    "assign": lambda j: ["x = x + 1 - y"],
    "member": lambda j: ["z = z * speed + speed"],
    "call": lambda j: ["hurt(x, z)"],
    "text": lambda j: ["tag(label, x)"],
    "if": lambda j: ["if x < 10:", "\tx = x - 2"],
}


def write(directory, name, kind, times):
    lines = [f"\t{line}\n" for j in range(times) for line in kind(j)]
    (directory / f"{name}_{times:04}.pet").write_text(HEAD + "".join(lines) + "\treturn x\n", encoding="utf-8", newline="\n")


def main():
    directory = pathlib.Path(sys.argv[1])
    directory.mkdir(parents=True, exist_ok=True)
    for times in (2, 20, 200):
        write(directory, "mixed", mixed, times)
    for name, kind in KINDS.items():
        for times in (20, 400):
            write(directory, f"only_{name}", kind, times)


main()
