"""Runs the programs of pairs.py in Godot and compares the two values of each pair.

    python tests/cases/agree.py SEEDS [GODOT] [--program EXE] [--library LIB]

Each pair of the seeds 1 to SEEDS is a program of its own (cut.py), so that one which cannot
run yet takes no other with it. What it shows of the constant, which Lean worked out, and of
the function, which the run time did, has to be the same. Where the compiler reports the
constant as one that always fails, the function has to end in a `ProgramError`.

A pair that does not run is counted by its reason, as steps.py does it.
"""

import argparse
import collections
import pathlib
import re
import sys

import cut
import pairs
import run
import steps


def programs(seed, of, without):
    """Each pair of the seed as a program without the others: number -> text."""
    text = pairs.program(str(seed), of, without)
    return {n: cut.reached(text, {f"pair{n}"}) or text for n in range(len(of))}


def attempt(texts, given):
    """Gives what the pairs show, and why others do not run: ((seed, number) -> entries, -> reason)."""
    projects = {f"pairs/{s}-{n}": run.Project(f"pairs/{s}-{n}", [run.File("pair.pet", text.encode(), 1, "")], []) for (s, n), text in texts.items()}
    some = [steps.Case(f"{s} {n}", f"pairs/{s}-{n}", "pair.pet", "", 0, [("new", []), (f"call pair{n}()", [])]) for s, n in texts]
    seen = {}
    waits = steps.attempt(some, projects, given, seen)
    key = lambda text: tuple(map(int, text.split()))
    return {key(k): v for k, v in seen.items()}, {key(k): v for k, v in waits.items()}


def main():
    options = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    options.add_argument("seeds", type=int)
    options.add_argument("godot", nargs="?", default=steps.GODOT)
    options.add_argument("--program", type=pathlib.Path, default=run.PROGRAM)
    options.add_argument("--library", type=pathlib.Path, default=run.LIBRARY)
    given = options.parse_args()
    steps.prepare()

    made = {seed: pairs.make(seed) for seed in range(1, given.seeds + 1)}
    texts = {(seed, n): text for seed, of in made.items() for n, text in programs(seed, of, ()).items()}
    seen, waits = attempt(texts, given)
    fails = {key for key, why in waits.items() if why.startswith("no program: an error, const_fails")}
    again = {}
    for seed in sorted({s for s, _ in fails}):
        numbers = [n for s, n in fails if s == seed]
        cuts = programs(seed, made[seed], numbers)
        again |= {(seed, n): cuts[n] for n in numbers}
    second, waiting = attempt(again, given) if again else ({}, {})
    waits = {k: why for k, why in waits.items() if k not in fails} | waiting

    same = failed = 0
    wrong = []
    for key, said in {**seen, **second}.items():
        shown = steps.lines_of(said["steps"][1]) if "steps" in said else [("ended", said["ended"])]
        shown = [s for s in shown if not steps.engine_only(*s)]
        lines = [text for kind, text in shown if kind == "print"]
        error = next((steps.ERROR.fullmatch(text.strip()) for kind, text in shown if kind == "error"), None)
        if key in fails and error and not lines:
            failed += 1
        elif key not in fails and len(shown) == len(lines) == 2 and lines[0] == lines[1]:
            same += 1
        else:
            wrong.append((key, shown))
    for (seed, n), shown in sorted(wrong):
        pair = made[seed][n]
        print(f"\nseed {seed}, pair {n}: {pair.type} = {pair.expression}")
        print("  the constant always fails" if (seed, n) in fails else "", *(f"  {kind}: {text.strip()}" for kind, text in shown), sep="\n")
    count = sum(map(len, made.values()))
    print(f"\n{count} pairs of {given.seeds} seeds: {same} have one value, {failed} fail in both, {len(wrong)} do not agree, {len(waits)} are not run:")
    for why, n in collections.Counter(re.sub(r"\d+", "N", w) for w in waits.values()).most_common():
        print(f"  {n:5}  {why}")
    return 1 if wrong else 0


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    sys.exit(main())
