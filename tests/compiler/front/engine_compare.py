"""Compares what the tests know of the engine's classes (engine_api.py, from
extension_api.json) with what a running engine's ClassDB has (engine_classdb.gd), in both
directions. The editor's front end reads ClassDB, so whatever differs is something that the
tests cannot show. Left out is what the front end leaves out too (is_hidden in
src/compiler/engine/host_facts.cpp).

    python tests/compiler/front/engine_compare.py <engine_api.txt> <classdb.txt>
"""

import collections
import re
import sys


def read(path):
    """The lines of each class by their kind and name, and of the classes themselves."""
    found = {}
    owner = None
    with open(path, encoding="utf-8") as file:
        for text in file:
            fields = [re.sub(r"\\(.)", lambda m: {"t": "\t", "n": "\n"}.get(m[1], m[1]), f) for f in text.rstrip("\n").split("\t")]
            if fields[0] == "class":
                owner = fields[1]
            if not hidden(fields[0], fields[1], fields[2:]):
                found[(owner, fields[0], fields[1])] = fields[2:]
    return found


def hidden(kind, name, fields):
    virtual = kind == "method" and "v" in fields[0]
    return kind in ("method", "property", "signal") and not virtual and (name.startswith("_") or "/" in name)


def plain(kind, fields, has_hash):
    """Without what only one side has: the hash of a method, the index of a property."""
    fields = list(fields)
    if kind == "method":
        if has_hash:
            del fields[2]
        # The defaults, whose blanks depend on who writes them.
        for i in range(5, len(fields), 3):
            fields[i] = re.sub(r"\s+", "", fields[i])
    if kind == "property" and has_hash:
        fields = fields[:3]
    return fields


def main(api_path, classdb_path):
    api, classdb = read(api_path), read(classdb_path)
    classes = {owner for owner, kind, _ in api if kind == "class"}
    only_there = sorted({owner for owner, kind, _ in classdb if kind == "class"} - classes)
    print(f"{len(classes)} classes in the API file; ClassDB has {len(only_there)} more: {' '.join(only_there)}")
    differences = collections.defaultdict(list)
    compared = 0
    for key in sorted(api.keys() | {k for k in classdb if k[0] in classes}):
        owner, kind, name = key
        if key not in classdb:
            differences[f"{kind}: only in the API file"].append(f"{owner}.{name}")
        elif key not in api:
            differences[f"{kind}: only in ClassDB"].append(f"{owner}.{name}")
        else:
            compared += 1
            ours, theirs = plain(kind, api[key], True), plain(kind, classdb[key], False)
            if ours != theirs:
                differences[f"{kind}: not the same"].append(f"{owner}.{name}: {ours} and in ClassDB {theirs}")
    print(f"{compared} things compared")
    for what, of in sorted(differences.items()):
        print(f"\n{what}: {len(of)}")
        for line in of[:40]:
            print("  " + line)
        if len(of) > 40:
            print(f"  and {len(of) - 40} more")
    return 1 if differences else 0


if __name__ == "__main__":
    sys.exit(main(*sys.argv[1:]))
