"""Writes engine.txt: the names that the verifier has to know of the engine.

    python lean/Meaning/engine.py thirdparty/godot-cpp/gdextension/extension_api-4-8.json

A line is a word and names. A program that uses one of these names for something else is refused
(docs/spec 2.1.1.2, 2.2.2a, 2.3.3a), or means the engine's (3.5.2.2b).
"""
import json
import pathlib
import sys

SLICE = ["Object", "RefCounted", "Resource", "Node", "Timer", "Gradient"]


def names(c):
    """`free` is a method of every object that the description does not have (6b1d992 core/object/object.cpp:1990)."""
    own = {"free"} if c["name"] == "Object" else set()
    enums = [n for e in c.get("enums", []) for n in [e["name"], *(v["name"] for v in e["values"])]]
    return sorted({x["name"] for k in ("methods", "properties", "signals", "constants", "members") for x in c.get(k, [])
                   if not x.get("is_virtual")} | set(enums) | own)


api = json.load(open(sys.argv[1], encoding="utf-8"))
classes = {c["name"]: c for c in api["classes"]}
builtin = {c["name"]: c for c in api["builtin_classes"]}
lines = [
    ["classes", *sorted({*classes, *(s["name"] for s in api["singletons"])})],
    ["builtins", *sorted(builtin)],
    ["functions", *sorted(f["name"] for f in api["utility_functions"])],
    *(["members:" + n, *names(classes[n])] for n in SLICE),
    *(["virtuals:" + n, *sorted(m["name"] for m in classes[n].get("methods", []) if m["is_virtual"])] for n in SLICE),
    ["methods:Dictionary", *sorted(m["name"] for m in builtin["Dictionary"]["methods"])],
    ["parts", *sorted({n for c in builtin.values() for n in names(c) if not any(m["name"] == n for m in c.get("methods", []))})],
]
head = "# From " + api["header"]["version_full_name"] + ", by engine.py. Do not edit.\n"
out = pathlib.Path(__file__).with_name("engine.txt")
out.write_text(head + "".join(" ".join(x) + "\n" for x in lines), encoding="utf-8", newline="\n")
