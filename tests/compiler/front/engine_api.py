"""Writes the engine's classes from an extension_api.json for the compiler's tests, which
run without the engine: what the editor copies from ClassDB
(src/compiler/snapshot/engine_api.h). tests/compiler/front/engine_table.cpp reads it.

A line for each thing, its fields between tabs; what belongs to a class follows it.

    class     name, parent, can_instantiate, is_singleton
    method    name, flags (v virtual, s static, a vararg), defaults, hash, result,
              then name, type and default of each parameter
    property  name, type, getter, setter, index
    signal    name, then name and type of each parameter
    constant  name, value
    enum      name, is_bitfield, then name and value of each case

Types are as extension_api.json writes them.

    python tests/compiler/front/engine_api.py <extension_api.json> <out.txt>
"""

import json
import sys


def generate(api_path, out_path):
    with open(api_path, encoding="utf-8") as file:
        api = json.load(file)
    singletons = {s["type"] for s in api["singletons"]}
    lines = []

    def line(*fields):
        fields = [str(int(f)) if isinstance(f, bool) else str(f) for f in fields]
        lines.append("\t".join(f.replace("\\", "\\\\").replace("\t", "\\t").replace("\n", "\\n") for f in fields))

    for c in api["classes"]:
        line("class", c["name"], c.get("inherits", ""), c["is_instantiable"], c["name"] in singletons)
        for m in c.get("methods", []):
            arguments = m.get("arguments", [])
            flags = "v" * m["is_virtual"] + "s" * m["is_static"] + "a" * m["is_vararg"]
            defaults = sum("default_value" in a for a in arguments)
            parameters = [f for a in arguments for f in (a["name"], a["type"], a.get("default_value", ""))]
            line("method", m["name"], flags, defaults, m.get("hash", 0), m.get("return_value", {}).get("type", ""), *parameters)
        for p in c.get("properties", []):
            line("property", p["name"], p["type"], p.get("getter", ""), p.get("setter", ""), p.get("index", -1))
        for s in c.get("signals", []):
            line("signal", s["name"], *(f for a in s.get("arguments", []) for f in (a["name"], a["type"])))
        for k in c.get("constants", []):
            line("constant", k["name"], k["value"])
        for e in c.get("enums", []):
            line("enum", e["name"], e["is_bitfield"], *(f for v in e["values"] for f in (v["name"], v["value"])))
    with open(out_path, "w", encoding="utf-8", newline="\n") as file:
        file.write("\n".join(lines) + "\n")


if __name__ == "__main__":
    generate(*sys.argv[1:])
