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

# What Object declares by hand (core/object/object.cpp:1990-2054 at 6b1d992). ClassDB has
# it, and extension_api.json leaves it out: name, whether a script declares it for the
# engine to call, result, parameters.
OBJECT_METHODS = [
    ("free", False, "", []),
    ("_init", True, "", []),
    ("_to_string", True, "String", []),
    ("_notification", True, "", [("what", "int")]),
    ("_set", True, "bool", [("property", "StringName"), ("value", "Variant")]),
    ("_get", True, "Variant", [("property", "StringName")]),
    ("_get_property_list", True, "typedarray::Dictionary", []),
    ("_validate_property", True, "", [("property", "Dictionary")]),
    ("_property_can_revert", True, "bool", [("property", "StringName")]),
    ("_property_get_revert", True, "Variant", [("property", "StringName")]),
    ("_iter_init", True, "bool", [("iter", "Array")]),
    ("_iter_next", True, "bool", [("iter", "Array")]),
    ("_iter_get", True, "Variant", [("iter", "Variant")]),
]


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
        if c["name"] == "Object":
            for name, virtual, result, parameters in OBJECT_METHODS:
                line("method", name, "v" * virtual, 0, 0, result, *(f for n, t in parameters for f in (n, t, "")))
        for p in c.get("properties", []):
            line("property", p["name"], p["type"], p.get("getter", ""), p.get("setter", ""), p.get("index", -1))
        # ClassDB also lists these indexed properties (6b1d992, scene/3d/physics/joints/pin_joint_3d.cpp:39-41).
        # The API dump omits names with a slash (core/extension/extension_api_dump.cpp:1237-1240).
        if c["name"] == "PinJoint3D":
            for e in c.get("enums", []):
                if e["name"] == "Param":
                    for v in e["values"]:
                        line("property", "params/" + v["name"].removeprefix("PARAM_").lower(), "float", "get_param", "set_param", v["value"])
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
