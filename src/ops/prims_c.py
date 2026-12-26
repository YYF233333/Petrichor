"""Takes scalar functions from the C that Lean emits for lean/Ops, and
checks that what the build compiles of it needs nothing of Lean's runtime.

The emitted file also holds a boxed wrapper of each definition and the
module's initializer, which call into the runtime. The extension is a shared
library: an undefined symbol is no error on ELF until the library loads. So
these are left out of what the build compiles, rather than left to a linker
to discard, and the compiled object is checked for references to the runtime.

    python src/ops/prims_c.py cross <prims.gen.c> <include> <clang> <nm> <dir>

compiles the extracted C with the compiler's own headers alone, which is all
it includes, for each target that a release ships to, unoptimized and
optimized, and checks each object.
"""

import os
import re
import subprocess
import sys

INITIALIZER = r"(?:runtime_|meta_)?initialize_"
# Lean's runtime and mimalloc, module initializers, and Lean's names for its
# own definitions and a package's; Mach-O and 32-bit Windows put an
# underscore before a C name.
RUNTIME = re.compile(rf"_{{0,2}}(lean_|mi_)|_?({INITIALIZER}|_init_|l_|lp_)")
BOXED = "___boxed", "_00__boxed"

_DEFINITION = re.compile(r"^.*?\b(\w+)\([^()]*\)\s*\{$")
_DECLARATION = re.compile(r"^.*?\b(\w+)\s*(\([^()]*\))?\s*(=[^;]*)?;$")
_STRING = re.compile(r'"(?:\\.|[^"\\])*"')


def _parse(path):
    """The file's prologue of preprocessor lines, and its top-level functions
    and variables: {name: lines} of each definition, {name: line} of each
    declaration, and the names of the variables."""
    prologue, definitions, declarations, variables = [], {}, {}, set()
    current, depth, cplusplus = None, 0, False
    with open(path, encoding="utf-8") as file:
        lines = file.read().splitlines()
    for number, line in enumerate(lines, 1):
        if current is not None:
            current.append(line)
            code = _STRING.sub('""', line)
            depth += code.count("{") - code.count("}")
            if depth == 0:
                current = None
            continue
        # Only `extern "C" {` and its `}` are under `#ifdef __cplusplus`.
        if line.startswith("#ifdef __cplusplus"):
            cplusplus = True
        elif cplusplus:
            cplusplus = not line.startswith("#endif")
        elif line.startswith("#"):
            if not definitions and not declarations:
                prologue.append(line)
        elif line.strip() and not line.startswith("//"):
            match = _DEFINITION.match(line)
            if match:
                current = [line]
                definitions[match.group(1)] = current
                depth = 1
                continue
            match = _DECLARATION.match(line)
            if not match:
                raise ValueError(f"{path}:{number}: a line of a form that prims_c.py does not know: {line}")
            declarations[match.group(1)] = line
            if not match.group(2):
                variables.add(match.group(1))
    if current is not None:
        raise ValueError(f"{path}: the definition of {next(reversed(definitions))} does not end")
    return prologue, definitions, declarations, variables


def _checked(emitted, names):
    """Check one module before combining its scalar functions with the others."""
    prologue, definitions, declarations, variables = _parse(emitted)
    if names is None:
        names = [name for name in definitions if name.startswith("pet_engine_")]
    names = set(names)
    module = str(emitted)
    for name in names:
        if name not in definitions:
            raise ValueError(f"{emitted}: no definition of {name}, which a row of lean/Ops/Table.lean names")
    for name in definitions:
        if name not in names and not name.endswith(BOXED) and not re.match(INITIALIZER, name):
            raise ValueError(f"{module} compiles {name}, which is not among its scalar exports")
    others = (set(definitions) | variables) - names
    for name in names:
        body = "\n".join(definitions[name])
        if "lean_object" in body:
            raise ValueError(
                f"{name} ({module}) uses a boxed value, which needs Lean's runtime; "
                "write an Int64 constant as (n : UInt64).toInt64"
            )
        used = others & set(re.findall(r"[A-Za-z_]\w*", _STRING.sub('""', body)))
        if used:
            raise ValueError(f"{name} ({module}) uses {', '.join(sorted(used))}, which the build leaves out")
    return prologue, [(declarations[name], definitions[name]) for name in definitions if name in names]


def extract(emitted, names, engine_modules, out_c, out_h):
    """Compile the Σ④ rows and the engine functions into one object for the
    symbol and cross-target checks."""
    prologue, functions = _checked(emitted, names)
    for path in engine_modules:
        _, calls = _checked(path, None)
        functions.extend(calls)
    # Native code compiles this file too. No line here stops
    # -ffp-contract=fast, under which clang fuses two operations that it has
    # inlined into one place: whoever compiles this must not pass it.
    prologue = prologue + [
        "// Each operation on a float rounds once, to binary64 (spec §4.4.1).",
        "#if __FLT_EVAL_METHOD__ != 0 || defined(__FAST_MATH__)",
        "#error this compiler keeps other bits of a float than the spec says",
        "#endif",
        "#if defined(__clang__)",
        "#pragma STDC FP_CONTRACT OFF",
        "#endif",
    ]
    note = "from the C that Lean emitted for lean/Ops by src/ops/prims_c.py. Do not edit."
    with open(out_c, "w", encoding="utf-8", newline="\n") as out:
        out.write(f"// The primitives, {note}\n")
        out.write("".join(line + "\n" for line in prologue))
        out.write('#include "prims.gen.h"\n')
        out.write("".join(line + "\n" for _, body in functions for line in body))
    with open(out_h, "w", encoding="utf-8", newline="\n") as out:
        out.write(f"// The primitives' declarations, {note}\n")
        out.write("#pragma once\n#include <stdint.h>\n#ifdef __cplusplus\nextern \"C\" {\n#endif\n")
        out.write("".join(decl.removeprefix("LEAN_EXPORT ") + "\n" for decl, _ in functions))
        out.write("#ifdef __cplusplus\n}\n#endif\n")


def check(nm, obj, names):
    """Checks that the object defines each of `names` and refers to nothing
    of Lean's runtime, and tells what it does refer to."""
    listing = subprocess.run([nm, obj], capture_output=True, text=True, check=True).stdout
    defined, undefined = set(), set()
    for line in listing.splitlines():
        words = line.split()
        if len(words) < 2:
            continue
        kind, name = words[-2:]
        if kind == "U":
            undefined.add(name)
        else:
            defined.add(name[1:] if name[1:] in names else name)
    missing = sorted(set(names) - defined)
    if missing:
        raise ValueError(f"{obj} does not define {', '.join(missing)}; is {nm} reading it?")
    runtime = sorted(name for name in undefined if RUNTIME.match(name))
    if runtime:
        raise ValueError(f"{obj} refers to Lean's runtime: {', '.join(runtime)}")
    return f"defines {len(names)} scalar functions; undefined: {' '.join(sorted(undefined)) or 'none'}"


# Each platform a release ships to, as clang names it.
TARGETS = (
    "x86_64-pc-windows-msvc",
    "i686-pc-windows-msvc",
    "x86_64-unknown-linux-gnu",
    "arm64-apple-macos11",
    "aarch64-linux-android24",
    "armv7a-linux-androideabi24",
    "arm64-apple-ios12",
    "wasm32-unknown-emscripten",
)


def cross(source, include, clang, nm, out_dir):
    with open(os.path.join(os.path.dirname(source), "prims.gen.h"), encoding="utf-8") as file:
        names = re.findall(r"\b(pet_\w+)\(", file.read())
    os.makedirs(out_dir, exist_ok=True)
    for target in TARGETS:
        for opt in ("-O0", "-O2"):
            obj = os.path.join(out_dir, f"prims.{target}{opt}.o")
            subprocess.run([clang, f"--target={target}", "-nostdlibinc", "-std=c11", "-ffp-contract=off", opt, "-I", include, "-c", source, "-o", obj], check=True)
            print(f"{target} {opt}: {check(nm, obj, names)}")


if __name__ == "__main__":
    if len(sys.argv) != 7 or sys.argv[1] != "cross":
        sys.exit("usage: prims_c.py cross <prims.gen.c> <include> <clang> <nm> <dir>")
    try:
        cross(*sys.argv[2:])
    except (ValueError, subprocess.CalledProcessError) as error:
        sys.exit(str(error))
