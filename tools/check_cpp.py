"""Fails on C++ in the sources that is known to go wrong in a way no compiler
reports: each message says why and what to write instead."""

import re
import sys

GODOT_VALUE = r"(?:godot::)?(?:String|StringName|Variant|Array|Dictionary|NodePath|Callable|Signal|Packed\w+Array|TypedArray<[^;=]*>)"
GLOBAL_VALUE = re.compile(r"^(?:(?:static|const|thread_local|inline)\s+)*" + GODOT_VALUE + r"\s+[\w:]+\s*(?:[=;{\[]|\(\")")
SINGLE_LINE_ENUM_MEMBER = re.compile(r"\benum\s+class\s+\w+[^{;]*\{[^}]*\}\s*\w")
LOADER_LOAD = "ResourceLoader::get_singleton()->load("
GET_EXTENSION = re.compile(r"\bget_extension\(\s*[^)\s]")
STRING_TO_NUMBER = re.compile(r"\b(?:std::)?sto(?:i|l|ul|ll|ull|f|d|ld)\s*\(")
PROCESS_END = re.compile(r"(?<![\w.>:])(?:std::|::)?(?:abort|exit|_Exit|quick_exit|terminate)\s*\(")
TOOLS_ENABLED = re.compile(r"\bTOOLS_ENABLED\b")
CLI = re.compile(r"(?:^|/)src/pet/")
SHARED = re.compile(r"(?:^|/)src/(?:bytecode|compiler|runtime)/")
PIPELINE = re.compile(r"(?:^|/)src/compiler/[^/]+/")
INCLUDE = re.compile(r"\s*#\s*include\b")
OLD_COMPILER_HEADER = re.compile(r'\s*#\s*include\s*["<](compiler/[^/">]+\.h)[">]')
# The one header of the old compiler that the new pipeline keeps.
KEPT_HEADERS = {"compiler/builtin_api.h"}


def strip(text):
    """The code with comments blanked and literals emptied, line for line, and
    the line and contents of each string literal."""
    code, literals = [], []
    i, n = 0, len(text)
    while i < n:
        if text.startswith("//", i):
            end = text.find("\n", i)
            i = n if end < 0 else end
            continue
        if text.startswith("/*", i):
            end = text.find("*/", i + 2)
            end = n if end < 0 else end + 2
            code.append("\n" * text.count("\n", i, end))
            i = end
            continue
        c = text[i]
        if c in "'\"":
            j = i + 1
            while j < n and text[j] != c:
                j += 2 if text[j] == "\\" else 1
            if c == '"':
                literals.append((text.count("\n", 0, i) + 1, text[i + 1 : j]))
            code.append(c + c)
            i = j + 1
            continue
        code.append(c)
        i += 1
    return "".join(code), literals


def nested_conditionals(code):
    """The lines where a conditional sits unparenthesized in the else branch
    of another, as `a ? 1 : b ? -1 : 0`."""
    # For each depth of brackets: the ? still waiting for their :, and whether
    # an else branch is open.
    depths, line = [[0, False]], 1
    for i, c in enumerate(code):
        if c == "\n":
            line += 1
        elif c in "([{":
            depths.append([0, False])
        elif c in ")]}":
            if len(depths) > 1:
                depths.pop()
        elif c in ";,":
            depths[-1] = [0, False]
        elif c == "?":
            if depths[-1][1]:
                yield line
            depths[-1][0] += 1
        elif c == ":" and depths[-1][0] and code[i - 1] != ":" and code[i + 1 : i + 2] != ":":
            depths[-1] = [depths[-1][0] - 1, True]


def check(path, text):
    path = path.replace("\\", "/")
    code, literals = strip(text)
    for line, literal in literals:
        if "§" in literal:
            yield line, "a string cites a spec section, which the reader of a diagnostic cannot look up and which moves as the spec changes; let the message state the reason itself instead."
    lines = text.split("\n")
    for line, each in enumerate(code.split("\n"), 1):
        if PIPELINE.search(path) and INCLUDE.match(each):
            header = OLD_COMPILER_HEADER.match(lines[line - 1])
            if header and header.group(1) not in KEPT_HEADERS:
                yield line, "the new pipeline under src/compiler/<area>/ is built beside the old compiler, which is frozen and is deleted when the new one replaces it, so it takes nothing from it; include the headers of src/compiler/<area>/ instead (only compiler/builtin_api.h stays)."
        if STRING_TO_NUMBER.search(each):
            yield line, "std::sto* throws on bad input or overflow, which ends the editor with its unsaved work as engine builds disable exceptions, and the floating-point ones follow the host's locale; parse with std::from_chars from <charconv> instead."
        if PROCESS_END.search(each) and not CLI.search(path):
            yield line, "library code runs inside the editor, where ending the process loses every unsaved change; report the broken state and recover, or give a definite diagnostic instead."
        if TOOLS_ENABLED.search(each) and SHARED.search(path):
            yield line, "SConstruct leaves TOOLS_ENABLED out of bytecode, compiler and runtime so that the editor, the debug template and the compiler tests share their objects, which makes this always false, in the editor too; put editor-only code in src/adapter/ instead."
        if LOADER_LOAD in each and "CACHE_MODE_" not in each:
            yield line, "a Variant made from the Ref that godot-cpp's load() returns releases a script of this language once too often; load with load_resource() instead."
        if GET_EXTENSION.search(each):
            yield line, "the engine frees the GDExtension that get_extension() wraps after it has closed this library, which crashes the editor as it quits; find this extension's file by entry_symbol among get_loaded_extensions() instead."
        if GLOBAL_VALUE.match(each):
            yield line, "a godot-cpp value at namespace scope is made as the library loads, before godot-cpp is ready, and Windows refuses the library (error 1114); use a standard type or a static inside a function instead."
        if SINGLE_LINE_ENUM_MEMBER.search(each):
            yield line, "clang-format lays out an enum and a member declared in one line poorly; declare the enum on its own lines instead."
    for line in nested_conditionals(code):
        yield line, "clang-format lays out a conditional in the else branch of another poorly; use if/else, a named temporary or parentheses instead."


def main():
    errors = []
    for path in sys.argv[1:]:
        with open(path, encoding="utf-8") as file:
            errors += [f"{path}:{line}: {message}" for line, message in sorted(check(path, file.read()))]
    for error in errors:
        print(error, file=sys.stderr)
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
