#!/usr/bin/env python

import atexit
import os
import pathlib
import re
import shutil
import subprocess
import sys

if sys.platform == "win32":
    import msvcrt
else:
    import fcntl

# Finding MSVC runs vcvarsall.bat, nearly a second on every build; SCons can
# keep what it found (in ~/.scons_msvc_cache.json).
os.environ.setdefault("SCONS_CACHE_MSVC_CONFIG", "1")

# The editor library is the one the tests and benchmarks load.
ARGUMENTS.setdefault("target", "editor")
# Clang on every platform. godot-cpp reads use_llvm only for Windows and Linux,
# whose defaults are MSVC and GCC; the others build with clang already. On
# Windows it is clang-cl, which keeps MSVC's linker, runtime and PDB debug
# information (thirdparty/godot-cpp/tools/windows.py:120-122); on Linux,
# clang++, which links libstdc++ as GCC did (tools/linux.py:17-19, 48-56).
ARGUMENTS.setdefault("use_llvm", "yes")
# godot-cpp otherwise builds for the build machine's own macOS version
# (thirdparty/godot-cpp/tools/macos.py:58-60); the engine's arm64 builds target
# 11.0 (platform/macos/detect.py:109-111, ed1daf0). LLVM's release of clang,
# which CI builds with, finds the SDK only through -isysroot or SDKROOT
# (clang/lib/Driver/ToolChains/Darwin.cpp:2361-2377, llvmorg-22.1.6), and SCons
# gives the compiler no SDKROOT; xcrun names the selected Xcode's SDK.
if sys.platform == "darwin":
    ARGUMENTS.setdefault("macos_deployment_target", "11.0")
    if "macos_sdk_path" not in ARGUMENTS:
        ARGUMENTS["macos_sdk_path"] = subprocess.run(["xcrun", "--show-sdk-path"], capture_output=True, text=True, check=True).stdout.strip()
# What SCons records of a build goes to build/ too.
SConsignFile("build/.sconsign")
# A second SCons in this tree would write the same .sconsign. The system frees
# the lock with the process, however it ends; atexit keeps the file open.
if not GetOption("help"):
    os.makedirs("build", exist_ok=True)
    free_gib = shutil.disk_usage("build").free / 2**30
    if free_gib < 8:
        print(f"Low space: {free_gib:.1f} GiB free on {os.path.abspath('build')}. Check active builds and owned scratch copies (skills/build.md).")
    lock = open("build/.lock", "a")
    atexit.register(lock.close)
    try:
        if sys.platform == "win32":
            msvcrt.locking(lock.fileno(), msvcrt.LK_NBLCK, 1)
        else:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except OSError:
        print("Another SCons is building in this tree; wait for it to end.")
        Exit(1)
# Each minor version of Godot from 4.5 has a build of its own, chosen by
# godot-cpp's api_version. The tests and benchmarks load the default one.
DEFAULT_API = "4.8"
MIN_API = "4.5"

def configure_godot_cpp():
    godot_cpp = Dir("thirdparty/godot-cpp")
    sys.path.append(godot_cpp.abspath)
    env = Environment(tools=["default"], PLATFORM="", api_version=DEFAULT_API, binding_hooks=None)
    # An empty build_profile asks for all bindings. godot-cpp validates every
    # supplied value as a file, so leave the option unset in that case.
    if ARGUMENTS.get("build_profile") == "":
        del ARGUMENTS["build_profile"]
    else:
        env["build_profile"] = "tools/test-bindings.json"
    env.PrependENVPath("PATH", os.getenv("PATH"))
    customs = ["custom.py"]
    profile = ARGUMENTS.get("profile", "")
    if profile:
        if os.path.isfile(profile):
            customs.append(profile)
        elif os.path.isfile(profile + ".py"):
            customs.append(profile + ".py")
    env.fs.chdir(godot_cpp, change_os_dir=True)
    try:
        opts = Variables(customs, ARGUMENTS)
        cpp_tool = Tool("godotcpp", toolpath=[godot_cpp.Dir("tools").abspath])
        cpp_tool.options(opts, env)
        opts.Add(BoolVariable("sanitize", "Build with AddressSanitizer and UndefinedBehaviorSanitizer", False))
        opts.Add(BoolVariable("coverage", "Build with clang's source-based code coverage", False))
        opts.Update(env)
        if tuple(map(int, env["api_version"].split("."))) < tuple(map(int, MIN_API.split("."))):
            print(f"Petrichor requires Godot {MIN_API} or newer; api_version={env['api_version']} is unsupported.")
            Exit(1)
        Help(opts.GenerateHelpText(env))
        unknown = opts.UnknownVariables()
        if unknown:
            print("WARNING: Unknown SCons variables were passed and will be ignored:")
            for key, value in unknown.items():
                print("    " + key + "=" + value)
        scons_cache_path = os.environ.get("SCONS_CACHE")
        if scons_cache_path is not None:
            CacheDir(scons_cache_path)
        cpp_tool.generate(env)
        # godot-cpp sets its own default in generate(). SCons gives -j priority.
        SetOption("num_jobs", os.environ.get("PETRICHOR_BUILD_JOBS", min(16, os.cpu_count() or 1)))
    finally:
        env.fs.chdir(Dir("#"), change_os_dir=True)
    # godot-cpp runs clang-cl by name (thirdparty/godot-cpp/tools/windows.py:120-122),
    # and MSVC's setup puts Visual Studio's own clang-cl first on the build's
    # PATH (SCons 4.9.1 Tool/MSCommon/vc.py:2436). The one on the PATH the build
    # started with goes first, as clang++ does on the other platforms, so that
    # CI builds with the LLVM release it installs.
    if env.get("is_msvc", False) and env["use_llvm"]:
        clang_cl = env.WhereIs("clang-cl", os.getenv("PATH"))
        if clang_cl:
            env.PrependENVPath("PATH", os.path.dirname(clang_cl))
    return env

godot_cpp_env = configure_godot_cpp()
api_version = godot_cpp_env["api_version"]
# A double-precision engine's API differs in the hashes and types of methods
# that take real_t arrays, so such a build takes the engine's own dump, as
# godot-cpp's bindings do (thirdparty/godot-cpp/binding_generator.py:329-332).
double = godot_cpp_env["precision"] == "double"
api_file = godot_cpp_env.get("custom_api_file") or "thirdparty/godot-cpp/gdextension/extension_api-{}.json".format(api_version.replace(".", "-"))
# Another version's build, or a double-precision one, keeps the objects, the
# generated files and its output under build/godot-<version>[-double]/.
if api_version == DEFAULT_API and not double:
    build_dir, bin_dir = "build", "tests/compiler/bin"
else:
    build_dir = "build/godot-" + api_version + ("-double" if double else "")
    bin_dir = build_dir + "/bin"
# With debug symbols, MSVC otherwise writes its vc140.pdb next to this file.
if godot_cpp_env.get("is_msvc", False) and godot_cpp_env["debug_symbols"]:
    godot_cpp_env.Append(CCFLAGS=["/Fdbuild/"])
godot_cpp_env.Decider("content-timestamp")
SetOption("implicit_cache", 1)

env = godot_cpp_env.Clone()
# C++17 comes from godot-cpp (thirdparty/godot-cpp/tools/common_compiler_flags.py:33-39),
# as the engine's own SConstruct sets it (SConstruct:915-928; 6b1d992). C++20 waits for
# the engine: it brings only conveniences, and a guaranteed tail call is an extension there too.
# The compilers are kept in step where their defaults differ. MSVC alone binds
# a temporary to a non-const reference. GCC and clang alone optimize by the
# types of pointers; clang-cl does not, as MSVC.
if env.get("is_msvc", False):
    if not env["use_llvm"]:
        env.Append(CXXFLAGS=["/Zc:referenceBinding"])
else:
    env.Append(CCFLAGS=["-fno-strict-aliasing"])

# The C++ compiler the build runs, found on the build's own PATH, which the
# toolchain's setup changes (MSVC's puts its tools first), and the version it
# reports, so that each log tells which compiler built.
def compiler_identity(env):
    path = env.WhereIs(env.subst("$CXX")) or env.subst("$CXX")
    # MSVC's cl has no --version; it writes its version to stderr when run alone.
    is_cl = os.path.splitext(os.path.basename(path))[0].lower() == "cl"
    try:
        result = subprocess.run([path] if is_cl else [path, "--version"], env=env["ENV"], capture_output=True, text=True, errors="replace")
    except OSError as error:
        return "{}: {}".format(path, error)
    lines = (result.stderr if is_cl else result.stdout).splitlines()
    return "{}: {}".format(path, lines[0] if lines else "no version given")

if not GetOption("help"):
    print("C++ compiler: " + compiler_identity(env))
    print(f"Petrichor: {GetOption('num_jobs')} jobs, bindings: {env.get('build_profile') or 'all'}")

# The compiler's tables of built-in types and utility functions come from the
# extension API that godot-cpp is built against.
sys.path.insert(0, Dir("src/compiler").abspath)
import builtin_api_gen

def generate_builtin_api(target, source, env):
    builtin_api_gen.generate(str(source[0]), str(source[1]), str(target[0]), str(target[1]), str(target[2]), str(source[3]) if len(source) > 3 else None)

builtin_api_source = build_dir + "/gen/builtin_api.gen.cpp"
builtin_api_inputs = [File(api_file), File("src/compiler/binding_metadata.txt"), File("src/compiler/builtin_api_gen.py")]
if api_version in ("4.5", "4.6"):
    builtin_api_inputs.append(File("thirdparty/godot-cpp/gdextension/extension_api-4-7.json"))
env.Command(
    [builtin_api_source, build_dir + "/gen/ops/error_getters.gen.inc", build_dir + "/gen/ops/int_params.gen.inc"],
    builtin_api_inputs,
    Action(generate_builtin_api, "Generating $TARGET"),
)

# What the language itself has, for C++ (compiler/words.gen.h) and for Lean, which
# lean/lakefile.toml looks for in build/gen/lean, whatever the API version.
import language_gen

lean_words = env.Command(
    [build_dir + "/gen/compiler/words.gen.h"] + ["build/gen/lean/Language/" + f for f in ("Words.lean", "Table.lean", "HostRows.lean")],
    [File("src/ops/" + f) for f in ("methods.txt", "library.e")] + [File("src/" + f) for f in ("compiler/language_gen.py", "library/gen_library.py", "library/builtin_rows.py", "fresh.py")],
    Action(lambda target, source, env: language_gen.generate(str(target[0]), "build/gen/lean"), "Generating $TARGETS"),
)

# Signatures for compile-time evaluation of library operations.
sys.path.insert(0, Dir("src/library").abspath)
import builtin_rows
import gen_library

engine_rows = env.Command(
    [build_dir + "/gen/library/builtins.gen.inc", "build/gen/lean/builtins.e", build_dir + "/gen/ops/forwards.gen.inc"],
    [File(api_file), File("src/library/builtin_rows.py"), File("src/fresh.py")],
    Action(lambda target, source, env: builtin_rows.generate(str(source[0]), *map(str, target)), "Generating $TARGETS"),
)
# A standalone Lean build can replace the shared builtins.e with the default API's rows.
AlwaysBuild(engine_rows)
Precious(engine_rows)

lean_rows = env.Command(
    "build/gen/lean/Library.lean",
    [File("src/ops/library.e"), File("src/library/gen_library.py")],
    Action(lambda target, source, env: gen_library.generate(pathlib.Path(str(source[0])).absolute(), pathlib.Path("build/gen/lean").absolute()), "Generating $TARGETS"),
)

# The kinds of syntax node as the parser's headers have them, for Lean.
sys.path.insert(0, Dir("src/compiler/syntax").abspath)
import gen_lean_kinds

lean_kinds = env.Command(
    "build/gen/lean/SyntaxKinds.lean",
    [File("src/compiler/syntax/" + f) for f in ("cst.h", "token.h", "gen_lean_kinds.py")] + [File("src/fresh.py")],
    Action(lambda target, source, env: gen_lean_kinds.generate(str(source[0]), str(source[1]), str(target[0])), "Generating $TARGET"),
)

import letters_gen

env.Command(
    build_dir + "/gen/compiler/syntax/letters.gen.inc",
    [File("lean/Grammar/Letters.lean"), File("src/compiler/syntax/letters_gen.py")],
    Action(lambda target, source, env: letters_gen.generate(str(source[0]), str(target[0])), "Generating $TARGET"),
)

# The operation table: src/ops/ops.txt, and the scalar primitives written in
# Lean (lean/Ops), of which the build compiles the C that Lean emits. Lake
# builds them and ops-gen, which writes their rows and their results on
# boundary values; the kernel checks the results against the definitions.
sys.path.insert(0, Dir("src/ops").abspath)
import ops_gen
import prims_c

ops_gen_dir = build_dir + "/gen/ops/"
# lean.h and the headers it includes.
lean_headers = [ops_gen_dir + "include/lean/" + h for h in ("lean.h", "config.h", "version.h", "mimalloc.h")]
lean_outputs = [ops_gen_dir + f for f in ("prims.rows.txt", "prims.vectors.gen.inc", "prims.gen.c", "prims.gen.h", "ranges.gen.h")]
# The kernel checks the same scalar operations for every engine API.
lean_outputs.append("build/gen/ops/Vectors.lean")

def lean_sources():
    files = ["lean/Ops.lean", "lean/lakefile.toml", "lean/lean-toolchain", "lean/lake-manifest.json", "src/ops/prims_c.py"]
    for root, _, names in os.walk("lean/Ops"):
        files += [os.path.join(root, n) for n in sorted(names) if n.endswith(".lean")]
    return [File(f) for f in files]

def generate_prims(target, source, env):
    lake = shutil.which("lake")
    if not lake:
        with open("lean/lean-toolchain", encoding="utf-8") as file:
            release = file.read().strip()
        print(
            "Building needs Lean: the scalar primitives are written in lean/Ops, and Lake compiles them to C. "
            f"No lake is on PATH. Install elan (https://github.com/leanprover/elan), which fetches the release "
            f"that lean/lean-toolchain names ({release}), or put that release's bin directory on PATH."
        )
        return 1
    rows, vectors, out_c, out_h, ranges, kernel = (str(t) for t in target[:6])

    def lake_run(*args):
        return subprocess.run([lake, *args], cwd="lean", check=True, capture_output=True, text=True).stdout

    try:
        lake_run("exe", "ops-gen", os.path.abspath(rows), os.path.abspath(vectors), os.path.abspath(kernel), os.path.abspath(ranges))
        emitted, requests, results = lake_run("-q", "query", "+Vectors:olean", "+Ops:olean", "+Ops.Prims:c", "+Ops.Engine:c", "+Ops.EngineResult:c").splitlines()[-3:]
        include = os.path.join(lake_run("env", "lean", "--print-prefix").strip(), "include", "lean")
    except subprocess.CalledProcessError as error:
        print(f"{' '.join(error.cmd)} failed:\n{error.stdout}{error.stderr}")
        return 1
    for header in target[6:]:
        shutil.copyfile(os.path.join(include, os.path.basename(str(header))), str(header))
    with open(rows, encoding="utf-8") as file:
        names = re.findall(r"\bc (\w+)$", file.read(), re.M)
    try:
        prims_c.extract(emitted, names, [requests, results], out_c, out_h)
    except ValueError as error:
        print(error)
        return 1
    return None

# Each command that runs Lake builds modules of lean/ in place, in
# lean/.lake/build, and two Lakes that build one module at once collide: on
# Windows the second fails to create its file. SCons runs no two commands
# with this side effect at once.
lake_runs = "build/lake.side-effect"
env.SideEffect(lake_runs, env.Command(lean_outputs + lean_headers, lean_sources(), Action(generate_prims, "Generating the primitives from lean/Ops")))

def generate_ops(target, source, env):
    try:
        ops_gen.generate(*(str(s) for s in source[:4]), str(target[0]))
    except AssertionError as error:
        print(error)
        return 1
    return None

ops_source = ops_gen_dir + "ops.gen.cpp"
env.Command(
    ops_source,
    [File("src/ops/ops.txt"), File(ops_gen_dir + "prims.rows.txt"), File(ops_gen.LIBRARY), File(ops_gen.METHODS), File("src/ops/ops_gen.py")],
    Action(generate_ops, "Generating $TARGET"),
)
# Objects and the static libraries go to build/, not next to the sources.
VariantDir(build_dir + "/src", "src", duplicate=0)
VariantDir(build_dir + "/tests", "tests", duplicate=0)

# The compiler does not check TOOLS_ENABLED: editor, template_debug and
# compiler_tests share their objects, while template_release keeps its own
# non-DEBUG_ENABLED suffix.
shared_suffix = env["suffix"].replace(".editor.", ".debug.").replace(".template_debug.", ".debug.")
# CI's sanitizer jobs, with use_llvm=yes debug_symbols=yes on Linux: the
# compiler tests. godot-cpp's headers, as the engine's, require the macros
# that name the sanitizers
# (thirdparty/godot-cpp/include/godot_cpp/core/defs.hpp:71-89). Without the
# function check: the engine hands its functions to extensions as pointers of
# the interface's types, which differ from their definitions, so no call
# through them passes it (core/extension/gdextension_interface.cpp:832,
# core/variant/variant.h:677; ed1daf0). A run goes on past what
# UndefinedBehaviorSanitizer reports, as the engine's does, so that a known
# report can be let through; the compiler tests halt on any.
if env["sanitize"]:
    shared_suffix += ".sanitize"
    sanitizers = ["-fsanitize=address,undefined", "-fno-sanitize=function"]
    env.Append(CCFLAGS=sanitizers + ["-fno-omit-frame-pointer"], LINKFLAGS=sanitizers, CPPDEFINES=["ASAN_ENABLED", "UBSAN_ENABLED"])
# The nightly list of the code that no test reaches (BACKLOG 0.6): clang's
# source-based coverage, on Linux with use_llvm=yes. Its objects stay apart
# from a plain build's, as a sanitized build's do.
if env["coverage"]:
    shared_suffix += ".coverage"
    env.Append(CCFLAGS=["-fprofile-instr-generate", "-fcoverage-mapping", "-mllvm", "-runtime-counter-relocation"], LINKFLAGS=["-fprofile-instr-generate"])
shared_env = env.Clone()
shared_env["CPPDEFINES"] = [d for d in shared_env["CPPDEFINES"] if d != "TOOLS_ENABLED"]
shared_env["OBJSUFFIX"] = shared_env["OBJSUFFIX"].replace(env["suffix"], shared_suffix)
if shared_env["SHOBJSUFFIX"] != "$OBJSUFFIX":
    shared_env["SHOBJSUFFIX"] = shared_suffix + shared_env["SHOBJSUFFIX"]

# The compiler does not depend on Godot: it is built without the godot-cpp
# include paths.
core_env = shared_env.Clone()
core_env.Replace(CPPPATH=["src/"])
# What crosses to and from the Lean front end, from the Lean types of it.
sys.path.insert(0, Dir("src/compiler/front").abspath)
import wire_gen

wire = [build_dir + "/gen/compiler/front/wire.gen." + e for e in ("h", "cpp")]
env.Command(
    wire,
    [File(str(p)) for p in wire_gen.SOURCES + wire_gen.CODECS + wire_gen.BUILD_FILES] + [File("src/compiler/front/wire_gen.py"), File("src/exec/format_gen.py"), File("src/lean_source.py")],
    Action(lambda target, source, env: wire_gen.generate(str(target[0]), str(target[1])), "Generating the C++ side of the front end's bytes"),
)
compiler_env = core_env.Clone()
compiler_env.Append(CPPPATH=[build_dir + "/gen"])
compiler_library = compiler_env.StaticLibrary(build_dir + "/petrichor_compiler" + shared_suffix + core_env["LIBSUFFIX"], Glob(build_dir + "/src/compiler/*.cpp") + Glob(build_dir + "/src/compiler/*/*.cpp") + [builtin_api_source, wire[1]])

# The primitives' C alone has lean.h on its include path. What the build
# compiles of it must refer to nothing of Lean's runtime (prims_c.py).
prims_env = core_env.Clone()
prims_env.Append(CPPPATH=[ops_gen_dir + "include"])
# One rounding for each operation on floats. The file says the same to clang;
# GCC takes it from the flag alone. clang-cl passes over the flag as it stands.
prims_env.Append(CCFLAGS=["/clang:-ffp-contract=off" if env.get("is_msvc", False) else "-ffp-contract=off"])
prims_object = prims_env.Object(ops_gen_dir + "prims.gen.c")

def check_prims(target, source, env):
    nm = env.WhereIs("llvm-nm") or env.WhereIs("nm")
    if not nm:
        print("Checking the primitives' object needs llvm-nm, from the LLVM release that builds, or nm.")
        return 1
    with open(str(source[1]), encoding="utf-8") as file:
        names = re.findall(r"\b(pet_\w+)\(", file.read())
    try:
        summary = f"{source[0]} ({nm}): {prims_c.check(nm, str(source[0]), names)}"
    except ValueError as error:
        print(error)
        return 1
    print(summary)
    with open(str(target[0]), "w", encoding="utf-8") as file:
        file.write(summary + "\n")
    return None

prims_symbols = env.Command(str(prims_object[0]) + ".symbols.txt", prims_object + [ops_gen_dir + "prims.gen.h", File("src/ops/prims_c.py")], Action(check_prims, "Checking $SOURCE for Lean's runtime"))
ops_env = core_env.Clone()
ops_env.Append(CPPPATH=[build_dir + "/gen"])
ops_library = ops_env.StaticLibrary(build_dir + "/petrichor_ops" + shared_suffix + ops_env["LIBSUFFIX"], [build_dir + "/src/ops/ops.cpp", ops_source, prims_object])
Depends(ops_library, prims_symbols)

# The executor (src/exec): the artifact format, read from lean/CoreK/Syntax.lean
# on both sides (format_gen.py), and the primitives' handlers and the width
# table (exec_gen.py). The Lean side of the format goes to build/gen/lean,
# which lean/lakefile.toml names, whatever the API version.
sys.path.insert(0, Dir("src/exec").abspath)
import exec_gen
import format_gen

exec_gen_dir = build_dir + "/gen/exec/"
lean_gen = ["build/gen/lean/KArtifact/" + f for f in ("Codec.lean", "Main.lean", "format.txt")]
_, admission = format_gen.admission_files(format_gen.DEFAULTS[1])
env.Command(
    [exec_gen_dir + "kformat.gen.h", exec_gen_dir + "kformat.gen.cpp"] + lean_gen,
    [File("src/exec/format_gen.py"), File("src/lean_source.py")] + [File(f) for f in admission],
    Action(lambda target, source, env: format_gen.generate(*format_gen.DEFAULTS[:2], str(target[0]), str(target[1]), "build/gen/lean"), "Generating the Core-K artifact format"),
)
env.Command(
    [exec_gen_dir + "prims.gen.inc", exec_gen_dir + "widths.gen.h"],
    [File(ops_gen_dir + "prims.rows.txt"), File("src/exec/widths.txt"), File("src/exec/exec_gen.py")],
    Action(lambda target, source, env: exec_gen.prims(str(source[0]), str(target[0])) or exec_gen.widths(str(source[1]), str(target[1])), "Generating $TARGETS"),
)
exec_env = ops_env.Clone()
exec_library = exec_env.StaticLibrary(build_dir + "/petrichor_exec" + shared_suffix + exec_env["LIBSUFFIX"], Glob(build_dir + "/src/exec/*.cpp") + [exec_gen_dir + "kformat.gen.cpp"])

# `scons lean_library`: the library that Lean's part of the compiler is in
# (src/admit/lean_library.py), which the adapter loads by its name from beside its own.
# On macOS of the host's architecture alone, that of the toolchain's Init and Std.
sys.path.insert(0, Dir("src/admit").abspath)
import lean_library

platform = env["platform"]
admit_name = lean_library.file_name(platform, lean_library.host_arch() if platform == "macos" else env["arch"])
if {"library", "lean_library"} & set(COMMAND_LINE_TARGETS):
    admit_roots = ["lean", "build/gen/lean"]
    admit_sources = "build/admit/sources"

    def lean_prefix():
        return subprocess.run([shutil.which("lake"), "env", "lean", "--print-prefix"], cwd="lean", capture_output=True, text=True, check=True).stdout.strip()

    # An action that runs `step` with the target and the platform's toolchain.
    def admit_action(step, message):
        def action(target, source, env):
            try:
                step(str(target[0]), lean_library.Toolchain(platform, os.getenv("PATH")))
            except subprocess.CalledProcessError as error:
                print(f"{' '.join(error.cmd[:4])} failed:\n{error.stdout or ''}{error.stderr or ''}")
                return 1
            except (RuntimeError, OSError) as error:
                print(error)
                return 1
            return None

        return Action(action, message)

    def build_admit_runtime(target, toolchain):
        print("Lean's runtime with " + toolchain.version())
        lean_library.fetch(admit_sources)
        lean_library.build_runtime(target, admit_sources, toolchain, lean_prefix(), GetOption("num_jobs"))

    # The entries and what they import, each once.
    def admit_lean_files(roots):
        return list(dict.fromkeys(f for entry in ("lean/Admit.lean", "lean/Front/Entry.lean") for f in format_gen.lean_files(entry, roots)))

    def build_admit_library(target, toolchain):
        roots = [os.path.abspath(r) for r in admit_roots]
        modules = []
        for path in admit_lean_files(roots):
            root = next(r for r in roots if path.startswith(r + os.sep))
            modules.append(os.path.splitext(os.path.relpath(path, root))[0].replace(os.sep, "."))
        lean_library.build_library(target, str(admit_runtime[0]), toolchain, shutil.which("lake"), lean_prefix(), modules, GetOption("num_jobs"))

    admit_runtime = env.Command("build/admit/" + platform + "/libleanrt.a", [File("src/admit/lean_library.py"), File("src/admit/runtime_start.cpp"), File("lean/lean-toolchain")], admit_action(build_admit_runtime, "Building Lean's runtime from source"))
    # Of the files read by Front.Build.Emit.Rows, library.e has its hash in Library.lean.
    admit_library = env.Command(
        "tests/exec/project/bin/" + admit_name,
        admit_runtime + [File(f) for f in lean_library.SOURCES + lean_library.HEADERS + ["src/admit/lean_library.py", "lean/lakefile.toml", "lean/lean-toolchain", "src/library/rows.txt", lean_gen[0], lean_kinds[0], *lean_words[1:], lean_rows[0], engine_rows[1]]] + [File(f) for f in admit_lean_files(["lean"])],
        admit_action(build_admit_library, "Linking $TARGET"),
    )
    env.SideEffect(lake_runs, admit_runtime + admit_library)
    Alias("lean_library", admit_library)
    Alias("library", admit_library)

# `scons library`: the GDExtension library, the executor and src/adapter with
# godot-cpp, into tests/exec/project/bin. Only when asked for: the compiler
# tests need neither.
if "library" in COMMAND_LINE_TARGETS:
    godot_cpp_env.fs.chdir(Dir("thirdparty/godot-cpp"), change_os_dir=True)
    try:
        godot_cpp_env.GodotCPP()
    finally:
        godot_cpp_env.fs.chdir(Dir("#"), change_os_dir=True)
    library_env = godot_cpp_env.Clone()
    # Unix shared objects have a suffix of their own. Keep the editor
    # and the two export templates from replacing each other's objects.
    if library_env["SHOBJSUFFIX"] != "$OBJSUFFIX":
        library_env["SHOBJSUFFIX"] = env["suffix"] + library_env["SHOBJSUFFIX"]
    library_env.Append(CPPPATH=["src/", build_dir + "/gen"])
    library_env.Prepend(LIBS=[exec_library, ops_library])
    # The editor's library also runs the front end (src/adapter/build.h); a
    # game's only loads what the editor built.
    if env["target"] == "editor":
        library_env.Prepend(LIBS=[compiler_library])
    library_env.Textfile(build_dir + "/gen/admit/library.gen.h", [f'#define PETRICHOR_ADMIT_LIBRARY "{admit_name}"'])
    # The rows of src/ops/library.e.
    import gen_rows

    library_gen_dir = build_dir + "/gen/library/"
    library_env.Command(
        [library_gen_dir + f for f in ("rows.gen.h", "rows.gen.cpp", "faults.gen.h")],
        [File(ops_gen.LIBRARY), File(ops_gen.METHODS), File("src/library/rows.txt"), File("src/library/gen_rows.py"), File("src/library/gen_library.py")],
        Action(lambda target, source, env: gen_rows.generate(gen_rows.pathlib.Path(str(target[0])).parent), "Generating $TARGETS"),
    )
    # The engine's virtual methods, which its release builds do not list (src/adapter/engine.h).
    library_env.Command(
        build_dir + "/gen/adapter/virtuals.gen.inc",
        [File(api_file), File("src/compiler/builtin_api_gen.py")],
        Action(lambda target, source, env: builtin_api_gen.generate_virtuals(str(source[0]), str(target[0])), "Generating $TARGET"),
    )
    library = library_env.SharedLibrary("tests/exec/project/bin/petrichor" + env["suffix"] + env["SHLIBSUFFIX"], Glob(build_dir + "/src/adapter/*.cpp") + Glob(build_dir + "/src/adapter/editor/*.cpp") + Glob(build_dir + "/src/library/*.cpp") + [library_gen_dir + "rows.gen.cpp"])
    library_env.NoCache(library)
    Alias("library", library)

# The Core-K programs of the tests as artifacts that Lean writes, each with
# the text that Lean prints, embedded in the tests with tests/exec/runs.txt
# and the result of each of its cases on Lean's semantics (corek-trace).
def k_programs():
    found = []
    for root in ("tests/core-k", "tests/exec/k"):
        for directory, _, names in os.walk(root):
            found += [os.path.join(directory, n).replace("\\", "/") for n in names if n.endswith(".k")]
    return sorted(found)

# The Core-K programs that Lean lowered from Core-E: tests/core-e into
# tests/exec/k/lowered, tests/exec/e into tests/exec/k.
def lowered_programs():
    pairs = [("tests/core-e/" + n[: -len(".k")] + ".e", "tests/exec/k/lowered/" + n) for n in sorted(os.listdir("tests/exec/k/lowered")) if n.endswith(".k")]
    for directory, _, names in sorted(os.walk("tests/exec/e")):
        directory = directory.replace("\\", "/")
        k_directory = "tests/exec/k" + directory[len("tests/exec/e") :]
        pairs += [(f"{directory}/{n}", f"{k_directory}/{n[: -len('.e')]}.k") for n in sorted(names) if n.endswith(".e")]
    return pairs

# The Core-K programs that several files deliver: in each folder of
# tests/exec/k/parts, whole.k and beside it the part of each file.
def part_programs():
    folders = sorted(entry.path.replace("\\", "/") for entry in os.scandir("tests/exec/k/parts"))
    return [(folder + "/whole.k", [f"{folder}/{n}" for n in sorted(os.listdir(folder)) if n != "whole.k"]) for folder in folders]

# Each lowered program that is not what `coree-test lower` gives now for its
# Core-E.
def lean_exe(name):
    return os.path.abspath(os.path.join("lean", ".lake", "build", "bin", name + (".exe" if os.name == "nt" else "")))

def stale_lowerings():
    import concurrent.futures

    tool = lean_exe("coree-test")

    def stale(pair):
        source, lowered = pair
        if not os.path.exists(source):
            return f"{lowered}: {source} is gone"
        run = subprocess.run([tool, "lower", os.path.abspath(source)], cwd="lean", capture_output=True, encoding="utf-8")
        text = run.stdout.replace("\r\n", "\n")
        with open(lowered, encoding="utf-8", newline="") as file:
            stored = file.read().replace("\r\n", "\n")
        admitted = "\n-- admitted\n"
        return None if run.returncode == 0 and text.endswith(admitted) and text[: -len(admitted)] == stored else f"{lowered} is not the lowering of {source}"

    with concurrent.futures.ThreadPoolExecutor(GetOption("num_jobs")) as pool:
        return [s for s in pool.map(stale, lowered_programs()) if s]

# Where a test program's artifact (.petk), its text (.txt) and, for a lowered
# program, its Core-E (.e) go: its path under tests/ without .k, with - for /.
def fixture_stem(k):
    return exec_gen_dir + "fixtures/" + k[len("tests/") : -len(".k")].replace("/", "-")

def run_on_files(program, args):
    """Runs a program of lean/ on all of them, some at a time: Windows takes a command line of
    32767 characters at most."""
    for i in range(0, len(args), 50):
        subprocess.run([lean_exe(program), *args[i : i + 50]], cwd="lean", check=True, capture_output=True, encoding="utf-8")

def encode_fixtures(target, source, env):
    lake = shutil.which("lake")
    if not lake:
        print("Encoding the Core-K test programs needs Lean's lake on PATH (see lean/lean-toolchain).")
        return 1
    # tests/exec/run.py copies every file here: none of a program since removed.
    for name in os.listdir(exec_gen_dir + "fixtures"):
        os.remove(os.path.join(exec_gen_dir + "fixtures", name))
    programs = k_programs()
    names = [p[len("tests/") :] for p in programs]
    stems = [os.path.abspath(fixture_stem(p)) for p in programs]
    args = [f"{os.path.abspath(p)}={stem}" for p, stem in zip(programs, stems)]
    try:
        subprocess.run([lake, "-q", "build", "KArtifact", "k-artifact", "corek-trace", "coree-test", "admit", "CoreK.Parts"], cwd="lean", check=True, capture_output=True, encoding="utf-8")
        run_on_files("k-artifact", args)
        traced = subprocess.run([lean_exe("corek-trace"), "--print", os.path.abspath(str(source[0])), os.path.abspath("tests")], cwd="lean", check=True, capture_output=True, encoding="utf-8").stdout
        stale = stale_lowerings()
    except subprocess.CalledProcessError as error:
        print(f"{' '.join(error.cmd[:4])} failed:\n{error.stdout}{error.stderr}")
        return 1
    if stale:
        print("Lower these again with `lake exe coree-test lower`, without the closing `-- admitted`:\n" + "\n".join(stale))
        return 1
    # A lowered program's artifact is the one that Admit gives its Core-E, as
    # the extension makes it, in place of k-artifact's of the text: reading
    # the text back numbers its types otherwise. Its Core-E goes beside it,
    # which tests/exec/project has Lean lower and admit in the engine's process.
    lowered = [(e, os.path.abspath(fixture_stem(k))) for e, k in lowered_programs()]
    try:
        run_on_files("admit", [f"{os.path.abspath(e)}={stem}.petk" for e, stem in lowered])
        # A part runs only with the others, so k-artifact vouches for none.
        for whole, parts in part_programs():
            made = [f"{os.path.abspath(p)}={os.path.abspath(fixture_stem(p))}.petk" for p in parts]
            subprocess.run([lake, "env", "lean", "--run", os.path.abspath("tests/exec/parts.lean"), os.path.abspath(whole), *made], cwd="lean", check=True, capture_output=True, encoding="utf-8")
    except subprocess.CalledProcessError as error:
        print(f"{' '.join(error.cmd[:4])} failed:\n{error.stdout}{error.stderr}")
        return 1
    for e, stem in lowered:
        shutil.copyfile(e, stem + ".e")

    # Bytes as numbers, which a char array takes as signed.
    def chars(data, signed=True):
        return "{ " + ", ".join(str(b - 256 if signed and b > 127 else b) for b in data) + ", 0 }"

    with open(str(target[0]), "w", encoding="utf-8", newline="\n") as out:
        out.write("// Generated by SConstruct: the artifacts that k-artifact and admit write, and the texts. Do not edit.\n")
        for i, stem in enumerate(stems):
            with open(stem + ".petk", "rb") as file:
                out.write(f"static const uint8_t ARTIFACT_{i}[] = {chars(file.read(), False)};\n")
            with open(stem + ".txt", "rb") as file:
                out.write(f"static const char TEXT_{i}[] = {chars(file.read())};\n")
        with open(str(source[0]), "rb") as file:
            runs = file.read().replace(b"\r\n", b"\n")
        out.write(f"static const char RUNS[] = {chars(runs)};\n")
        out.write(f"static const char TRACED[] = {chars(traced.replace(chr(13), '').encode())};\n")
        out.write("static const Fixture FIXTURES[] = {\n")
        for i, name in enumerate(names):
            out.write(f'\t{{ "{name}", ARTIFACT_{i}, sizeof(ARTIFACT_{i}) - 1, TEXT_{i} }},\n')
        out.write("};\n")
    return None

# The files beside fixtures.gen.inc are its targets too, which tests/exec/run.py
# copies, so that a cached build brings them with it.
fixtures = env.Command(
    [exec_gen_dir + "fixtures.gen.inc"] + [fixture_stem(k) + x for k in k_programs() for x in (".petk", ".txt")] + [fixture_stem(k) + ".e" for _, k in lowered_programs()],
    [File("tests/exec/runs.txt"), File("tests/exec/parts.lean"), File("lean/lakefile.toml")] + [File(f) for f in admission] + [File(p) for p in k_programs()] + [File(e) for e, _ in lowered_programs()] + [File(f) for f in lean_gen[:2]] + [File(f) for f in format_gen.lean_files("lean/CoreK/Text.lean") + format_gen.lean_files("lean/KTrace.lean") + format_gen.lean_files("lean/MainE.lean") + format_gen.lean_files("lean/AdmitMain.lean")],
    Action(encode_fixtures, "Encoding the Core-K test programs with k-artifact and admit"),
)
env.SideEffect(lake_runs, fixtures)
sys.path.insert(0, Dir("tests/exec").abspath)
import float_rows
import int_rows

env.Command(exec_gen_dir + "float_rows.gen.inc", File("tests/exec/float_rows.py"), Action(lambda target, source, env: float_rows.generate(str(target[0])), "Working out floats by exact arithmetic"))
env.Command(exec_gen_dir + "int_rows.gen.inc", File("tests/exec/int_rows.py"), Action(lambda target, source, env: int_rows.generate(str(target[0])), "Working out ints by exact arithmetic"))

Help(
    """
Targets:
    (none), compiler_tests
                    the compiler's tests, without the engine; then run
                    tests/compiler/bin/compiler_tests
    case_reports    the program with which tests/cases/run.py compares what the
                    compiler reports with the marks in the cases
"""
)
tests_env = core_env.Clone()
tests_env.Append(CPPPATH=["thirdparty/doctest/", "tests/compiler/", build_dir + "/gen"])
tests_env.Replace(LIBS=[compiler_library, exec_library, ops_library], LIBPATH=[])
# Engine builds disable exceptions; a failed REQUIRE then ends the run.
tests_env.Append(CPPDEFINES=["DOCTEST_CONFIG_NO_EXCEPTIONS_BUT_WITH_ALL_ASSERTS"])
# The stack of the editor's main thread, where the compiler runs: 8 MiB, which
# Godot links its Windows executables with (platform/windows/detect.py:575-578;
# 6b1d992) and Linux and macOS give a main thread. Windows gives 1 MiB otherwise.
if tests_env.get("is_msvc", False):
    tests_env.Append(LINKFLAGS=["/STACK:8388608"])
sys.path.insert(0, Dir("tests/compiler/front").abspath)
import engine_api

engine_api_file = build_dir + "/gen/tests/engine_api.txt"
env.Command(engine_api_file, [File(api_file), File("tests/compiler/front/engine_api.py")], Action(lambda target, source, env: engine_api.generate(str(source[0]), str(target[0])), "Writing the engine's classes for the tests"))
tests_env.Append(CPPDEFINES=[("ENGINE_API_FILE", '\\"' + engine_api_file + '\\"')])
compiler_tests = tests_env.Program(bin_dir + "/compiler_tests", Glob(build_dir + "/tests/compiler/*.cpp") + Glob(build_dir + "/tests/compiler/*/*.cpp") + Glob(build_dir + "/tests/exec/*.cpp"))
Depends(compiler_tests, exec_gen_dir + "fixtures.gen.inc")
Depends(compiler_tests, engine_api_file)
Alias("compiler_tests", compiler_tests)
Default(compiler_tests)
# What the compiler reports for the cases of tests/cases (run.py).
case_sources = ["cases/case_reports"] + ["compiler/front/" + name for name in ("engine_table", "load_front", "project_files")]
case_reports = tests_env.Clone(LIBS=[compiler_library, exec_library, ops_library]).Program(bin_dir + "/case_reports", [tests_env.Object(build_dir + "/tests/" + source + ".cpp") for source in case_sources])
Depends(case_reports, engine_api_file)
Alias("case_reports", case_reports)
