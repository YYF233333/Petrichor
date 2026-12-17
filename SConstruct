#!/usr/bin/env python

import atexit
import hashlib
import os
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
# godot-cpp otherwise builds for the build machine's own macOS version
# (thirdparty/godot-cpp/tools/macos.py:58-60); the engine's arm64 builds target
# 11.0 (platform/macos/detect.py:109-111, ed1daf0).
if sys.platform == "darwin":
    ARGUMENTS.setdefault("macos_deployment_target", "11.0")
# What SCons records of a build goes to build/ too.
SConsignFile("build/.sconsign")
# A second SCons in this tree would write the same .sconsign. The system frees
# the lock with the process, however it ends; atexit keeps the file open.
if not GetOption("help"):
    os.makedirs("build", exist_ok=True)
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
    finally:
        env.fs.chdir(Dir("#"), change_os_dir=True)
    return env


# Walking godot-cpp's generated bindings parses extension_api-4-8.json twice
# and registers ~7,000 file nodes on every build. Once libgodot-cpp is built,
# skip that registration unless compiler flags or godot-cpp's sources changed.
def godot_cpp_stamp(env):
    digest = hashlib.sha256()
    for key in (
        "CC",
        "CXX",
        "AR",
        "CCFLAGS",
        "CXXFLAGS",
        "CPPDEFINES",
        "ARFLAGS",
        "api_version",
        "custom_api_file",
        "gdextension_dir",
        "build_profile",
        "generate_template_get_node",
        "precision",
        "arch",
        "platform",
    ):
        digest.update("{}={!r}\0".format(key, env.get(key)).encode())
    root = Dir("thirdparty/godot-cpp").abspath
    source_exts = {".h", ".hpp", ".cpp", ".inc", ".py", ".json"}
    entries = []
    for dirpath, dirnames, filenames in os.walk(root):
        dirnames[:] = sorted(d for d in dirnames if d not in ("gen", "bin", ".git", "__pycache__", "test"))
        for name in sorted(filenames):
            if name == "SConstruct" or os.path.splitext(name)[1] in source_exts:
                full = os.path.join(dirpath, name)
                stat = os.stat(full)
                entries.append("{}:{}:{}\n".format(os.path.relpath(full, root), stat.st_mtime_ns, stat.st_size))
    if env.get("custom_api_file"):
        stat = os.stat(File(env["custom_api_file"]).abspath)
        entries.append("{}:{}\n".format(stat.st_mtime_ns, stat.st_size))
    digest.update("".join(entries).encode())
    return digest.hexdigest()


def write_godot_cpp_stamp(target, source, env):
    os.makedirs(os.path.dirname(str(target[0])), exist_ok=True)
    with open(str(target[0]), "w", newline="\n") as file:
        file.write(source[1].read() + "\n")


godot_cpp_env = configure_godot_cpp()
api_version = godot_cpp_env["api_version"]
# A double-precision engine's API differs in the hashes and types of methods
# that take real_t arrays, so such a build takes the engine's own dump, as
# godot-cpp's bindings do (thirdparty/godot-cpp/binding_generator.py:329-332).
double = godot_cpp_env["precision"] == "double"
api_file = godot_cpp_env.get("custom_api_file") or "thirdparty/godot-cpp/gdextension/extension_api-{}.json".format(api_version.replace(".", "-"))
# Another version's build, or a double-precision one, keeps godot-cpp's
# bindings, the objects, the generated files and its output under
# build/godot-<version>[-double]/. Not in the default tree: godot-cpp would
# keep its bindings when only the precision changes (tools/godotcpp.py:585-593).
if api_version == DEFAULT_API and not double:
    build_dir, gen_dir, bin_dir, godot_cpp_dir = "build", "gen", "tests/engine/project/bin", "thirdparty/godot-cpp"
else:
    build_dir = "build/godot-" + api_version + ("-double" if double else "")
    gen_dir, bin_dir, godot_cpp_dir = build_dir + "/gen", build_dir + "/bin", build_dir + "/godot-cpp"
# With debug symbols, MSVC otherwise writes its vc140.pdb next to this file.
if godot_cpp_env.get("is_msvc", False) and godot_cpp_env["debug_symbols"]:
    godot_cpp_env.Append(CCFLAGS=["/Fdbuild/"])
godot_cpp_env.Decider("content-timestamp")
SetOption("implicit_cache", 1)

only_compiler_tests = bool(COMMAND_LINE_TARGETS) and set(COMMAND_LINE_TARGETS) <= {"compiler_tests", "compare"} and not GetOption("clean") and not GetOption("help")
godot_cpp_stamp_node = None
if not only_compiler_tests:
    godot_cpp_lib_path = "{}/bin/libgodot-cpp{}{}".format(godot_cpp_dir, godot_cpp_env["suffix"], godot_cpp_env["LIBSUFFIX"])
    stamp_path = "{}/godot_cpp{}.stamp".format(build_dir, godot_cpp_env["suffix"])
    stamp_value = godot_cpp_stamp(godot_cpp_env)
    can_skip = (
        not GetOption("clean")
        and not GetOption("help")
        and not godot_cpp_env["generate_bindings"]
        and not godot_cpp_env["compiledb"]
        and "compiledb" not in COMMAND_LINE_TARGETS
        and godot_cpp_env["build_library"]
        and os.path.isfile(godot_cpp_lib_path)
        and os.path.isfile(godot_cpp_dir + "/gen/include/gdextension_interface.h")
        and os.path.isfile(stamp_path)
    )
    if can_skip:
        with open(stamp_path, encoding="utf-8") as stamp_file:
            can_skip = stamp_file.read().strip() == stamp_value
    if can_skip:
        godot_cpp_env.AppendUnique(
            CPPPATH=[Dir("thirdparty/godot-cpp/include"), Dir(godot_cpp_dir + "/gen/include")],
            LIBS=[File(godot_cpp_lib_path)],
        )
    else:
        # godot-cpp builds beside its sources, so another version in a copy of
        # them. Not a variant directory: SCons would then take the default
        # build's bindings and library where this one's are not targets.
        if godot_cpp_dir != "thirdparty/godot-cpp":
            shutil.copytree("thirdparty/godot-cpp", godot_cpp_dir, ignore=shutil.ignore_patterns(".git", "gen", "bin", "test", "*.obj", "*.o", "__pycache__"), dirs_exist_ok=True)
        godot_cpp_env.fs.chdir(Dir(godot_cpp_dir), change_os_dir=True)
        try:
            godot_cpp_lib = godot_cpp_env.GodotCPP()
        finally:
            godot_cpp_env.fs.chdir(Dir("#"), change_os_dir=True)
        if godot_cpp_lib is not None:
            godot_cpp_stamp_node = godot_cpp_env.Command(
                stamp_path,
                [godot_cpp_lib, Value(stamp_value)],
                Action(write_godot_cpp_stamp, None),
            )

# godot-cpp declared its own objects with that environment, so settings of this
# project go into copies, or every change to them would rebuild godot-cpp.
env = godot_cpp_env.Clone()
env.Append(CPPPATH=["src/", gen_dir + "/"])
# C++17 comes from godot-cpp (thirdparty/godot-cpp/tools/common_compiler_flags.py:33-39),
# as the engine's own SConstruct sets it (SConstruct:915-928; 6b1d992). C++20 waits for
# the engine: it brings only conveniences, and a guaranteed tail call is an extension there too.
# The three compilers are kept in step where their defaults differ. MSVC alone
# binds a temporary to a non-const reference. GCC and Clang alone optimize by
# the types of pointers, and the interpreter reads frame bytes through casts
# to the types they hold (src/runtime/vm.cpp).
if env.get("is_msvc", False):
    env.Append(CXXFLAGS=["/Zc:referenceBinding"])
else:
    env.Append(CCFLAGS=["-fno-strict-aliasing"])

# The compiler's tables of built-in types and utility functions come from the
# extension API that godot-cpp is built against.
sys.path.insert(0, Dir("src/compiler").abspath)
import builtin_api_gen


def generate_builtin_api(target, source, env):
    builtin_api_gen.generate(str(source[0]), str(source[1]), str(target[0]), str(source[3]) if len(source) > 3 else None)


def generate_value_types(target, source, env):
    builtin_api_gen.generate_value_types(str(source[0]), str(target[0]), source[2].read())


builtin_api_source = build_dir + "/gen/builtin_api.gen.cpp"
builtin_api_inputs = [File(api_file), File("src/compiler/binding_metadata.txt"), File("src/compiler/builtin_api_gen.py")]
if api_version in ("4.5", "4.6"):
    builtin_api_inputs.append(File("thirdparty/godot-cpp/gdextension/extension_api-4-7.json"))
env.Command(
    builtin_api_source,
    builtin_api_inputs,
    Action(generate_builtin_api, "Generating $TARGET"),
)
# The sizes of 64-bit builds, which builds for 32-bit platforms take too.
value_types = env.Command(
    gen_dir + "/value_types.gen.h",
    [api_file, "src/compiler/builtin_api_gen.py", Value("double_64" if double else "float_64")],
    Action(generate_value_types, "Generating $TARGET"),
)


# The compiled format has no version number: a file is read only by builds
# whose src/bytecode/ and value sizes are the same, which FORMAT_ID
# identifies. A script loaded with its source runs only bytecode of the same
# compiler, which COMPILER_ID identifies. It stays out of FORMAT_ID, as the
# export templates have no compiler (architecture §2.4). Line endings are
# normalized, so that checkouts on different systems agree. The hashes of
# sources are taken while reading this file, since the sources include the
# headers they go into.
def source_id(nodes):
    digest = hashlib.sha256()
    for node in sorted(nodes, key=lambda node: node.name):
        digest.update(node.name.encode() + b"\0")
        digest.update(node.get_contents().replace(b"\r\n", b"\n") + b"\0")
    return digest.hexdigest()[:16]


def id_header(name, namespace, origin):
    def generate(target, source, env):
        digest = hashlib.sha256()
        for node in source:
            digest.update(node.get_contents() + b"\0")
        with open(str(target[0]), "w", newline="\n") as file:
            file.write("#pragma once\n\n")
            file.write("// Generated by SConstruct from {}.\n\n".format(origin))
            file.write("#include <cstdint>\n\n")
            file.write("namespace {} {{\n\n".format(namespace))
            file.write("constexpr uint64_t {} = 0x{}ull;\n\n".format(name, digest.hexdigest()[:16]))
            file.write("}} // namespace {}\n".format(namespace))

    return generate


env.Command(
    gen_dir + "/format_id.gen.h",
    [Value(source_id(Glob("src/bytecode/*.h") + Glob("src/bytecode/*.cpp")))] + value_types,
    Action(id_header("FORMAT_ID", "petrichor::bytecode", "src/bytecode/ and the value sizes"), "Generating $TARGET"),
)
compiler_tools = ["checker_completion", "formatter", "migration", "navigation", "rename", "scene_text", "warnings"]
compiler_inputs = [
    node
    for node in Glob("src/compiler/*.h") + Glob("src/compiler/*.cpp")
    if os.path.splitext(node.name)[0] not in compiler_tools
]
env.Command(
    gen_dir + "/compiler_id.gen.h",
    Value(source_id(compiler_inputs + builtin_api_inputs)),
    Action(id_header("COMPILER_ID", "petrichor::compiler", "src/compiler/ but its tools, and the extension API"), "Generating $TARGET"),
)


# pet and the library carry the commit they are built from, which pet compares
# before it talks to the library. Not a hash of the sources: every edit would
# then compile both again. pet also carries the release's version, which
# VERSION holds for CI's packages too.
def build_commit():
    try:
        return subprocess.run(["git", "rev-parse", "--short=12", "HEAD"], cwd=Dir("#").abspath, capture_output=True, text=True, check=True).stdout.strip()
    except (OSError, subprocess.CalledProcessError):
        return "unknown"


def generate_build_id(target, source, env):
    with open(str(target[0]), "w", newline="\n") as file:
        file.write("#pragma once\n\n// Generated by SConstruct from the commit built and VERSION.\n\n")
        file.write('#define PETRICHOR_BUILD_ID "{}"\n'.format(source[0].read()))
        file.write('#define PETRICHOR_VERSION "{}"\n'.format(source[1].read()))


with open(File("#VERSION").abspath, encoding="utf-8") as file:
    version = file.read().strip()
env.Command(gen_dir + "/build_id.gen.h", [Value(build_commit()), Value(version)], Action(generate_build_id, "Generating $TARGET"))

# Objects and the static libraries go to build/, not next to the sources.
VariantDir(build_dir + "/src", "src", duplicate=0)
VariantDir("build/gen", "gen", duplicate=0)
VariantDir(build_dir + "/tests", "tests", duplicate=0)

# Neither bytecode, compiler nor runtime checks TOOLS_ENABLED: editor,
# template_debug and compiler_tests share their objects, while
# template_release keeps its own non-DEBUG_ENABLED suffix.
shared_suffix = env["suffix"].replace(".editor.", ".debug.").replace(".template_debug.", ".debug.")
# CI's sanitizer jobs, with use_llvm=yes debug_symbols=yes on Linux: the
# compiler tests, and the libraries that a sanitized engine loads
# (.github/workflows/nightly.yml). godot-cpp's headers, as the engine's,
# require the macros that name the sanitizers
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

# The bytecode and the compiler do not depend on Godot:
# they are built without the godot-cpp include paths, once, for the library and
# the compiler tests.
core_env = shared_env.Clone()
core_env.Replace(CPPPATH=["src/", gen_dir + "/"])
bytecode_library = core_env.StaticLibrary(build_dir + "/petrichor_bytecode" + shared_suffix + core_env["LIBSUFFIX"], Glob(build_dir + "/src/bytecode/*.cpp"))
compiler_library = core_env.StaticLibrary(build_dir + "/petrichor_compiler" + shared_suffix + core_env["LIBSUFFIX"], Glob(build_dir + "/src/compiler/*.cpp") + [builtin_api_source])
# The new pipeline: built beside the old compiler and linked into the compiler
# tests only, not into the editor library or pet, until it replaces the old
# compiler. Its directories are below src/compiler/, which the old compiler's
# globs and COMPILER_ID do not descend into.
pipeline_library = core_env.StaticLibrary(build_dir + "/petrichor_pipeline" + shared_suffix + core_env["LIBSUFFIX"], Glob(build_dir + "/src/compiler/*/*.cpp"))

if not only_compiler_tests:
    # A sanitized build's objects stay apart from a plain one's; its library
    # keeps the name that the test project loads.
    if env["sanitize"]:
        env["OBJSUFFIX"] = ".sanitize" + env["OBJSUFFIX"]
        if env["SHOBJSUFFIX"] != "$OBJSUFFIX":
            env["SHOBJSUFFIX"] = ".sanitize" + env["SHOBJSUFFIX"]
    if env["coverage"]:
        env["OBJSUFFIX"] = ".coverage" + env["OBJSUFFIX"]
        if env["SHOBJSUFFIX"] != "$OBJSUFFIX":
            env["SHOBJSUFFIX"] = ".coverage" + env["SHOBJSUFFIX"]
    # Exported games contain no compiler (architecture §1).
    runtime_objects = [shared_env.SharedObject(src) for src in Glob(build_dir + "/src/runtime/*.cpp")]
    sources = runtime_objects + Glob(build_dir + "/src/adapter/*.cpp")
    libraries = [bytecode_library]
    if env["target"] == "editor":
        sources += Glob(build_dir + "/src/adapter/editor/*.cpp")
        # The class reference of the classes the library registers, which the
        # editor's help shows.
        sources.append(env.GodotCPPDocData(build_dir + "/gen/doc_data.gen.cpp", Glob("src/adapter/doc_classes/*.xml")))
        libraries.insert(0, compiler_library)

    env.Prepend(LIBS=libraries)
    if env["platform"] == "android":
        env.Append(LINKFLAGS=["-Wl,-z,max-page-size=16384", "-Wl,-z,common-page-size=16384"])
    library = env.SharedLibrary(
        "{}/petrichor{}{}".format(bin_dir, env["suffix"], env["SHLIBSUFFIX"]),
        source=sources,
    )
    # Not Depends: the skip path has no stamp node, and a change in the number
    # of dependencies would relink the library.
    if godot_cpp_stamp_node is not None:
        Requires(library, godot_cpp_stamp_node)

    env.NoCache(library)
    Default(library)

#   scons pet: the command line's client of the project service, without Godot,
# which the editor build also gives.
pet_env = core_env.Clone()
pet_env.Replace(LIBS=[], LIBPATH=[])
if pet_env["platform"] == "windows":
    pet_env.Append(LIBS=["ws2_32"])
elif pet_env["platform"] == "linux":
    # godot-cpp links libstdc++ dynamically where it allows hot reload.
    pet_env.Append(LINKFLAGS=["-pthread", "-static-libgcc", "-static-libstdc++"])
pet = pet_env.Program("{}/pet.{}.{}{}".format(bin_dir, pet_env["platform"], pet_env["arch"], pet_env["PROGSUFFIX"]), [build_dir + "/src/pet/pet.cpp"])
Alias("pet", pet)
if env["target"] == "editor" and not only_compiler_tests:
    Default(pet)

Help(
    """
Targets:
    (none)          the library of target=, and with target=editor also pet
    pet             the command line's client of the project service
    compiler_tests  the compiler's tests, without the engine; then run
                    tests/compiler/bin/compiler_tests
    compare         the comparison tool of the compiler's rewrite; then run
                    tests/compiler/bin/compare
"""
)
tests_env = core_env.Clone()
tests_env.Append(CPPPATH=["thirdparty/doctest/", "tests/compiler/"])
tests_env.Replace(LIBS=[compiler_library, pipeline_library, bytecode_library], LIBPATH=[])
# Engine builds disable exceptions; a failed REQUIRE then ends the run.
tests_env.Append(CPPDEFINES=["DOCTEST_CONFIG_NO_EXCEPTIONS_BUT_WITH_ALL_ASSERTS"])
# The stack of the editor's main thread, where the compiler runs: 8 MiB, which
# Godot links its Windows executables with (platform/windows/detect.py:575-578;
# 6b1d992) and Linux and macOS give a main thread. Windows gives 1 MiB otherwise.
if tests_env.get("is_msvc", False):
    tests_env.Append(LINKFLAGS=["/STACK:8388608"])
# A project's snapshot is read and written by code that uses nothing of the
# engine: the editor library builds it with src/adapter/editor/, and the
# compiler tests and the comparison tool take the same files. Each is globbed
# by its name, so that a tree without them yet builds the tests, while the
# editor's snapshot_export.cpp, which needs the engine, stays out.
snapshot_io = [node for name in ("json", "format", "facts") for node in Glob(build_dir + "/src/adapter/editor/snapshot_" + name + ".cpp")]
compiler_tests = tests_env.Program(
    "tests/compiler/bin/compiler_tests" if build_dir == "build" else bin_dir + "/compiler_tests",
    Glob(build_dir + "/tests/compiler/*.cpp") + Glob(build_dir + "/tests/compiler/*/*.cpp") + snapshot_io,
)
Alias("compiler_tests", compiler_tests)

# The comparison tool of the compiler's rewrite: it runs the old compiler and,
# from B3 on, the new pipeline on a project's snapshot and compares what they
# report. Built on demand, not by CI, whose compiler tests build its library
# code; it goes with the old compiler (B9). Its test_* files are the tests'.
compare_sources = [node for node in Glob(build_dir + "/tests/compiler/compare/*.cpp") if not node.name.startswith("test_")]
compare = tests_env.Program(
    "tests/compiler/bin/compare" if build_dir == "build" else bin_dir + "/compare",
    [build_dir + "/tests/compare/main.cpp"] + compare_sources + snapshot_io,
)
Alias("compare", compare)
