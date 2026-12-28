"""The Lean library (admit.h, front.h), which SConstruct builds with `scons library`.

It links Lean's runtime, built here from the sources of the release that
lean/lean-toolchain names, without GMP; the mimalloc and libuv that the
release was built with; the C that Lake emits for lean/Admit.lean,
lean/Front/Entry.lean and the modules of this package they import; the
toolchain's Init and Std; and the entries of SOURCES, linked into one shared
library that exports SYMBOLS alone and carries its own C++ standard library.

The runtime follows Lean's src/CMakeLists.txt for a Release build and its
sources src/runtime/CMakeLists.txt:60-98 without openssl.cpp and the solver
that cadical.cpp can call, which only the Lean package uses, with the default
TLS model of a library loaded after its process starts; the official
libleanrt.a takes local-exec, which reads and writes another module's TLS from
a library. libuv's sources and defines follow its CMakeLists.txt:175-336. On
Windows the library is of MinGW-w64's ABI, as the toolchain's Init and Std are,
and the extension, of MSVC's, calls it through C alone.
"""

import concurrent.futures
import glob
import hashlib
import os
import shutil
import subprocess
import tarfile
import urllib.request

LEAN = "4.37.1"
# The archives that GitHub makes from the tags, and the members taken.
# Lean's CMakeLists.txt:159-164 names mimalloc's tag; the toolchain's
# lib/libuv.a reports libuv's version.
ARCHIVES = [
    (f"https://github.com/leanprover/lean4/archive/refs/tags/v{LEAN}.tar.gz", "5f5bfdb0155cd36348c7f109ddd8a8600f585de61a1843c1032dcecfbeaeefed", [f"lean4-{LEAN}/src/runtime", f"lean4-{LEAN}/src/util", f"lean4-{LEAN}/src/include"]),
    ("https://github.com/microsoft/mimalloc/archive/refs/tags/v3.4.5.tar.gz", "19a43af0645c57d348e729d5b31e23e912582911bb1047f795790834d3416221", ["mimalloc-3.4.5"]),
    ("https://github.com/libuv/libuv/archive/refs/tags/v1.53.0.tar.gz", "279f3f67a24bb9921fe999ca6cd5e332fade8d515873ef9ba054b70e70a31d9e", ["libuv-1.53.0"]),
]
RUNTIME = "debug thread mpz utf8 object apply exception interrupt memory stackinfo compact init_module io hash byteslice platform alloc allocprof sharecommon process object_ref mpn mutex uv/net_addr uv/event_loop uv/timer uv/tcp uv/udp uv/dns uv/system uv/signal uv/process cadical".split()
UV_COMMON = "fs-poll idna inet random strscpy strtok thread-common threadpool timer uv-common uv-data-getter-setters version".split()
UV_WINDOWS = ["win/" + f for f in "async core detect-wakeup dl error fs fs-event getaddrinfo getnameinfo handle loop-watcher pipe thread poll process process-stdio signal snprintf stream tcp tty udp util winapi winsock".split()]
UV_UNIX = ["unix/" + f for f in "async core dl fs getaddrinfo getnameinfo loop-watcher loop pipe poll process random-devurandom signal stream tcp thread tty udp".split()]
UV_LINUX = ["unix/" + f for f in "proctitle linux procfs-exepath random-getrandom random-sysctl-linux".split()]
UV_MACOS = ["unix/" + f for f in "proctitle bsd-ifaddrs kqueue random-getentropy darwin-proctitle darwin fsevents".split()]
SYMBOLS = ["petrichor_admit", "petrichor_front_v2"]
SOURCES = ["src/admit/" + f for f in ("admit.cpp", "front.cpp", "lean_start.cpp")]
HEADERS = ["src/admit/" + f for f in ("admit.h", "front.h", "lean_start.h", "stack.h")]


def file_name(platform, arch):
    prefix, suffix = {"windows": ("", ".dll"), "linux": ("lib", ".so"), "macos": ("lib", ".dylib")}[platform]
    return f"{prefix}petrichor_admit.{platform}.{arch}{suffix}"


def host_arch():
    import platform

    machine = platform.machine().lower()
    return {"amd64": "x86_64", "aarch64": "arm64"}.get(machine, machine)


class Toolchain:
    """The compilers, flags and libraries of the host platform."""

    def __init__(self, platform, path):
        self.platform = platform
        self.pic = [] if platform == "windows" else ["-fPIC"]
        self.target = []
        self.sdk_includes = []
        if platform == "windows":
            # LLVM's Windows release has clang-cl alone; the same driver takes
            # GCC's command line by name. MinGW-w64 gives the C and C++
            # headers and libraries, the Windows SDK icu.h.
            clang = shutil.which("clang-cl", path=path)
            gcc = shutil.which("gcc", path=path)
            if not clang or not gcc:
                raise RuntimeError("Building the Lean library on Windows needs LLVM's clang-cl and MinGW-w64's gcc on PATH, whose headers and libraries it builds with.")
            self.mingw = os.path.dirname(os.path.dirname(gcc))
            self.cc = [clang, "--driver-mode=gcc"]
            self.cxx = [clang, "--driver-mode=g++"]
            self.target = ["--target=x86_64-w64-windows-gnu", "--sysroot=" + self.mingw]
            kits = sorted(glob.glob("C:/Program Files (x86)/Windows Kits/10/Include/10.*"))
            if not kits:
                raise RuntimeError("Building the Lean library on Windows needs the Windows SDK, for icu.h.")
            self.sdk_includes = ["-idirafter", kits[-1] + "/um", "-idirafter", kits[-1] + "/shared"]
            self.defines = ["-DLEAN_WINDOWS", "-DLEAN_WIN_STACK_SIZE=104857600", "-DWIN32_LEAN_AND_MEAN"]
            self.uv_defines = ["-DWIN32_LEAN_AND_MEAN", "-D_WIN32_WINNT=0x0A00", "-D_CRT_DECLARE_NONSTDC_NAMES=0"]
            self.uv_files = UV_COMMON + UV_WINDOWS
            self.link = ["-shared", "-static", "-Wl,--gc-sections", "-s"]
            self.libs = [f"-l{lib}" for lib in "psapi user32 advapi32 iphlpapi userenv ws2_32 dbghelp ole32 shell32 synchronization icu bcrypt pthread".split()]
            self.group = True
        else:
            clang, clangxx = shutil.which("clang", path=path), shutil.which("clang++", path=path)
            if not clang or not clangxx:
                raise RuntimeError("Building the Lean library needs clang and clang++ on PATH.")
            self.cc, self.cxx = [clang], [clangxx]
            self.defines = []
            unix = ["-D_FILE_OFFSET_BITS=64", "-D_LARGEFILE_SOURCE"]
            if platform == "linux":
                self.uv_defines = ["-D_GNU_SOURCE", "-D_POSIX_C_SOURCE=200112"] + unix
                self.uv_files = UV_COMMON + UV_UNIX + UV_LINUX
                self.link = ["-shared", "-static-libstdc++", "-static-libgcc", "-Wl,--no-undefined", "-Wl,--gc-sections", "-Wl,--exclude-libs,ALL", "-s"]
                self.libs = ["-lpthread", "-ldl", "-lrt", "-lm"]
                self.group = True
            else:
                sdk = subprocess.run(["xcrun", "--show-sdk-path"], capture_output=True, text=True, check=True).stdout.strip()
                self.target = ["-isysroot", sdk, "-mmacosx-version-min=11.0"]
                self.uv_defines = ["-D_DARWIN_UNLIMITED_SELECT=1", "-D_DARWIN_USE_64_BIT_INODE=1"] + unix
                self.uv_files = UV_COMMON + UV_UNIX + UV_MACOS
                self.link = ["-dynamiclib", "-Wl,-dead_strip"] + [f"-Wl,-exported_symbol,_{s}" for s in SYMBOLS]
                self.libs = ["-framework", "CoreFoundation", "-framework", "CoreServices"]
                self.group = False

    def version(self):
        return subprocess.run(self.cxx + ["--version"], capture_output=True, text=True).stdout.splitlines()[0]


def fetch(directory):
    """Each archive's members under `directory`, downloaded and checked once."""
    os.makedirs(directory, exist_ok=True)
    for url, sha256, members in ARCHIVES:
        done = os.path.join(directory, sha256 + ".done")
        if os.path.exists(done):
            continue
        archive = os.path.join(directory, sha256 + ".tar.gz")
        for attempt in range(3):
            try:
                urllib.request.urlretrieve(url, archive)
                break
            except OSError:
                if attempt == 2:
                    raise
        with open(archive, "rb") as file:
            actual = hashlib.sha256(file.read()).hexdigest()
        if actual != sha256:
            raise RuntimeError(f"{url} has SHA-256 {actual}; it should be {sha256}.")
        with tarfile.open(archive) as tar:
            tar.extractall(directory, [m for m in tar.getmembers() if any(m.name == p or m.name.startswith(p + "/") for p in members)], filter="data")
        os.remove(archive)
        open(done, "w").close()


def run_all(commands, jobs):
    """Runs the commands, `jobs` at a time; the output of the first that fails."""

    def run(command):
        result = subprocess.run(command, capture_output=True, text=True, errors="replace")
        return None if result.returncode == 0 else f"{subprocess.list2cmdline(command)}\n{result.stdout}{result.stderr}"

    with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        for failure in pool.map(run, commands):
            if failure:
                raise RuntimeError(failure)


def build_runtime(target, sources, toolchain, lean_prefix, jobs):
    """Lean's runtime with mimalloc and libuv, as one static archive."""
    with open("lean/lean-toolchain", encoding="utf-8") as file:
        named = file.read().strip()
    if named != f"leanprover/lean4:v{LEAN}":
        raise RuntimeError(f"lean/lean-toolchain names {named}; src/admit/lean_library.py holds the runtime's sources of v{LEAN}.")
    out = os.path.dirname(target)
    objects, include = os.path.join(out, "runtime"), os.path.join(out, "include")
    os.makedirs(objects, exist_ok=True)
    os.makedirs(os.path.join(include, "lean"), exist_ok=True)
    lean_src = os.path.join(sources, f"lean4-{LEAN}", "src")
    mi = os.path.join(sources, "mimalloc-3.4.5")
    uv = os.path.join(sources, "libuv-1.53.0")
    # config.h and version.h as the toolchain installed them: LEAN_MIMALLOC,
    # which Init and Std were compiled with, and no GMP, which only the
    # runtime reads.
    for header in ("config.h", "version.h"):
        shutil.copyfile(os.path.join(lean_prefix, "include", "lean", header), os.path.join(include, "lean", header))
    shutil.copyfile(os.path.join(mi, "include", "mimalloc.h"), os.path.join(include, "lean", "mimalloc.h"))
    githash = subprocess.run([os.path.join(lean_prefix, "bin", "lean"), "--githash"], capture_output=True, text=True, check=True).stdout.strip()
    with open(os.path.join(include, "githash.h"), "w", encoding="utf-8") as file:
        file.write(f'#define LEAN_GITHASH "{githash}"\n')

    t = toolchain
    runtime_flags = t.target + ["-std=c++20", "-O3", "-DNDEBUG", "-w", "-ffp-contract=off", "-DLEAN_MULTI_THREAD", '-DLEAN_BUILD_TYPE="Release"', "-D__CLANG__", "-ULEAN_EXPORTING"] + t.pic + t.defines
    runtime_includes = ["-I" + lean_src, "-I" + os.path.join(lean_src, "include"), "-I" + include, "-I" + os.path.join(uv, "include")] + t.sdk_includes
    commands, outputs = [], []

    def add(command, source, name):
        output = os.path.join(objects, name + ".o")
        commands.append(command + ["-c", source, "-o", output])
        outputs.append(output)

    for f in RUNTIME:
        add(t.cxx + runtime_flags + runtime_includes, os.path.join(lean_src, "runtime", f + ".cpp"), "rt_" + f.replace("/", "_"))
    add(t.cxx + runtime_flags + runtime_includes, os.path.join("src", "admit", "runtime_start.cpp"), "rt_start")
    # src/runtime/CMakeLists.txt:1-34: mimalloc and Lean's allocation of small objects as one file, with every symbol of mimalloc visible.
    mimalloc = ["-DMI_SHARED_LIB", "-DMI_SHARED_LIB_EXPORT", "-DMI_WIN_NOREDIRECT", "-DMI_MAX_ALIGN_SIZE=8", "-DMI_SECURE=0", "-I" + os.path.join(mi, "include"), "-I" + os.path.join(mi, "src")]
    add(t.cxx + runtime_flags + mimalloc + runtime_includes, os.path.join(lean_src, "runtime", "mimalloc.cpp"), "rt_mimalloc")
    for f in t.uv_files:
        add(t.cc + t.target + ["-std=gnu11", "-O3", "-DNDEBUG", "-w", "-fno-strict-aliasing", "-I" + os.path.join(uv, "include"), "-I" + os.path.join(uv, "src")] + t.pic + t.uv_defines, os.path.join(uv, "src", f + ".c"), "uv_" + f.replace("/", "_"))
    run_all(commands, jobs)
    if os.path.exists(target):
        os.remove(target)
    ar = os.path.join(t.mingw, "bin", "ar") if t.platform == "windows" else "ar"
    subprocess.run([ar, "rcs", target] + outputs, check=True)


def build_library(target, runtime, toolchain, lake, lean_prefix, modules, jobs):
    """The library: the C that Lake emits for the modules, with SOURCES, the
    toolchain's Init and Std and the runtime."""
    out = os.path.join(os.path.dirname(runtime), "admit")
    os.makedirs(out, exist_ok=True)
    t = toolchain
    lean_include = os.path.join(lean_prefix, "include")
    commands, objects = [], []
    if t.platform == "linux":
        # Lake already builds position-independent objects for the test executables.
        # The linker's version script below limits their exports to SYMBOLS.
        query = subprocess.run([lake, "-q", "query", *[f"+{m}:c.o" for m in modules]], cwd="lean", check=True, capture_output=True, text=True)
        objects = query.stdout.splitlines()
    else:
        subprocess.run([lake, "-q", "build", *[f"+{m}:c" for m in modules]], cwd="lean", check=True, capture_output=True, text=True)
        for module in modules:
            output = os.path.join(out, module + ".o")
            commands.append(t.cc + t.target + ["-O3", "-DNDEBUG", "-w", "-I" + lean_include] + t.pic + ["-c", os.path.join("lean", ".lake", "build", "ir", *module.split(".")) + ".c", "-o", output])
            objects.append(output)
    for source in SOURCES:
        output = os.path.join(out, "entry_" + os.path.splitext(os.path.basename(source))[0] + ".o")
        commands.append(t.cxx + t.target + ["-std=c++17", "-O2", "-fvisibility=hidden", "-Isrc", "-I" + lean_include] + t.pic + ["-c", source, "-o", output])
        objects.append(output)
    run_all(commands, jobs)

    lib = os.path.join(lean_prefix, "lib", "lean")
    archives = [os.path.join(lib, "libStd.a"), os.path.join(lib, "libInit.a"), runtime]
    if t.group:
        archives = [archives[0], "-Wl,--start-group", *archives[1:], "-Wl,--end-group"]
    link = list(t.link)
    if t.platform == "linux":
        script = os.path.join(out, "exports.map")
        with open(script, "w", encoding="utf-8") as file:
            file.write(f"{{ global: {'; '.join(SYMBOLS)}; local: *; }};\n")
        link.append("-Wl,--version-script=" + script)
    subprocess.run(t.cxx + t.target + link + ["-o", target] + objects + archives + t.libs, check=True, capture_output=True, text=True)
    if t.platform == "macos":
        subprocess.run(["strip", "-x", target], check=True)
