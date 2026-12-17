"""Exports the snapshot of a project for the compiler's rewrite (rewrite plan
B0, tests/compare/format.md), which the comparison tool reads.

    python tools/snapshot_export.py <godot> <project> <out> [--timeout S] [--memory-cap-mb N]
    python tools/snapshot_export.py <godot> --game fps|ring|deck <out> [--timeout S] [--memory-cap-mb N]

Copies the project to build/snapshots/work/<name>, without .godot/, with the
editor library of tests/engine/project/: into addons/petrichor/ when the
project has one, else as bin/ and petrichor.gdextension at its root. A game
is its GDScript original from the submodule with the migrated scripts of
tests/engine/ put in, as the engine tests prepare it. Then runs the editor on
the copy twice, `--headless --path <copy> --import` and `--headless -e --path
<copy> -- --petrichor-snapshot=<out>`, each at below-normal priority within the
time box, started only while the memory cap and 4 GB stay free, and ended
when free memory falls below 4 GB. On Windows each runs in a Job Object that
caps its memory and gives its peak commit. The editor's settings, data and
caches go to <name>.config and <name>.cache beside the copy, as the engine
tests keep them (tests/engine/run.py, prepare_project()).

Writes each step's output to <out>.import.log and <out>.export.log, and the
run to <out>.run.json: the source, the commit and library, and each step's
command, exit code, wall time and peak commit. Exits 0 once <out> has its
manifest, which the editor writes last. Run it only on a copy of a project
you may load: loading a GDScript runs its static initializers.

Goes with the old compiler (B9).
"""

import argparse
import hashlib
import json
import os
import shutil
import stat
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tests" / "engine"))
import run as engine  # noqa: E402  (tests/engine/run.py: the test project and the games)

WINDOWS = sys.platform == "win32"
MB = 1 << 20
# Free memory that every run leaves the laptop's other work (local/run.md).
RESERVE_MB = 4096
ROOM_WAIT = 600
GAMES = {
    "fps": (engine.prepare_fps, engine.FPS_UPSTREAM, engine.FPS_MIGRATED),
    "ring": (engine.prepare_ring, engine.RING_UPSTREAM, engine.RING_MIGRATED),
    "deck": (engine.prepare_deck, engine.DECK_UPSTREAM, engine.DECK_MIGRATED),
}

if WINDOWS:
    import ctypes
    from ctypes import wintypes

    kernel32 = ctypes.WinDLL("kernel32", use_last_error=True)
    ntdll = ctypes.WinDLL("ntdll")

    class IoCounters(ctypes.Structure):
        _fields_ = [(name, ctypes.c_ulonglong) for name in ("reads", "writes", "others", "read_bytes", "write_bytes", "other_bytes")]

    class BasicLimits(ctypes.Structure):
        _fields_ = [
            ("PerProcessUserTimeLimit", ctypes.c_int64),
            ("PerJobUserTimeLimit", ctypes.c_int64),
            ("LimitFlags", wintypes.DWORD),
            ("MinimumWorkingSetSize", ctypes.c_size_t),
            ("MaximumWorkingSetSize", ctypes.c_size_t),
            ("ActiveProcessLimit", wintypes.DWORD),
            ("Affinity", ctypes.c_size_t),
            ("PriorityClass", wintypes.DWORD),
            ("SchedulingClass", wintypes.DWORD),
        ]

    class ExtendedLimits(ctypes.Structure):
        _fields_ = [
            ("BasicLimitInformation", BasicLimits),
            ("IoInfo", IoCounters),
            ("ProcessMemoryLimit", ctypes.c_size_t),
            ("JobMemoryLimit", ctypes.c_size_t),
            ("PeakProcessMemoryUsed", ctypes.c_size_t),
            ("PeakJobMemoryUsed", ctypes.c_size_t),
        ]

    class Accounting(ctypes.Structure):
        _fields_ = [
            ("TotalUserTime", ctypes.c_int64),
            ("TotalKernelTime", ctypes.c_int64),
            ("ThisPeriodTotalUserTime", ctypes.c_int64),
            ("ThisPeriodTotalKernelTime", ctypes.c_int64),
            ("TotalPageFaultCount", wintypes.DWORD),
            ("TotalProcesses", wintypes.DWORD),
            ("ActiveProcesses", wintypes.DWORD),
            ("TotalTerminatedProcesses", wintypes.DWORD),
        ]

    class MemoryStatus(ctypes.Structure):
        _fields_ = [
            ("dwLength", wintypes.DWORD),
            ("dwMemoryLoad", wintypes.DWORD),
            ("ullTotalPhys", ctypes.c_ulonglong),
            ("ullAvailPhys", ctypes.c_ulonglong),
            ("ullTotalPageFile", ctypes.c_ulonglong),
            ("ullAvailPageFile", ctypes.c_ulonglong),
            ("ullTotalVirtual", ctypes.c_ulonglong),
            ("ullAvailVirtual", ctypes.c_ulonglong),
            ("ullAvailExtendedVirtual", ctypes.c_ulonglong),
        ]

    kernel32.CreateJobObjectW.restype = wintypes.HANDLE
    kernel32.SetInformationJobObject.argtypes = [wintypes.HANDLE, ctypes.c_int, ctypes.c_void_p, wintypes.DWORD]
    kernel32.QueryInformationJobObject.argtypes = [wintypes.HANDLE, ctypes.c_int, ctypes.c_void_p, wintypes.DWORD, ctypes.c_void_p]
    kernel32.AssignProcessToJobObject.argtypes = [wintypes.HANDLE, wintypes.HANDLE]
    kernel32.TerminateJobObject.argtypes = [wintypes.HANDLE, wintypes.UINT]
    kernel32.CloseHandle.argtypes = [wintypes.HANDLE]
    ntdll.NtResumeProcess.argtypes = [wintypes.HANDLE]

    JOB_EXTENDED_LIMITS = 9
    JOB_ACCOUNTING = 1
    LIMIT_PRIORITY_CLASS = 0x20
    LIMIT_JOB_MEMORY = 0x200
    LIMIT_KILL_ON_JOB_CLOSE = 0x2000
    BELOW_NORMAL = 0x4000
    CREATE_SUSPENDED = 0x4


def free_mb():
    """Free physical memory, or None where it is not read."""
    if WINDOWS:
        status = MemoryStatus()
        status.dwLength = ctypes.sizeof(status)
        kernel32.GlobalMemoryStatusEx(ctypes.byref(status))
        return status.ullAvailPhys / MB
    try:
        with open("/proc/meminfo", encoding="ascii") as meminfo:
            for line in meminfo:
                if line.startswith("MemAvailable:"):
                    return int(line.split()[1]) / 1024
    except OSError:
        pass
    return None


def room_for(cap_mb):
    """Whether the cap and the reserve fit in free memory, waiting up to
    ROOM_WAIT seconds for them."""
    deadline = time.monotonic() + ROOM_WAIT
    while True:
        free = free_mb()
        if free is None or free >= cap_mb + RESERVE_MB:
            return True
        if time.monotonic() > deadline:
            return False
        print(f"waiting: {free:.0f} MB free, {cap_mb + RESERVE_MB} MB needed", flush=True)
        time.sleep(30)


def new_job(cap_mb):
    job = kernel32.CreateJobObjectW(None, None)
    limits = ExtendedLimits()
    limits.BasicLimitInformation.LimitFlags = LIMIT_JOB_MEMORY | LIMIT_KILL_ON_JOB_CLOSE | LIMIT_PRIORITY_CLASS
    limits.BasicLimitInformation.PriorityClass = BELOW_NORMAL
    limits.JobMemoryLimit = cap_mb * MB
    if not job or not kernel32.SetInformationJobObject(job, JOB_EXTENDED_LIMITS, ctypes.byref(limits), ctypes.sizeof(limits)):
        sys.exit(f"snapshot_export: no Job Object (error {ctypes.get_last_error()})")
    return job


def job_query(job, info_class, structure):
    value = structure()
    kernel32.QueryInformationJobObject(job, info_class, ctypes.byref(value), ctypes.sizeof(value), None)
    return value


def run_step(name, command, log, cap_mb, timeout, env):
    """Runs one editor, its output to `log`; what it took."""
    started = time.monotonic()
    ended_by = None
    job = None
    with open(log, "wb") as sink:
        if WINDOWS:
            # Started suspended, so that all it starts is in the job.
            job = new_job(cap_mb)
            process = subprocess.Popen(command, stdin=subprocess.DEVNULL, stdout=sink, stderr=subprocess.STDOUT, env=env, creationflags=CREATE_SUSPENDED | BELOW_NORMAL)
            if not kernel32.AssignProcessToJobObject(job, int(process._handle)):
                process.kill()
                process.wait()
                sys.exit(f"snapshot_export: the editor did not go into the Job Object (error {ctypes.get_last_error()})")
            ntdll.NtResumeProcess(int(process._handle))
        else:
            process = subprocess.Popen(command, stdin=subprocess.DEVNULL, stdout=sink, stderr=subprocess.STDOUT, env=env, start_new_session=True, preexec_fn=lambda: os.nice(10))
        while process.poll() is None:
            free = free_mb()
            if time.monotonic() - started > timeout:
                ended_by = f"time box {timeout} s"
            elif free is not None and free < RESERVE_MB:
                ended_by = f"free memory {free:.0f} MB"
            if ended_by:
                if WINDOWS:
                    kernel32.TerminateJobObject(job, 1)
                else:
                    os.killpg(process.pid, 9)
                break
            time.sleep(1)
        process.wait()
        wall = time.monotonic() - started
    peak = None
    if WINDOWS:
        # What the editor started ends with it; give it engine.ENDING seconds.
        deadline = time.monotonic() + engine.ENDING
        while job_query(job, JOB_ACCOUNTING, Accounting).ActiveProcesses and time.monotonic() < deadline:
            time.sleep(0.5)
        peak = round(job_query(job, JOB_EXTENDED_LIMITS, ExtendedLimits).PeakJobMemoryUsed / MB)
        kernel32.CloseHandle(job)
    code = process.returncode
    return {
        "name": name,
        "command": [str(part) for part in command],
        "exit_code": code,
        "exit_code_hex": hex(code & 0xFFFFFFFF) if code is not None else None,
        "wall_s": round(wall, 1),
        "peak_commit_mb": peak,
        "ended_by": ended_by,
        "log": str(log),
    }


def remove(path):
    """A directory this tool made before, files marked read-only too."""

    def writable(function, failed, _):
        os.chmod(failed, stat.S_IWRITE)
        function(failed)

    if path.exists():
        shutil.rmtree(path, **({"onexc": writable} if sys.version_info >= (3, 12) else {"onerror": writable}))


def install_extension(project):
    """The editor library of the test project: in place of the one in the
    project's addons/petrichor/, laid out as the engine tests lay out pet's
    project (tests/engine/run.py, run_pet_group()), or else at the root as
    they copy a game (copy_project())."""
    addon = project / "addons" / "petrichor"
    if addon.is_dir():
        (addon / "bin").mkdir(exist_ok=True)
        shutil.copy(engine.PROJECT / "petrichor.gdextension", addon)
        for name in (engine.host_library("editor"), engine.PET):
            if (engine.PROJECT / name).is_file():
                shutil.copy(engine.PROJECT / name, addon / name)
        return
    shutil.copy(engine.PROJECT / "petrichor.gdextension", project)
    shutil.copytree(engine.PROJECT / "bin", project / "bin", dirs_exist_ok=True, ignore=shutil.ignore_patterns("*.exp", "*.lib", "~*"))


def isolated(config, cache):
    """The environment of the editor, whose settings, data and caches are then
    beside the copy, as in the engine tests; macOS keeps them under HOME."""
    env = dict(os.environ)
    if WINDOWS:
        env.update(APPDATA=str(config), LOCALAPPDATA=str(cache))
    elif sys.platform == "linux":
        env.update(XDG_CONFIG_HOME=str(config), XDG_DATA_HOME=str(config), XDG_CACHE_HOME=str(cache))
    return env


def file_sha256(path):
    digest = hashlib.sha256()
    with open(path, "rb") as file:
        for block in iter(lambda: file.read(1 << 20), b""):
            digest.update(block)
    return digest.hexdigest()


def commit():
    try:
        return subprocess.run(["git", "rev-parse", "HEAD"], cwd=ROOT, capture_output=True, text=True, check=True).stdout.strip()
    except (OSError, subprocess.CalledProcessError):
        return None


def main():
    parser = argparse.ArgumentParser(usage="%(prog)s <godot> (<project> | --game fps|ring|deck) <out> [--timeout S] [--memory-cap-mb N]", description=__doc__.split("\n\n")[0])
    parser.add_argument("godot")
    parser.add_argument("paths", nargs="+", metavar="<project> <out>")
    parser.add_argument("--game", choices=sorted(GAMES))
    parser.add_argument("--timeout", type=int, default=3600, help="seconds for each step (3600)")
    parser.add_argument("--memory-cap-mb", type=int, default=6144, help="the editor's memory, in MB (6144)")
    args = parser.parse_args()
    if len(args.paths) != (1 if args.game else 2):
        parser.error("give <project> <out>, or --game and <out>")
    godot = Path(args.godot).resolve()
    out = Path(args.paths[-1]).resolve()
    if args.game:
        prepare, source, migrated = GAMES[args.game]
        name = args.game
        if not (source / "project.godot").is_file():
            sys.exit(f"{source} is empty. Check it out with: git submodule update --init {source.relative_to(ROOT).as_posix()}")
    else:
        source = Path(args.paths[0]).resolve()
        name = source.name
        if not (source / "project.godot").is_file():
            sys.exit(f"{source} has no project.godot")
    library = engine.PROJECT / engine.host_library("editor")
    if not library.is_file():
        sys.exit(f"{library} is missing. Build it with: scons")
    if out.exists() and (not out.is_dir() or any(out.iterdir())):
        sys.exit(f"{out} is there and is not an empty directory")
    out.parent.mkdir(parents=True, exist_ok=True)

    work = ROOT / "build" / "snapshots" / "work" / name
    config = work.with_name(name + ".config")
    cache = work.with_name(name + ".cache")
    for each in (work, config, cache):
        remove(each)
    work.parent.mkdir(parents=True, exist_ok=True)
    if args.game:
        # Copies the extension too (copy_project()).
        prepare(work)
        engine.migrate(work, migrated)
    else:
        shutil.copytree(source, work, ignore=lambda folder, names: {".godot", ".git"} & set(names) if Path(folder) == source else set())
        install_extension(work)
    config.mkdir()
    cache.mkdir()
    env = isolated(config, cache)

    record = {
        "source": str(source),
        "game": args.game,
        "copy": str(work),
        "petrichor_commit": commit(),
        "library": str(library),
        "library_sha256": file_sha256(library),
        "godot": str(godot),
        "out": str(out),
        "memory_cap_mb": args.memory_cap_mb,
        "timeout_s": args.timeout,
        "steps": [],
    }
    steps = [
        ("import", [godot, "--headless", "--path", work, "--import"]),
        ("export", [godot, "--headless", "-e", "--path", work, "--", f"--petrichor-snapshot={out}"]),
    ]
    for step, command in steps:
        if not room_for(args.memory_cap_mb):
            record["steps"].append({"name": step, "ended_by": f"not started: under {args.memory_cap_mb + RESERVE_MB} MB free for {ROOM_WAIT} s"})
            break
        ran = run_step(step, command, out.with_name(f"{out.name}.{step}.log"), args.memory_cap_mb, args.timeout, env)
        record["steps"].append(ran)
        print(f"{step}: exit {ran['exit_code']} ({ran['exit_code_hex']}), {ran['wall_s']} s, peak commit {ran['peak_commit_mb']} MB" + (f", ended by {ran['ended_by']}" if ran["ended_by"] else ""), flush=True)
    record["manifest"] = (out / "manifest.json").is_file()
    out.with_name(out.name + ".run.json").write_text(json.dumps(record, indent=1) + "\n", encoding="utf-8")

    log = out.with_name(out.name + ".export.log")
    text = log.read_text(encoding="utf-8", errors="replace") if log.is_file() else ""
    for line in text.splitlines():
        if line.startswith("petrichor snapshot:") or "The headless Godot editor loaded Petrichor only" in line:
            print(line)
    if not record["manifest"]:
        print(f"{out} has no manifest; the end of {log}:\n{text[-4000:]}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
