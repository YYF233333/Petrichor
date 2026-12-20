"""Writes the packages of a release (architecture §5 step 10).

Usage:
    python tools/package.py <libraries> <version> <output directory> [--allow-missing] [--release] [--godot <editor>]

<version> is the one in the file VERSION, which alone holds it: the build
puts it in `pet --version`, and CI packages with it, the VS Code extension
too.

<libraries> holds the libraries that tests/engine/project/petrichor.gdextension
lists and the builds of pet, at any depth, as `gh run download` leaves them.
An iOS library is an .xcframework, a directory.
Those of the build for an engine's minor version 4.<m> other than the
default are in a directory named godot-4.<m>, as SConstruct writes them, or
petrichor-4.<m>-*, as CI names their artifacts. Each build found must have
them all, unless --allow-missing is given, and the default one must be there.

petrichor-<version>-godot-4.<m>-addon.zip, one for each build, unzips into a
project as addons/petrichor/, which loads in Godot 4.<m> and later.
petrichor-<version>-demo.zip is the FPS starter kit with its migrated scripts
and the default build's plugin, in the directory petrichor-<version>-demo/.
--godot names an editor binary of the default build's engine, which formats
those scripts; this host's editor library must then be among the libraries.
tests/engine/fps/ keeps them as the migration wrote them, as the fps group
checks the formatter on them.
Its run has the limit PETRICHOR_TEST_TIMEOUT, in seconds, 60 by default.
"""

import argparse
import io
import posixpath
import re
import subprocess
import sys
import tarfile
import tempfile
import time
import zipfile
from pathlib import Path

import check_spec_translation

ROOT = Path(__file__).resolve().parent.parent
sys.exit("Off on rebuild-0.6: a package holds the editor and template libraries and pet, which went with the 0.5 implementation, and is made with tests/engine/run.py, which went with its tests.")
sys.path.insert(0, str(ROOT / "tests" / "engine"))
import run as engine_tests  # noqa: E402

ADDON = "addons/petrichor"
APIS = ("4.5", "4.6", "4.7", "4.8")
PET = ["bin/pet.windows.x86_64.exe", "bin/pet.linux.x86_64", "bin/pet.macos.universal"]
EXECUTABLES = (".dll", ".so", ".dylib", "/pet", *(name.removeprefix("bin") for name in PET))
DOCS = ("getting-started.md", "getting-started.zh.md", "language-spec.md", "language-spec.zh.md")


def git(*args, cwd=ROOT):
    return subprocess.run(["git", *args], cwd=cwd, capture_output=True, check=True).stdout


def pinned(submodule):
    return git("rev-parse", f"HEAD:{submodule}").decode().strip()


def builds(libraries):
    """The files of `libraries` by the engine minor version of their build, and
    then by name."""
    root = Path(libraries).resolve()
    found = {}
    for path in root.rglob("*"):
        if path.is_file() or path.suffix == ".xcframework":
            # The nearest directory that names a version, from `libraries` down.
            names = reversed([root.name, *path.relative_to(root).parent.parts])
            named = (re.fullmatch(r"(?:godot-|petrichor-)(4\.\d+)(?:-.*)?", name) for name in names)
            version = next((match.group(1) for match in named if match), engine_tests.DEFAULT_ENGINE)
            found.setdefault(version, {})[path.name] = path
    return found


def addon_files(found, version, allow_missing, release=False):
    """The plugin's files of the build for `version` by their paths in a
    project."""
    # pet's wrappers pick its build for the system.
    files = {f"{ADDON}/{name}": (engine_tests.PROJECT / name).read_bytes() for name in ("pet", "pet.cmd")}
    files[f"{ADDON}/petrichor.gdextension"] = engine_tests.extension_for(version).encode()
    missing = []
    for library in [library for _, library in engine_tests.libraries()] + PET:
        source = found.get(Path(library).name)
        if source is None:
            missing.append(library)
            continue
        for path in source.rglob("*") if source.is_dir() else [source]:
            if path.is_file():
                files[Path(ADDON, library, path.relative_to(source)).as_posix()] = path.read_bytes()
    if missing:
        listed = "".join(f"\n    {library}" for library in missing)
        if not allow_missing:
            sys.exit(f"The build for Godot {version} lacks these files of the addon:{listed}")
        print(f"Left out of the build for Godot {version}, as missing:{listed}")
    files[f"{ADDON}/LICENSE.md"] = (ROOT / "LICENSE").read_bytes()
    godot_cpp = (ROOT / "thirdparty" / "godot-cpp" / "LICENSE.md").read_text(encoding="utf-8")
    files[f"{ADDON}/THIRDPARTY.md"] = (
        "# Third-party notices\n\n"
        "Each library in bin/ links godot-cpp statically.\n"
        f"It is https://github.com/godotengine/godot-cpp at commit {pinned('thirdparty/godot-cpp')}, under this licence:\n\n"
        f"{godot_cpp}"
    ).encode()
    # A Windows editor loads a copy of each library, named with a leading "~"
    # (core/extension/gdextension_library_loader.cpp:196,
    # platform/windows/os_windows.cpp:489-499; ed1daf0), which a commit made
    # while it runs would take.
    files[f"{ADDON}/bin/.gitignore"] = b"~*\n"
    # Links to the repository's other files name this commit: on main between
    # releases, VERSION and its tag are those of the release before.
    commit = git("rev-parse", "HEAD").decode().strip()
    docs = DOCS if release else [name for name in DOCS if name.endswith(".zh.md") and (ROOT / "docs" / name).is_file()]
    for name in docs:
        text = (ROOT / "docs" / name).read_bytes().decode()
        text = re.sub(r"\]\((?![a-z]+:|#)([^)#]+)", lambda link: link[0] if link[1] in docs else f"](https://github.com/YYF233333/Petrichor/blob/{commit}/{posixpath.normpath('docs/' + link[1])}", text)
        files[f"{ADDON}/docs/{name}"] = text.encode()
    # Keeps the folder out of the editor's scan and of exports, include
    # filters too (editor/file_system/editor_file_system.cpp:1183-1185, 3502-3505,
    # editor/export/editor_export_platform.cpp:729-731, 1370; ed1daf0).
    files[f"{ADDON}/docs/.gdignore"] = b""
    return files


def demo_files(addon, top, godot):
    """The FPS starter kit at its pinned commit, with the migrated scripts in
    place of its own (architecture §5 step 4) and the plugin. With an
    editor, the scripts are formatted, as tests/engine/fps keeps them as the
    migration left them."""
    kit = pinned("thirdparty/starter-kit-fps")
    with tempfile.TemporaryDirectory() as tmp:
        project = Path(tmp)
        with tarfile.open(fileobj=io.BytesIO(git("archive", "--format=tar", kit, cwd=engine_tests.FPS_UPSTREAM))) as tar:
            tar.extractall(project, filter="data")
        engine_tests.migrate(project, engine_tests.FPS_MIGRATED)
        for path, data in addon.items():
            (project / path).parent.mkdir(parents=True, exist_ok=True)
            (project / path).write_bytes(data)
        files = {path.relative_to(project).as_posix(): path.read_bytes() for path in project.rglob("*") if path.is_file()}
        if godot:
            format_scripts(godot, project, files)
    files["NOTICE.md"] = (
        "# Notice\n\n"
        "The .pet scripts of this project are translated from the GDScript files of Kenney's Starter Kit FPS.\n"
        f"It is https://github.com/KenneyNL/Starter-Kit-FPS at commit {kit}, under the licence in LICENSE.md.\n"
        "addons/petrichor/ holds Petrichor, with its licences, and in docs/ its guide and language specification.\n"
    ).encode()
    guide = (ROOT / "tools" / "demo_trying.md").read_text(encoding="utf-8")
    if f"{ADDON}/docs/getting-started.md" not in addon:
        guide = guide.replace("getting-started.md#macos-quarantine", "getting-started.zh.md#macos-解除隔离")
    files["PETRICHOR.md"] = guide.encode()
    return {f"{top}/{name}": data for name, data in files.items()}


def format_scripts(godot, project, files):
    """Formats the .pet files of `files` in place, as the editor does (spec
    §13.2). Of what the runs write, only they are taken: they also import
    the project and give scripts .uid files. The import comes first, as pet
    does it, as an editor that loads the library in its first scan runs no
    command."""
    library = f"{ADDON}/{engine_tests.host_library('editor')}"
    if library not in files:
        sys.exit(f"Formatting the demo needs this host's editor library, {library}, among the libraries.")
    engine_tests.import_project(godot, project)
    _, output = engine_tests.run(godot, "-e", "--path", str(project), "--", "--petrichor-format")
    if not re.search(r"^petrichor format: \d+ script\(s\), \d+ formatted, 0 with errors", output, flags=re.M):
        sys.exit(f"Formatting the demo with {godot} failed:\n{output}")
    for name in files:
        if name.endswith(".pet"):
            files[name] = (project / name).read_bytes()


def write_zip(path, files):
    """Sorted entries, all dated at the last commit, with Unix permissions."""
    date = time.gmtime(int(git("log", "-1", "--format=%ct")))[:6]
    with zipfile.ZipFile(path, "w") as archive:
        for name in sorted(files):
            info = zipfile.ZipInfo(name, date)
            info.create_system = 3
            info.external_attr = (0o100755 if name.endswith(EXECUTABLES) else 0o100644) << 16
            info.compress_type = zipfile.ZIP_DEFLATED
            archive.writestr(info, files[name])
    print(path)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("libraries")
    parser.add_argument("version")
    parser.add_argument("output")
    parser.add_argument("--allow-missing", action="store_true")
    parser.add_argument("--godot")
    parser.add_argument("--release", action="store_true", help="validate all release translations and include the English guide and spec")
    args = parser.parse_args()
    if args.release:
        errors = list(check_spec_translation.verify(ROOT, "HEAD"))
        if errors:
            sys.exit("\n".join(errors))
    output = Path(args.output)
    output.mkdir(parents=True, exist_ok=True)
    found = builds(args.libraries)
    if unexpected := found.keys() - set(APIS):
        sys.exit(f"Unsupported Godot builds in {args.libraries}: {', '.join(sorted(unexpected))}.")
    if engine_tests.DEFAULT_ENGINE not in found:
        sys.exit(f"{args.libraries} lacks the build for Godot {engine_tests.DEFAULT_ENGINE}, whose addon the demo has.")
    if not args.allow_missing and (missing := set(APIS) - found.keys()):
        sys.exit(f"{args.libraries} lacks builds for Godot {', '.join(sorted(missing))}.")
    for version in sorted(found, key=lambda v: tuple(map(int, v.split(".")))):
        addon = addon_files(found[version], version, args.allow_missing, args.release)
        write_zip(output / f"petrichor-{args.version}-godot-{version}-addon.zip", addon)
        if version == engine_tests.DEFAULT_ENGINE:
            write_zip(output / f"petrichor-{args.version}-demo.zip", demo_files(addon, f"petrichor-{args.version}-demo", args.godot))


if __name__ == "__main__":
    main()
