"""The release's acceptance test: without a C++ toolchain, a project is
edited, checked with pet, exported and run on the host (architecture §5,
step 10), or exported and run on other platforms (§6.3).

Usage:
    python tests/acceptance/run.py <godot editor binary> <export templates directory> <addon zip> [<demo zip>]
    python tests/acceptance/run.py <godot editor binary> <export templates directory> <addon zip> --target <preset> [--target <preset>...]
    python tests/acceptance/run.py <godot editor binary> [<export templates directory>] <addon zip> --tour [--release]

The editor and the export templates are the official ones of a Godot version
that the addon is for, and for the demo, of the engine of its build. The
templates directory holds the templates of the platforms exported to, as the
official .tpz, a zip, has them in templates/. The test names them in the
presets' custom_template, and leaves the editor's data directory alone. The
zips are those tools/package.py writes. Each engine run has the limit PETRICHOR_TEST_TIMEOUT, in seconds, 60
by default.

A target is a preset of the project's export_presets.cfg for another
platform. There the project's release export runs, and a debug export of the
language tests (tests/engine/run.py's language group), the widest check of
the bytecode's layouts on 32-bit targets. A Web export is played in headless
Chromium (the Python package playwright), an Android one on the device that
adb reaches, signed with a key made for the run (keytool), and an iOS one is
built unsigned for iOS devices with xcodebuild.

--tour checks the Chinese tour and any English edition present. --release
requires both editions. The tour uses no export templates.
"""

import argparse
import functools
import http.server
import os
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time
import zipfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "engine"))
import run as engine  # noqa: E402

LINE = "acceptance: the squares of 1 to 10 add up to 385"
DOCS = HERE.parent.parent / "docs"
# The line before the script of the tour that tour/main.tscn carries.
ON_SCENE = "<!-- On the scene of tests/acceptance/tour. -->\n"
SCENE_SCRIPT = "scene.pet"
# The game's, as the Android preset names it.
IDENTIFIER = "org.petrichor.acceptance"

# The templates of each preset for a debug and a release export
# (platform/windows/export/export_plugin.cpp:374-376,
# platform/linuxbsd/export/export_plugin.cpp:157-159,
# platform/macos/export/export_plugin.cpp:1647,
# platform/web/export/export_plugin.h:59-72,
# platform/android/export/export_plugin.cpp:4104-4106,
# editor/export/editor_export_platform_apple_embedded.cpp:1686; ed1daf0).
TEMPLATES = {
    "Windows Desktop": ("windows_debug_x86_64.exe", "windows_release_x86_64.exe"),
    "Linux": ("linux_debug.x86_64", "linux_release.x86_64"),
    "macOS": ("macos.zip", "macos.zip"),
    "Web": ("web_dlink_debug.zip", "web_dlink_release.zip"),
    "Web without threads": ("web_dlink_nothreads_debug.zip", "web_dlink_nothreads_release.zip"),
    "Android": ("android_debug.apk", "android_release.apk"),
    "iOS": ("ios.zip", "ios.zip"),
}
TARGETS = ["Web", "Web without threads", "Android", "iOS"]
# The file a host export writes, and the game's executable in it.
EXPORTED, EXECUTABLE = {
    "Windows Desktop": ("acceptance.exe", "acceptance.exe"),
    "Linux": ("acceptance.x86_64", "acceptance.x86_64"),
    "macOS": ("acceptance.app", "acceptance.app/Contents/MacOS/acceptance"),
}[engine.HOST_PLATFORM]


def set_options(project, preset, options):
    """Sets options of a preset of the project's export_presets.cfg."""
    presets = project / "export_presets.cfg"
    text = presets.read_text(encoding="utf-8")
    index = re.search(rf'^\[preset\.(\d+)\]\n\nname="{preset}"$', text, flags=re.M).group(1)
    lines = "".join(f'{key}="{value}"\n' for key, value in options.items())
    presets.write_text(text.replace(f"[preset.{index}.options]\n\n", f"[preset.{index}.options]\n\n{lines}"), encoding="utf-8")


def use_templates(project, templates, preset):
    """Names the preset's templates, which an export then takes in place of
    those installed in the editor's data directory
    (editor/export/editor_export_platform_pc.cpp:161-170,
    platform/macos/export/export_plugin.cpp:1638-1647,
    platform/web/export/export_plugin.cpp:509-515; ed1daf0). A Web page
    prints the engine's exit code (platform/web/js/engine/config.js:357-374)
    and has no sound, as a headless run on the desktop: a game that quits
    before the audio worklet starts never exits
    (platform/web/js/libs/library_godot_audio.js:1326-1328, 1958-1967;
    ed1daf0)."""
    debug, release = (Path(templates).resolve() / name for name in TEMPLATES[preset])
    options = {"custom_template/debug": debug.as_posix(), "custom_template/release": release.as_posix()}
    if preset.startswith("Web"):
        options["html/custom_html_shell"] = (HERE / "web.html").as_posix()
    set_options(project, preset, options)


def unzip_addon(addon, project):
    """As users unzip it, keeping the executable bits that pet needs."""
    if sys.platform == "win32":
        zipfile.ZipFile(addon).extractall(project)
    else:
        subprocess.run(["unzip", "-q", str(Path(addon).resolve()), "-d", str(project)], check=True)


def build(godot, name, project):
    """Imports the project, as an editor opened on it does, and builds it. The
    import is not checked, as import_project() of tests/engine/run.py explains."""
    engine.import_project(godot, project)
    code, output = engine.run(godot, "-e", "--path", str(project), "--", "--petrichor-build")
    built = code == 0 and ", 0 with errors" in output
    engine.expect(f"{name}: edit", built, output)
    return built


def pet_check(godot, project):
    """pet from the unzipped addon, as the README runs it: from bash on Linux,
    zsh on macOS and cmd on Windows. Its exit code and what it printed."""
    command = {
        "win32": ["cmd", "/c", r"addons\petrichor\pet"],
        "linux": ["bash", "-c", 'addons/petrichor/pet "$@"', "pet"],
        "darwin": ["zsh", "-c", 'addons/petrichor/pet "$@"', "pet"],
    }[sys.platform]
    ran = subprocess.run([*command, "check", "--godot", str(Path(godot).resolve())], cwd=project, capture_output=True, timeout=engine.TIMEOUT)
    return ran.returncode, ran.stdout.decode("utf-8", "replace") + ran.stderr.decode("utf-8", "replace")


def check_tour(godot, addon, tmp, release):
    """Each script of a tour is a file of one project. A script followed by a
    ```text block gives the error of that block first, where the tour calls
    every script main.pet, also in the path that an error names its types by
    (spec §8.4), and any other script gives no error. The script
    after ON_SCENE is on the project's scene."""
    tours = [DOCS / "tour.zh.md"]
    english = DOCS / "tour.md"
    if release or english.exists():
        tours.append(english)
    for doc in tours:
        if not doc.is_file():
            sys.exit(f"Missing tour: {doc}")
    for doc in tours:
        project = tmp / doc.stem
        shutil.copytree(HERE / "tour", project)
        unzip_addon(addon, project)
        text = doc.read_text(encoding="utf-8")
        fences = list(re.finditer(r"^```(\w+)\n(.*?)^```$", text, flags=re.M | re.S))
        shown = {}
        for fence, following in zip(fences, [*fences[1:], None]):
            if fence[1] != "gdscript":
                continue
            name = SCENE_SCRIPT if text[: fence.start()].endswith(ON_SCENE) else f"s{len(shown) + 1:02}.pet"
            (project / name).write_text(fence[2], encoding="utf-8", newline="\n")
            has_error = following and following[1] == "text" and not text[fence.end() : following.start()].strip()
            shown[name] = [following[2].strip()] if has_error else []
        _, output = pet_check(godot, project)
        wrong = []
        if SCENE_SCRIPT not in shown:
            wrong.append(f"{doc.name}: no example was extracted as {SCENE_SCRIPT}. See grey/GREY-0003/README.md")
        for name, error in shown.items():
            errors = [line.replace(name, "main.pet") for line in output.splitlines() if re.match(rf"{re.escape(name)}:\d+:\d+: error: ", line)]
            if errors[:1] != error:
                wrong.append(f"{name}: the tour shows {error or 'no error'} and pet check printed {errors or 'none'}")
        engine.expect(f"tour: the scripts of {doc.name} check as it says", not wrong, "\n".join([*wrong, output]))


def check_project(godot, templates, addon, tmp):
    project = tmp / "project"
    shutil.copytree(HERE / "project", project)
    unzip_addon(addon, project)
    use_templates(project, templates, engine.HOST_PLATFORM)
    build(godot, "project", project)
    code, output = pet_check(godot, project)
    engine.expect("project: pet checks it", code == 0 and re.search(r"^petrichor check: \d+ script\(s\), .*, 0 with errors", output, flags=re.M), output)
    code, output = engine.run(godot, "--path", str(project))
    engine.expect_run("project: run in the editor's binary", code, output, [LINE])
    for kind in ("debug", "release"):
        exported = tmp / kind / EXPORTED
        exported.parent.mkdir()
        code, output = engine.run(godot, "--path", str(project), f"--export-{kind}", engine.HOST_PLATFORM, str(exported))
        if engine.expect_run(f"project: {kind} export", code, output):
            code, output = engine.run(str(tmp / kind / EXECUTABLE))
            engine.expect_run(f"project: {kind} export runs", code, output, [LINE])


def check_demo(godot, demo, tmp):
    """The demo's main scene runs for 2 s of game time. It may report what the
    FPS starter kit's original reports in a headless run that ends while
    sounds play, which tests/engine/run.py's fps group allows too."""
    zipfile.ZipFile(demo).extractall(tmp / "demo")
    project = next((tmp / "demo").glob("*/project.godot")).parent
    build(godot, "demo", project)
    code, output = engine.run(godot, "--path", str(project), "--fixed-fps", "60", "--quit-after", "120")
    errors = [line for line in output.splitlines() if "ERROR" in line and not re.match(r"ERROR: \d+ resources still in use at exit", line)]
    engine.expect("demo: run", code == 0 and not errors, output)


def check_targets(godot, templates, addon, tmp, presets):
    """The project's release export and the language tests' debug export on
    each preset's platform."""
    project = tmp / "project"
    shutil.copytree(HERE / "project", project)
    # The language tests in a copy of the test project, with the package in
    # place of the build and the acceptance project's presets.
    language = tmp / "language"
    shutil.copytree(engine.PROJECT, language, ignore=shutil.ignore_patterns(".godot", "bin", "petrichor.gdextension*", "editor_check_*"))
    engine.write_line_breaks(language)
    shutil.copy(project / "export_presets.cfg", language)
    settings = language / "project.godot"
    settings.write_text(re.sub(r"^run/main_scene=.*$", 'run/main_scene="res://language/language.tscn"', settings.read_text(encoding="utf-8"), flags=re.M), encoding="utf-8")
    engine.ENGINE = ".".join(subprocess.run([godot, "--version"], capture_output=True, text=True, timeout=engine.TIMEOUT).stdout.split(".")[:2])
    engine.for_engine(language)

    if "Android" in presets:
        sign_android(tmp)
    # What each run prints last.
    runs = ((project, "project", "release", [LINE], re.escape(LINE)), (language, "language", "debug", ["language: 0 failure(s)"], r"language: \d+ failure\(s\)"))
    for root, name, kind, lines, last in runs:
        unzip_addon(addon, root)
        # Android and iOS make the game's icons of the project's and take
        # textures compressed for mobile GPUs
        # (platform/android/export/export_plugin.cpp:1937-1941, 3148-3152,
        # platform/ios/export/export_plugin.cpp:282-292; ed1daf0). On the
        # emulator, Vulkan fails to present
        # (drivers/vulkan/rendering_device_driver_vulkan.cpp:3359), so the
        # games draw with OpenGL.
        shutil.copy(HERE / "icon.svg", root)
        settings = root / "project.godot"
        text = settings.read_text(encoding="utf-8").replace("[application]\n\n", '[application]\n\nconfig/icon="res://icon.svg"\n')
        settings.write_text(text + '\n[rendering]\n\ntextures/vram_compression/import_etc2_astc=true\nrenderer/rendering_method.android="gl_compatibility"\n', encoding="utf-8")
        for preset in presets:
            use_templates(root, templates, preset)
        if not build(godot, name, root):
            continue
        for preset in presets:
            exported = tmp / f"{name} {preset}" / ("game" + {"Android": ".apk", "iOS": ".ipa"}.get(preset, ".html"))
            exported.parent.mkdir()
            code, output = engine.run(godot, "--path", str(root), f"--export-{kind}", preset, str(exported))
            if not engine.expect_run(f"{name}: {kind} export to {preset}", code, output):
                continue
            if preset == "iOS":
                build_ios(name, kind, exported)
                continue
            code, output = play_android(exported, last, kind) if preset == "Android" else play_web(exported)
            # Before 4.8 a Web game with threads and without sound finishes at
            # exit the audio driver it did not start (servers/audio/
            # audio_server.cpp:1653-1655, platform/web/audio_driver_web.cpp:
            # 450-453; ed1daf0), which 4.8 skips (:458-462; 6b1d992). The
            # engine's error is allowed once there, not required: the game ran
            # as well without it.
            expected = engine.expected_errors(output, "language")
            unstarted = "Attempt of waiting to finish on a thread that was never started."
            if preset == "Web" and engine.older(engine.ENGINE, "4.8") and unstarted in output:
                expected.append(unstarted)
            if engine.expect_run(f"{name}: {kind} export runs on {preset}", code, output, lines, expected):
                # The engine and the game's last line, as the run's record.
                print("\n".join("        " + line.strip() for line in output.splitlines() if line.startswith(("Godot Engine v", "OpenGL API", "Build configuration")) or re.fullmatch(last, line.strip())), flush=True)


class IsolatedHandler(http.server.SimpleHTTPRequestHandler):
    """Serves a page cross-origin isolated, as the engine's own server does
    for threads (platform/web/serve.py:24-25; ed1daf0)."""

    def end_headers(self):
        self.send_header("Cross-Origin-Opener-Policy", "same-origin")
        self.send_header("Cross-Origin-Embedder-Policy", "require-corp")
        super().end_headers()

    def log_message(self, *args):
        pass


def play_web(exported):
    """Plays a Web export in headless Chromium until the engine exits, or a
    script of the page fails: the exit code, and what the page printed."""
    from playwright.sync_api import sync_playwright

    server = http.server.ThreadingHTTPServer(("127.0.0.1", 0), functools.partial(IsolatedHandler, directory=str(exported.parent)))
    threading.Thread(target=server.serve_forever, daemon=True).start()
    lines = []
    ended = []

    def printed(message):
        lines.append(message.text)
        if message.text.startswith("exit code: "):
            ended.append(int(message.text.split(": ")[1]))

    def failed(error):
        lines.append(f"ERROR: {error}")
        ended.append(-1)

    try:
        with sync_playwright() as playwright:
            # WebGL 2 without a GPU.
            browser = playwright.chromium.launch(args=["--enable-unsafe-swiftshader"])
            page = browser.new_page()
            page.on("console", printed)
            page.on("pageerror", failed)
            page.goto(f"http://127.0.0.1:{server.server_port}/{exported.name}")
            deadline = time.monotonic() + engine.TIMEOUT
            while not ended and time.monotonic() < deadline:
                page.wait_for_timeout(200)
            browser.close()
    finally:
        server.shutdown()
    return (ended[0], "\n".join(lines)) if ended else (-1, "\n".join(lines) + "\n(timed out)")


def adb(*args, check=True):
    ran = subprocess.run([shutil.which("adb") or str(Path(os.environ["ANDROID_HOME"], "platform-tools", "adb")), *args], capture_output=True, text=True, timeout=engine.TIMEOUT)
    if check and ran.returncode != 0:
        raise RuntimeError(f"adb {' '.join(args)}: {ran.stdout}{ran.stderr}")
    return ran.stdout


def sign_android(tmp):
    """A key for the run, which signs the debug and the release exports
    (platform/android/export/export_plugin.h:47-52; ed1daf0)."""
    keystore = tmp / "acceptance.keystore"
    keytool = shutil.which("keytool") or str(Path(os.environ["JAVA_HOME"], "bin", "keytool"))
    subprocess.run([keytool, "-genkeypair", "-keystore", str(keystore), "-storepass", "acceptance", "-alias", "acceptance", "-keypass", "acceptance", "-keyalg", "RSA", "-keysize", "2048", "-validity", "100", "-dname", "CN=acceptance"], check=True, capture_output=True)
    for kind in ("DEBUG", "RELEASE"):
        os.environ[f"GODOT_ANDROID_KEYSTORE_{kind}_PATH"] = str(keystore)
        os.environ[f"GODOT_ANDROID_KEYSTORE_{kind}_USER"] = "acceptance"
        os.environ[f"GODOT_ANDROID_KEYSTORE_{kind}_PASSWORD"] = "acceptance"


def play_android(exported, last, kind):
    """Runs the APK until the game's processes end or one crashes: 0 when the
    game printed its last line and ended without a crash. The game quits, and on
    Android that ends its process (platform/android/java_godot_lib_jni.cpp:
    137-143, 408-410, platform/android/java/lib/src/main/java/org/godotengine/
    godot/GodotActivity.kt:217-226, utils/ProcessPhoenix.java:108-112; 6b1d992)."""
    def logs():
        output = adb("logcat", "-d", "-v", "raw", "-s", "godot:V", "libc:F", "DEBUG:F")
        # The crashing process reports its crash with its pid (bionic's
        # debuggerd_handler.cpp); other processes of the device may crash
        # meanwhile.
        crashed = bool(pids) and re.search(rf"^Fatal signal .*, pid ({'|'.join(pids)}) \(", output, flags=re.M) is not None
        # logcat can lose whole groups of errors and their expected markers.
        # The debug APK writes user://logs/godot.log under getFilesDir()
        # (main/main.cpp:2313-2340, platform/android/java/lib/src/main/java/org/godotengine/godot/GodotIO.java:162-163, 6b1d992).
        if kind == "debug" and not crashed:
            output = adb("shell", "run-as", IDENTIFIER, "cat", "files/logs/godot.log", check=False)
        return crashed, output

    # The processes of the package, as the activity manager logs their start
    # (frameworks/base/services/core/java/com/android/server/am/ProcessList.java).
    def started():
        return re.findall(rf"^Start proc (\d+):{re.escape(IDENTIFIER)}/", adb("logcat", "-d", "-v", "raw", "-s", "ActivityManager:I"), flags=re.M)

    # Those of `pids` that live, as their /proc entries tell from the fork on
    # (the shell is in the group that /proc lets see every process: system/
    # core/init/first_stage_init.cpp, packages/modules/adb/daemon/main.cpp,
    # drop_privileges; android14-release). pidof can miss a process that has
    # just started: the zygote returns its pid to the activity manager before
    # the process takes the package's name, which pidof matches (frameworks/
    # base/core/java/com/android/internal/os/ZygoteConnection.java,
    # handleParentProc and handleChildProc; android14-release).
    def living(pids):
        return re.findall(r"^/proc/(\d+)\r?$", adb("shell", "ls", "-d", *(f"/proc/{pid}" for pid in pids), check=False), flags=re.M) if pids else []

    adb("uninstall", IDENTIFIER, check=False)
    adb("install", str(exported))
    adb("logcat", "-c")
    # Those logged before the launch whose process has ended are not the game's.
    earlier = started()
    gone = [pid for pid in earlier if pid not in living(earlier)]
    adb("shell", "monkey", "-p", IDENTIFIER, "-c", "android.intent.category.LAUNCHER", "1")
    launched = time.monotonic()
    deadline = launched + engine.TIMEOUT
    pids = []
    # What the device said each time it changed, printed with the verdict.
    seen = []

    def record():
        print(f"        Android processes that ended before the launch: {' '.join(gone) or '-'}; at seconds after it, the game's started / with a /proc entry / pidof: "
              + "; ".join(f"{at:.1f}: {' '.join(a) or '-'} / {' '.join(b) or '-'} / {' '.join(c) or '-'}" for at, a, b, c in seen), flush=True)

    while True:
        # The game runs while any of its processes lives.
        pids = [pid for pid in started() if pid not in gone]
        alive = living(pids)
        named = adb("shell", "pidof", IDENTIFIER, check=False).split()
        if not seen or seen[-1][1:] != (pids, alive, named):
            seen.append((time.monotonic() - launched, pids, alive, named))
        ended = bool(pids) and not alive
        crashed, output = logs()
        if crashed or ended:
            record()
            # The lines written as the game ended, and the rest of a crash's report.
            time.sleep(2)
            crashed, output = logs()
            return (0 if not crashed and re.search(rf"^{last}$", output, flags=re.M) else -1), output
        if time.monotonic() > deadline:
            record()
            return -1, output + ("\n(timed out)" if pids else "\n(timed out, with no start of the game's process logged)")
        time.sleep(1)


def build_ios(name, kind, exported):
    """The 4.8 simulator template pairs x86_64 Godot with arm64 AccessKit.
    The device libraries in that template are both arm64."""
    ran = subprocess.run(
        ["xcodebuild", "-project", str(exported.with_suffix(".xcodeproj")), "-scheme", exported.stem, "-destination", "generic/platform=iOS", "-configuration", "Debug", "-derivedDataPath", str(exported.parent / "derived"), "CODE_SIGNING_ALLOWED=NO", "build"],
        capture_output=True, text=True,
    )
    engine.expect(f"{name}: {kind} export builds for iOS devices", ran.returncode == 0 and "** BUILD SUCCEEDED **" in ran.stdout, ran.stdout[-20000:] + ran.stderr)


def main():
    parser = argparse.ArgumentParser(usage=__doc__)
    parser.add_argument("godot")
    parser.add_argument("templates", nargs="?")
    parser.add_argument("addon")
    parser.add_argument("demo", nargs="?")
    parser.add_argument("--target", action="append", default=[], choices=TARGETS)
    parser.add_argument("--tour", action="store_true")
    parser.add_argument("--release", action="store_true", help="require both editions of --tour")
    args = parser.parse_args()
    if args.release and not args.tour:
        parser.error("--release requires --tour")
    if not args.tour and args.templates is None:
        parser.error("the export templates directory is required")
    with tempfile.TemporaryDirectory() as tmp:
        if args.tour:
            check_tour(args.godot, args.addon, Path(tmp), args.release)
        elif args.target:
            check_targets(args.godot, args.templates, args.addon, Path(tmp), args.target)
        else:
            check_project(args.godot, args.templates, args.addon, Path(tmp))
            if args.demo:
                check_demo(args.godot, args.demo, Path(tmp))
    print(f"{len(engine.failures)} failure(s)")
    sys.exit(1 if engine.failures else 0)


if __name__ == "__main__":
    main()
