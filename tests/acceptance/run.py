"""The release's acceptance test: without a C++ toolchain, a project is
edited, checked with pet, exported and run on the host (architecture §5,
step 10), or exported and run on other platforms (§6.3).

Usage:
    python tests/acceptance/run.py <godot editor binary> <export templates directory> <addon zip> [<demo zip>]
    python tests/acceptance/run.py <godot editor binary> <export templates directory> <addon zip> --target <preset> [--target <preset>...]

The editor and the export templates are the official ones of a Godot version
that the addon is for, and for the demo, of the engine of its build. The
templates directory holds the templates of the platforms exported to, as the
official .tpz has them in templates/. The zips are those tools/package.py
writes. Each engine run has the limit PETRICHOR_TEST_TIMEOUT, in seconds, 60
by default.

A target is a preset of the project's export_presets.cfg for another
platform. There the project's release export runs, and a debug export of the
language tests (tests/engine/run.py's language group), the widest check of
the bytecode's layouts on 32-bit targets. A Web export is played in headless
Chromium (the Python package playwright), an Android one on the device that
adb reaches, signed with a key made for the run (keytool), and an iOS one is
built with xcodebuild and played on an iPhone simulator.
"""

import argparse
import functools
import http.server
import json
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
# The game's, as the Android and iOS presets name it.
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


def check_pet(godot, project):
    """pet from the unzipped addon, as the README runs it: from bash on Linux,
    zsh on macOS and cmd on Windows."""
    command = {
        "win32": ["cmd", "/c", r"addons\petrichor\pet"],
        "linux": ["bash", "-c", 'addons/petrichor/pet "$@"', "pet"],
        "darwin": ["zsh", "-c", 'addons/petrichor/pet "$@"', "pet"],
    }[sys.platform]
    ran = subprocess.run([*command, "check", "--godot", str(Path(godot).resolve())], cwd=project, capture_output=True, timeout=engine.TIMEOUT)
    output = ran.stdout.decode("utf-8", "replace") + ran.stderr.decode("utf-8", "replace")
    engine.expect("project: pet checks it", ran.returncode == 0 and re.search(r"^petrichor check: \d+ script\(s\), .*, 0 with errors", output, flags=re.M), output)


def check_project(godot, templates, addon, tmp):
    project = tmp / "project"
    shutil.copytree(HERE / "project", project)
    unzip_addon(addon, project)
    use_templates(project, templates, engine.HOST_PLATFORM)
    build(godot, "project", project)
    check_pet(godot, project)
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
    # place of the build and the acceptance project's presets. Android and
    # iOS take textures compressed for mobile GPUs
    # (platform/android/export/export_plugin.cpp:3148-3152; ed1daf0).
    language = tmp / "language"
    shutil.copytree(engine.PROJECT, language, ignore=shutil.ignore_patterns(".godot", "bin", "petrichor.gdextension*", "editor_check_*"))
    shutil.copy(project / "export_presets.cfg", language)
    settings = language / "project.godot"
    text = re.sub(r"^run/main_scene=.*$", 'run/main_scene="res://language/language.tscn"', settings.read_text(encoding="utf-8"), flags=re.M)
    settings.write_text(text + "\n[rendering]\n\ntextures/vram_compression/import_etc2_astc=true\n", encoding="utf-8")
    engine.ENGINE = ".".join(subprocess.run([godot, "--version"], capture_output=True, text=True, timeout=engine.TIMEOUT).stdout.split(".")[:2])
    engine.for_engine(language)

    if "Android" in presets:
        sign_android(tmp)
    # What each run prints last.
    runs = ((project, "project", "release", [LINE], re.escape(LINE)), (language, "language", "debug", ["language: 0 failure(s)"], r"language: \d+ failure\(s\)"))
    for root, name, kind, lines, last in runs:
        unzip_addon(addon, root)
        # Android and iOS make the game's icons of the project's
        # (platform/android/export/export_plugin.cpp:1937-1941,
        # platform/ios/export/export_plugin.cpp:282-292; ed1daf0).
        shutil.copy(HERE / "icon.svg", root)
        settings = root / "project.godot"
        settings.write_text(settings.read_text(encoding="utf-8").replace("[application]\n\n", '[application]\n\nconfig/icon="res://icon.svg"\n'), encoding="utf-8")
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
            play = {"Android": play_android, "iOS": play_ios}.get(preset)
            code, output = play(exported, last) if play else play_web(exported)
            # iOS logs errors as play_ios() says, so there only the language
            # tests compare them with those they expect. A Web game with
            # threads and without sound finishes at exit the audio driver it
            # did not start (servers/audio/audio_server.cpp:1653-1655,
            # platform/web/audio_driver_web.cpp:450-453; ed1daf0).
            expected = [] if preset == "iOS" else engine.expected_errors(output, "language")
            if preset == "Web":
                expected.append("Attempt of waiting to finish on a thread that was never started.")
            engine.expect_run(f"{name}: {kind} export runs on {preset}", code, output, lines, expected)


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


def play_android(exported, last):
    """Installs an APK on the device and starts it, until the game prints a
    line that matches `last` or crashes: what the engine logged (the tag
    godot), and a crash."""
    adb("uninstall", IDENTIFIER, check=False)
    adb("install", str(exported))
    adb("logcat", "-c")
    adb("shell", "monkey", "-p", IDENTIFIER, "-c", "android.intent.category.LAUNCHER", "1")
    deadline = time.monotonic() + engine.TIMEOUT
    while True:
        output = adb("logcat", "-d", "-v", "raw", "-s", "godot:V", "libc:F", "DEBUG:F")
        crashed = "Fatal signal" in output
        if crashed or re.search(rf"^{last}$", output, flags=re.M):
            # The engine's lines after the one waited for.
            time.sleep(2)
            return (-1 if crashed else 0), adb("logcat", "-d", "-v", "raw", "-s", "godot:V", "libc:F", "DEBUG:F")
        if time.monotonic() > deadline:
            return -1, output + "\n(timed out)"
        time.sleep(1)


def simctl(*args):
    return subprocess.run(["xcrun", "simctl", *args], capture_output=True, text=True, timeout=engine.TIMEOUT, check=True).stdout


def play_ios(exported, last):
    """Builds the Xcode project of an iOS export for the simulator, unsigned,
    and starts the game on an iPhone simulator, until it logs a line that
    matches `last`: what the engine logged. It logs to the unified log under
    the bundle's identifier, errors without the desktop's "ERROR: "
    (drivers/apple_embedded/os_apple_embedded.mm:154,
    drivers/apple/os_log_logger.cpp:68, 123; ed1daf0)."""
    derived = exported.parent / "derived"
    ran = subprocess.run(
        ["xcodebuild", "-project", str(exported.with_suffix(".xcodeproj")), "-scheme", exported.stem, "-sdk", "iphonesimulator", "-configuration", "Debug", "-derivedDataPath", str(derived), "CODE_SIGNING_ALLOWED=NO", "build"],
        capture_output=True, text=True,
    )
    if ran.returncode != 0 or "** BUILD SUCCEEDED **" not in ran.stdout:
        return -1, ran.stdout[-20000:] + ran.stderr
    devices = json.loads(simctl("list", "devices", "available", "--json"))["devices"]
    device = next(device["udid"] for runtime, listed in devices.items() if "iOS" in runtime for device in listed if device["name"].startswith("iPhone"))
    subprocess.run(["xcrun", "simctl", "boot", device], capture_output=True, timeout=engine.TIMEOUT)
    simctl("bootstatus", device, "-b")
    simctl("install", device, str(derived / "Build" / "Products" / "Debug-iphonesimulator" / f"{exported.stem}.app"))
    started = time.strftime("%Y-%m-%d %H:%M:%S")
    simctl("launch", device, IDENTIFIER)
    deadline = time.monotonic() + engine.TIMEOUT
    while True:
        logged = simctl("spawn", device, "log", "show", "--style", "json", "--start", started, "--predicate", f'subsystem == "{IDENTIFIER}"')
        output = "\n".join(entry["eventMessage"] for entry in json.loads(logged or "[]"))
        if re.search(rf"^{last}$", output, flags=re.M):
            simctl("terminate", device, IDENTIFIER)
            return 0, output
        if time.monotonic() > deadline:
            return -1, output + "\n(timed out)"
        time.sleep(2)


def main():
    parser = argparse.ArgumentParser(usage=__doc__)
    parser.add_argument("godot")
    parser.add_argument("templates")
    parser.add_argument("addon")
    parser.add_argument("demo", nargs="?")
    parser.add_argument("--target", action="append", default=[], choices=TARGETS)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        if args.target:
            check_targets(args.godot, args.templates, args.addon, Path(tmp), args.target)
        else:
            check_project(args.godot, args.templates, args.addon, Path(tmp))
            if args.demo:
                check_demo(args.godot, args.demo, Path(tmp))
    print(f"{len(engine.failures)} failure(s)")
    sys.exit(1 if engine.failures else 0)


if __name__ == "__main__":
    main()
