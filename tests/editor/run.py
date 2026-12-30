"""Runs a project in Godot's editor.

    python tests/editor/run.py [godot]

runs tests/editor/project (the script editor) and tests/editor/inspector
(including reading the saved files in a game). Exits with 1 if a check failed.

    python tests/editor/run.py [godot] --build [--project deck|fps|ring]

Build the three converted games, or the one of --project, with their original resources
through the project compiler. Load every script that got a program, including those outside
the startup scene. Keep both logs in build/editor-projects. This does not exercise gameplay
or establish whether the compiler was right to refuse a script. The Ring game keeps its four PET autoloads
and omits the third-party dialogue plugin.

    python tests/editor/run.py [godot] --play [--project deck|fps|ring] [--linux-template debug|release FILE]

Build the games in the same way, and play each through the drivers in tests/editor/play: a run of
the deck game up to its second turn and its saved game in a process of its own, weapons and shots
in the FPS kit, and a served ball in Ring. Each driver has to pass its milestones in order and end
the game with 0. A game has a folder for its user data of its own. With --linux-template the whole
games are exported with that template of the engine and the library that `scons library
target=template_<debug|release>` makes, and the exported programs are played.

    python tests/editor/run.py [godot] --reports

has the editor report on the projects of tests/front/real, and holds that to what the compiler
tests report there. Both read the converted projects prepared by tests/compiler/real_projects.py.
The editor also reads every scene of theirs, and of a project of random scenes, by itself and
from the engine (src/adapter/editor/scene_compare.h), and no node or connection may differ.

In each of these runs, an error of the engine or of a script and what is left at exit are
failures, but for the errors in KNOWN. The games are played with --verbose, under which the
engine lists what is left, and LEFT has what may be.

Each project is copied to build/editor-projects with the libraries that `scons library
target=editor` built, and the editor runs headless. It has the priority of whoever starts this:
below that of a full machine's other programs, Windows gives it next to no time.
"""

import argparse
import collections
import os
import pathlib
import re
import shutil
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(ROOT, "tests", "compiler"))
from real_projects import REAL, prepare
sys.path.insert(0, os.path.join(ROOT, "tests", "exec"))
from artifact import read_artifact
from project_jobs import GODOT, projects, without_console
from run import amiss

PLUGIN = 'enabled=PackedStringArray("res://addons/checks/plugin.cfg")'
GAMES = [name for name, original in REAL.items() if original]

ERRORS = re.compile(r"^(?:SCRIPT |USER )?ERROR: .*(?:\n\s+at: .*)?", re.M)
# The assets of a new copy are not imported as the engine loads the theme and the scenes, and some
# are missing in the original. A .pet file has no part in either.
ASSETS = r"^(?!.*\.petk?\b).* at: \w+ \((?:core/io/resource_(?:loader|format_binary)|core/core_bind|scene/resources/resource_format_text|scene/theme/theme_db)\.cpp:\d+\)$"
# What the engine says of each project by itself, from the runs with Godot 4.8 (6b1d992) on Linux.
KNOWN = {
    # The dummy renderer has no picture for the thumbnail of a saved scene.
    "checks": [r'^ERROR: Parameter "t" is null\. at: texture_2d_get \(\S*rendering/dummy/'],
    "inspector": [r'^ERROR: Parameter "t" is null\. at: texture_2d_get \(\S*rendering/dummy/',
                  r"^ERROR: Unable to convert array index 1 from 'int' to 'String'\.",
                  r"^ERROR: Cannot assign contents of 'Array\[int\]' to 'Array\[String\]'\.",
                  r'^ERROR: Unable to convert value at key "a" from "String" to "int"\.'],
    "deck": [ASSETS],
    # Godot 4.8 refuses the scripts of the shader plugin, so its example shaders lack their nodes.
    "ring": [ASSETS, r" at: GDScript::reload \(res://breakout/addons/shaderV/", r'^ERROR: Failed to load script "res://breakout/addons/shaderV/',
             r" at: connect_nodes_forced \(modules/visual_shader/", r" at: _dump_node_code \(servers/rendering/shader_compiler\.cpp:"],
    # Its scripts in GDScript are not in this repository.
    "project": [ASSETS, r"^ERROR: Attempt to open script 'res://\S+\.gd' resulted in error 'File not found'\."],
    # random_scenes.py binds arguments that these methods do not take.
    "random": [r"^ERROR: Error calling from signal 'ready' to callable: '\w+::(?:queue_free|get_index)': Method expected "],
}

SCENES = {"deck": "res://scenes/ui/main_menu.tscn", "fps": "res://scenes/main.tscn", "ring": "res://breakout/scenes/breakout/breakout.tscn"}
# The drivers of each game with their milestones. One with the same user data goes on with the game of the one before.
DRIVERS = {
    "deck": {"deck": ["run started", "deck shown in its order", "battle entered", "hand dealt", "card paid and resolved", "next turn"],
             "deck_loadsave": ["save found", "battle restored"]},
    "fps": {"fps": ["weapon 1 in hand", "weapon 0 in hand", "shot 0 hit", "shot 1 hit"]},
    "ring": {"ring": ["autoloads ready", "ball in flight", "ball served", "level goes on"]},
}
# Known upstream game behaviors during headless gameplay (not exempted in --build or --reports).
PLAY_KNOWN = {
    "deck": (ASSETS, r"^ERROR: Parent node is busy adding/removing children, `remove_child\(\)` can't be called at this time\."),
}
# What the engine lists at exit under --verbose, behind how many there are (core/object/object.cpp:2609-2635, core/io/resource.cpp:817-819; 6b1d992).
LISTED = (
    (re.compile(r"^WARNING: (\d+) ObjectDB instances? (?:was|were) leaked at exit .*", re.M), re.compile(r"^Leaked instance: (\w+):\d+(?: - Reference count: \d+)?(.*)", re.M)),
    (re.compile(r"^ERROR: (\d+) resources still in use at exit\.$", re.M), re.compile(r"^Resource still in use: (.*?)(?:_\w+)?( \(\w+\))$", re.M)),
)


def ogg(times, folder, *names):
    return {item: times for name in names for item in (f"{folder}/{name}.ogg (AudioStreamOggVorbis)", f"{folder}/{name}.ogg::OggPacketSequence (OggPacketSequence)")}


# For each driver what may be left: how often at least when the game runs alone, and how often at most.
# These are sounds that still play as the engine ends: each file once, a stream for each file, and what
# plays them for each AudioStreamPlayer of the game (8 and 13). From 56 runs of the deck game and 12 of
# the FPS kit with Godot 4.8 on Linux, and 3 of the latter on Windows, which lack land.ogg.
MUSIC = dict.fromkeys(("AudioStreamMP3", "AudioStreamPlaybackMP3", "res://art/8_bit_iced_village_lofi.mp3 (AudioStreamMP3)"), (1, 1))
LEFT = {
    "deck": {**MUSIC, **ogg((0, 1), "res://art", "axe", "block", "enemy_attack", "enemy_block", "slash"),
             "AudioStreamOggVorbis": (1, 5), "OggPacketSequence": (1, 5), "AudioStreamPlaybackOggVorbis": (1, 8), "OggPacketSequencePlayback": (1, 8)},
    "deck_loadsave": MUSIC,
    "fps": {**ogg((1, 1), "res://sounds", "blaster", "enemy_destroy", "enemy_hurt", "walking", "weapon_change"), **ogg((0, 1), "res://sounds", "land"),
            "AudioStreamOggVorbis": (5, 6), "OggPacketSequence": (5, 6), "AudioStreamPlaybackOggVorbis": (12, 13), "OggPacketSequencePlayback": (12, 13)},
}


def copy_to(name, folder):
    """The folder of a new copy of a project."""
    project = os.path.join(ROOT, "build", "editor-projects", name)
    shutil.rmtree(project, ignore_errors=True)
    shutil.copytree(folder, project)
    return project


def install(project):
    libraries = os.path.join(ROOT, "tests", "exec", "project")
    shutil.copy(os.path.join(libraries, "petrichor.gdextension"), project)
    shutil.copytree(os.path.join(libraries, "bin"), os.path.join(project, "bin"))
    # The engine loads at startup the extensions that this file lists
    # (core/register_core_types.cpp:404, core/extension/gdextension_manager.cpp:329-341;
    # 6b1d992), as the editor writes it when it finds them.
    os.makedirs(os.path.join(project, ".godot"))
    with open(os.path.join(project, ".godot", "extension_list.cfg"), "w", encoding="utf-8", newline="\n") as out:
        out.write("res://petrichor.gdextension\n")


def engine(command, log, **options):
    """How the engine ends, and what it says, which stays in `log`."""
    with log.open("wb") as out:
        try:
            code = subprocess.run(command, stdout=out, stderr=subprocess.STDOUT, timeout=600, **options).returncode
        except subprocess.TimeoutExpired:
            code = "timeout"
    return code, log.read_text(encoding="utf-8", errors="replace")


def faults(said, known=()):
    """What is amiss (tests/exec/run.py) and every other error, but for the `known` ones."""
    found = amiss(said)
    errors = [" ".join(text.split()) for text in ERRORS.findall(said)]
    found += [text for text in errors if not any(text.startswith(other) or other.startswith(text) for other in found)]
    return [text for text in found if not any(re.search(pattern, text) for pattern in known)]


def run(godot, name, project, argument):
    """The exit code of the editor, and whether it says anything amiss."""
    checks = os.path.join(ROOT, "tests", "editor", "project", "addons", "checks")
    if not os.path.exists(os.path.join(project, "addons", "checks")):
        shutil.copytree(checks, os.path.join(project, "addons", "checks"))
        with open(os.path.join(project, "project.godot"), "a", encoding="utf-8", newline="\n") as settings:
            settings.write(f"\n[editor_plugins]\n\n{PLUGIN}\n")
    install(project)
    log = pathlib.Path(f"{project}.log")
    code, said = engine([godot, "--headless", "--editor", "--path", project, "--", argument], log)
    sys.stdout.flush()
    sys.stdout.buffer.write(log.read_bytes())
    sys.stdout.buffer.flush()
    wrong = faults(said, KNOWN.get(name, ()))
    for text in wrong:
        print(f"{name}: amiss: {text}")
    return code, not wrong


def same_scenes(name, project):
    with open(os.path.join(project, "scenes.txt"), encoding="utf-8") as file:
        *lines, count = file.read().splitlines()
    nodes = [line for line in lines if ": node: " in line]
    for line in nodes:
        print(f"{name}: {line}")
    print(f"{name}: {count}")
    return not nodes


def load_programs(godot, root, name, programs):
    driver = pathlib.Path(__file__).with_name("load.gd").resolve()
    paths = ["res://" + path.as_posix() for path in programs]
    log = root.with_suffix(".load.log")
    code, said = engine([godot, "--headless", "--path", root, "--log-file", root / ".godot/load.log", "--script", driver.as_posix(), "--", *paths], log)
    loaded = [line.removeprefix("loaded ") for line in said.splitlines() if line.startswith("loaded ")]
    wrong = faults(said)
    for text in wrong:
        print(f"{name}: load: {text}")
    for path in sorted(set(paths) - set(loaded)):
        print(f"{name}: did not load {path}")
    print(f"{name}: load: exit {code}, loaded {len(loaded)}/{len(paths)}, {len(wrong)} diagnostics, log {log}", flush=True)
    return code == 0 and loaded == paths and not wrong


def prepared(name, prefix=""):
    try:
        return prepare(name, "editor-projects", prefix)
    except (OSError, ValueError) as problem:
        print(f"{name}: {problem}", flush=True)
        return None


def build(godot, name, prefix):
    """The folder of a new copy, the scripts that have a program, and whether that is all of them. No folder without the original."""
    root = prepared(name, prefix)
    if not root:
        return None, [], False
    install(root)
    scripts = sorted(p.relative_to(root) for p in root.rglob("*.pet"))
    log = root.with_suffix(".log")
    code, said = engine([godot, "--headless", "--build-solutions", "--quit", "--path", root], log)
    counts = collections.Counter()
    programs = []
    for path in scripts:
        state = read_artifact(root, path.with_suffix(".petk")).state
        counts[state] += 1
        if state == "done":
            programs.append(path)
        print(f"{name}/{path.as_posix()}: {state}")
    wrong = faults(said, KNOWN.get(name, ()))
    for text in wrong:
        print(f"{name}: build: {text}")
    print(f"{name}: build: exit {code}, {len(scripts)} scripts, {dict(counts)}, {len(wrong)} diagnostics, log {log}", flush=True)
    return root, programs, code == 0 and bool(scripts) and programs == scripts and not wrong


def announce(names):
    print(f"projects: {', '.join(names)}; not run: {', '.join(name for name in GAMES if name not in names) or 'none'}", flush=True)


def builds(godot, names):
    announce(names)
    failed = False
    for name in names:
        root, programs, right = build(godot, name, "build-")
        if programs:
            right &= load_programs(godot, root, name, programs)
        failed |= not right
    return int(failed)


def stage(root, name):
    """Puts the drivers into a built copy, which then begins with the scene that they want."""
    shutil.copytree(pathlib.Path(__file__).with_name("play"), root / "play")
    settings = root / "project.godot"
    text = settings.read_text(encoding="utf-8")
    for line, instead in ((r"^run/main_scene=.*$", f'run/main_scene="{SCENES[name]}"'), (r"^\[autoload\]$", '[autoload]\n\nPlay="*res://play/play.gd"')):
        text, count = re.subn(line, instead, text, flags=re.M)
        if count != 1:
            raise ValueError(f"{settings}: {line} fits {count} lines")
    settings.write_text(text, encoding="utf-8", newline="\n")


def exported(godot, root, name, template):
    """The program of the whole game, or None if there is none."""
    tier, source = template
    away = root.with_name(f"{root.name}-{tier}")
    shutil.rmtree(away, ignore_errors=True)
    away.mkdir()
    program = away / "game.x86_64"
    (root / "export_presets.cfg").write_text(
        '[preset.0]\n\nname="Game"\nplatform="Linux"\nrunnable=true\nexport_filter="all_resources"\ninclude_filter=""\nexclude_filter=""\nexport_path=""\n\n'
        f'[preset.0.options]\n\nbinary_format/embed_pck=false\nbinary_format/architecture="x86_64"\ncustom_template/{tier}="{source}"\n', encoding="utf-8", newline="\n")
    code, said = engine([godot, "--headless", "--path", root, f"--export-{tier}", "Game", program], root.with_suffix(".export.log"))
    libraries = sorted(path.name for path in away.glob("libpetrichor.*.so"))
    wrong = faults(said, KNOWN.get(name, ()))
    if libraries != [f"libpetrichor.linux.template_{tier}.x86_64.so"]:
        wrong.append(f"the game has the libraries {libraries}, not the one of `scons library target=template_{tier}` alone")
    for text in wrong:
        print(f"{name}: export: {text}")
    print(f"{name}: export: exit {code}, {len(wrong)} diagnostics, log {root.with_suffix('.export.log')}", flush=True)
    return program if code == 0 and not wrong and program.is_file() else None


def left(said):
    """What the engine lists at exit, and what it says but for the totals that these lists bear out."""
    found = collections.Counter()
    for total, item in LISTED:
        items = ["".join(parts) for parts in item.findall(said)]
        if total.findall(said) == [str(len(items))]:
            found.update(items)
            said = total.sub("", said)
    return found, said


def play(command, root, name, driver, known=(), **options):
    user = root.with_suffix(".user")
    env = {**os.environ, **dict.fromkeys(("XDG_DATA_HOME", "XDG_CONFIG_HOME", "XDG_CACHE_HOME", "APPDATA", "LOCALAPPDATA"), str(user))}
    log = root.with_suffix(f".{driver}.log")
    # The driver ends the game before that, unless it does not run at all.
    code, said = engine([*command, "--verbose", "--fixed-fps", "60", "--quit-after", "1500", "--", driver], log, env=env, **options)
    passed = [line.removeprefix("PLAY ") for line in said.splitlines() if line.startswith("PLAY ")]
    found, said = left(said)
    allowed = collections.defaultdict(lambda: (0, 0), LEFT.get(driver, {}))
    wrong = [line for line in said.splitlines() if line.startswith("FAIL ")] + faults(said, known)
    wrong += [f"left at exit {count} times, not at most {allowed[item][1]}: {item}" for item, count in found.items() if count > allowed[item][1]]
    if fewer := [item for item, (least, _) in allowed.items() if found[item] < least]:
        print(f"{name}: play {driver}: less is left at exit than LEFT has: {', '.join(fewer)}. If another Godot ran at the same time, run `--play --project {name}` alone.")
    if passed != DRIVERS[name][driver]:
        wrong.append(f"passed {passed}, not {DRIVERS[name][driver]}")
    for text in wrong:
        print(f"{name}: play {driver}: {text}")
    print(f"{name}: play {driver}: exit {code}, {len(passed)} milestones, {len(wrong)} diagnostics, log {log}", flush=True)
    return code == 0 and not wrong


def plays(godot, names, template=None):
    announce(names)
    failed = False
    for name in names:
        root, _, right = build(godot, name, "play-")
        if root:
            shutil.rmtree(root.with_suffix(".user"), ignore_errors=True)
            root.with_suffix(".user").mkdir()
            stage(root, name)
            program = exported(godot, root, name, template) if template else godot
            command, options = ([program, "--headless"], {"cwd": program.parent}) if template and program else ([godot, "--headless", "--path", root], {})
            known = PLAY_KNOWN.get(name, ())
            right &= bool(program) and all([play(command, root, name, driver, known=known, **options) for driver in DRIVERS[name]])
        failed |= not right
    return int(failed)


def differences(found, expected):
    """The lines that only the tests have, and those that only the editor has, each as often as it has it more often.

    The editor writes equal lines once (EditorProject::check_all), so it lacks a line only if it never has it."""
    here = collections.Counter(found)
    missing, extra = collections.Counter(set(expected)) - here, here - collections.Counter(expected)
    return sorted(missing.elements()), sorted(extra.elements())


def report(godot, name):
    sys.stdout.flush()
    if name == "random":
        scenes = os.path.join(ROOT, "build", "editor-projects", name)
        shutil.rmtree(scenes, ignore_errors=True)
        subprocess.run([sys.executable, os.path.join(ROOT, "tests", "compiler", "front", "random_scenes.py"), scenes, "1", "40"], check=True)
        code, right = run(godot, name, scenes, "--reports")
        print(f"{name}: exit {code}", flush=True)
        return same_scenes(name, scenes) and code == 0 and right

    project = prepared(name)
    if not project:
        return False
    code, right = run(godot, name, project, "--reports")
    with open(os.path.join(ROOT, "tests", "front", "real", name + ".txt"), encoding="utf-8") as file:
        expected = file.read().splitlines()[1:]
    with open(os.path.join(project, "reports.txt"), encoding="utf-8") as file:
        found = file.read().splitlines()
    missing, extra = differences(found, expected)
    for line in missing:
        print(f"{name}: only in the tests: {line}")
    for line in extra:
        print(f"{name}: only in the editor: {line}")
    print(f"{name}: exit {code}, {len(found)} lines of reports")
    return same_scenes(name, project) and code == 0 and right and not missing and not extra


def reports(godot):
    right = projects(__file__, godot, [*REAL, "random"], report)
    return int(not all(right.values()))


def inspector(godot):
    root = pathlib.Path(copy_to("inspector", pathlib.Path(__file__).with_name("inspector")))
    shutil.copyfile(root / "base.gd", root / "base.pet")
    # The same declarations as the GDScript control, repeated as fields in the same order.
    source = (root / "values.gd").read_text().replace("base.gd", "base.pet")
    source = source.replace("tex: Texture2D", "tex: Texture2D? = None").replace("opt: Variant", "opt: int?")
    fields = source[source.index("@export"):].replace("@export ", "\t").replace("plain: Vector3\n", "plain: Vector3 = Vector3()\n")
    fields = fields.replace("empty: Array[String]\n", "empty: Array[String] = []\n")
    extra = root / "extra.pet"
    (root / "values.pet").write_text("class_name InspectorValues\n" + source + "\nstruct Row:\n" + fields +
                                     "\n@export var row: Row\n\n" + extra.read_text(), encoding="utf-8")
    extra.unlink()
    with (root / "values.gd").open("a", encoding="utf-8") as control:
        control.write("""
@export var hp: int = roll()
@export var title: String = str(roll())
@export var maybe: Variant = roll()

static func roll() -> int:
	return 17
""")
    code, right = run(godot, "inspector", root, "--inspector")
    logged = root.with_suffix(".log").read_text(encoding="utf-8", errors="replace")
    if code or not right or "ran pet " in logged or "0 failures" not in logged.splitlines():
        return False
    for stage, args in [("compile", ["--build-solutions", "--quit"]), ("game", ["--script", "game.gd"])]:
        code, said = engine([godot, "--headless", "--path", root, *args], root.with_suffix("." + stage + ".log"))
        print(said, flush=True)
        if code or faults(said):
            return False
    return "game read back edits and ran defaults: true" in said


def main(argv):
    options = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter, allow_abbrev=False)
    options.add_argument("godot", nargs="?", default=GODOT)
    entry = options.add_mutually_exclusive_group()
    entry.add_argument("--build", action="store_true")
    entry.add_argument("--play", action="store_true")
    entry.add_argument("--reports", action="store_true")
    entry.add_argument("--job", choices=[*REAL, "random"], help=argparse.SUPPRESS)
    options.add_argument("--project", choices=GAMES, action="append")
    options.add_argument("--linux-template", nargs=2, metavar=("debug|release", "FILE"))
    given = options.parse_args(argv)
    given.godot = without_console(given.godot)
    if given.project and not (given.build or given.play):
        options.error("--project goes with --build or --play")
    if given.project and len(given.project) > 1:
        options.error("--project takes one project. All of them run without it")
    template = None
    if given.linux_template:
        tier, source = given.linux_template
        if not given.play or sys.platform != "linux":
            options.error("--linux-template goes with --play, on Linux")
        if tier not in ("debug", "release") or not os.path.isfile(source):
            options.error("--linux-template takes debug or release and the file of that template")
        template = tier, os.path.abspath(source)
    if given.job:
        return int(not report(given.godot, given.job))
    if given.build:
        return builds(given.godot, given.project or GAMES)
    if given.play:
        return plays(given.godot, given.project or GAMES, template)
    if given.reports:
        return reports(given.godot)
    code, right = run(given.godot, "checks", copy_to("checks", os.path.join(ROOT, "tests", "editor", "project")), "--checks")
    return int(not inspector(given.godot) or code != 0 or not right)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
