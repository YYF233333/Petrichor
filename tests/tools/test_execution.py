"""Whether the runners of Godot projects notice what an exit code of 0 leaves out.

    python tests/tools/test_execution.py
"""

import contextlib
import importlib.util
import io
import pathlib
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

ROOT = pathlib.Path(__file__).resolve().parents[2]
REFUSAL = 'res://later.pet does not run: res://later.pet:4:2: "await" can only stand in an async function.'
REFUSED = f"ERROR: {REFUSAL}\n   at: push_error (core/variant/variant_utility.cpp:1024)\n"
FAULTS = (
    REFUSED,
    "SCRIPT ERROR: Invalid call. Nonexistent function 'missing' in base 'Nil'.\n          at: _initialize (/home/user/petrichor/tests/editor/load.gd:5)\n",
    # tests/exec/run.py has the places in the engine.
    'WARNING: 1 RID of type "CanvasItem" was leaked.\n',
    "WARNING: 1 ObjectDB instance was leaked at exit (run with `--verbose` for details).\n",
    "ERROR: 1 RID allocations of type 'PN13RendererDummy14TextureStorage12DummyTextureE' were leaked at exit.\n",
    "ERROR: 21 resources still in use at exit (run with --verbose for details).\n",
)
# Lines that a script prints itself.
PRINTED = "res://door.pet does not run: locked\n2 resources still in use at exit\n"


def runner(folder):
    """tests/<folder>/run.py. Several folders have one, and no other test may get this one by its name."""
    with mock.patch.dict(sys.modules), mock.patch.object(sys, "path", [str(ROOT / "tests/exec"), *sys.path]):
        sys.modules.pop("run", None)
        spec = importlib.util.spec_from_file_location(folder + "_run", ROOT / "tests" / folder / "run.py")
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
    return module


GAMES, EDITOR = runner("exec"), runner("editor")


def play(said):
    return GAMES.play([sys.executable, "-c", "import sys; sys.stdout.write(sys.argv[1])", said], 60)


def load(said):
    """The load of a project whose one script gets loaded, whatever else the engine says."""
    def engine(command, stdout, **_):
        stdout.write(f"loaded res://player.pet\n{said}".encode())
        return subprocess.CompletedProcess(command, 0)

    with tempfile.TemporaryDirectory() as folder, mock.patch.object(subprocess, "run", engine):
        return EDITOR.load_programs("godot", pathlib.Path(folder, "game"), "game", [pathlib.Path("player.pet")])


class Execution(unittest.TestCase):
    def setUp(self):
        shown = contextlib.redirect_stdout(io.TextIOWrapper(io.BytesIO(), "utf-8"))
        shown.__enter__()
        self.addCleanup(shown.__exit__, None, None, None)

    def test_one_project(self):
        with mock.patch.object(EDITOR, "prepared", return_value=None) as prepared:
            code = EDITOR.main(["godot", "--build", "--project", "fps"])
        self.assertEqual([call.args[0] for call in prepared.call_args_list], ["fps"])
        self.assertNotEqual(code, 0)

    def test_faults(self):
        for fault in FAULTS:
            with self.subTest("load", fault=fault):
                self.assertFalse(load(fault))
            with self.subTest("play", fault=fault):
                self.assertNotEqual(play("0 failed\n" + fault), 0)

    def test_no_checks(self):
        self.assertNotEqual(play(""), 0)

    def test_no_fault(self):
        """divide.pet has its error on purpose, and count.pet can print once more after the result."""
        wanted = "SCRIPT ERROR: ProgramError: IntDivByZero\n   at: _process (res://pet/divide.pet:10)\n"
        self.assertTrue(load(PRINTED))
        self.assertEqual(play(wanted + PRINTED + "0 failed\n-1\n"), 0)

    def test_known_errors_of_a_project(self):
        font = "ERROR: Failed loading resource: res://art/pixel_rpg.ttf.\n   at: _load (core/io/resource_loader.cpp:317)\n"
        plugin = "SCRIPT ERROR: Parse Error: Not all code paths return a value.\n          at: GDScript::reload (res://breakout/addons/shaderV/uv/pixelate.gd:27)\n"
        ours = plugin.replace("addons/shaderV/uv", "scenes")
        for name, said, known in (("deck", font, True), ("fps", font, False), ("deck", font.replace("pixel_rpg.ttf", "card.pet"), False),
                                  ("ring", plugin, True), ("deck", plugin, False), ("ring", ours, False)):
            with self.subTest(name, said=said):
                self.assertEqual(EDITOR.faults(said, EDITOR.KNOWN.get(name, ())) == [], known)
        for name, known in EDITOR.KNOWN.items():
            for fault in FAULTS:
                with self.subTest(name, fault=fault):
                    self.assertEqual(len(EDITOR.faults(fault, known)), 1)
        self.assertEqual(len(EDITOR.faults(font * 2)), 2)

    def test_repeated_reports(self):
        self.assertEqual(EDITOR.differences(["same", "extra", "twice", "twice"], ["same", "same", "twice", "gone", "gone"]), (["gone"], ["extra", "twice"]))

    def test_play(self):
        """The milestones, the exit code and what the engine says each count."""
        right = "".join(f"PLAY {milestone}\n" for milestone in EDITOR.DRIVERS["fps"]["fps"])

        def played(said, code=0):
            def engine(command, stdout, **_):
                stdout.write(said.encode())
                return subprocess.CompletedProcess(command, code)

            with tempfile.TemporaryDirectory() as folder, mock.patch.object(subprocess, "run", engine):
                return EDITOR.play(["godot"], pathlib.Path(folder, "play-fps"), "fps", "fps")

        self.assertTrue(played(right))
        self.assertFalse(played(right, -11))
        for said in ("", right.partition("\n")[2], right + "FAIL not done after 1200 frames\n", *(right + fault for fault in FAULTS)):
            with self.subTest(said):
                self.assertFalse(played(said))

    def test_left_at_exit(self):
        """LEFT is a limit for each item. Less than that is told, and the totals count where the lists do not bear them out."""
        right = "".join(f"PLAY {milestone}\n" for milestone in EDITOR.DRIVERS["fps"]["fps"])

        def lists(items):
            some = [item for item, count in items.items() for _ in range(count)]
            objects = [f"Leaked instance: {kind}:92{n} - {more or 'Reference count: 1'}\n" for n, (kind, _, more) in enumerate(item.partition(" - ") for item in some if "://" not in item)]
            resources = [f"Resource still in use: {item.replace(' (Ogg', f'_a{n}x (Ogg')}\n" for n, item in enumerate(some) if "://" in item]
            return (f"WARNING: {len(objects)} ObjectDB instances were leaked at exit (run with `--verbose` for details).\n     at: cleanup (core/object/object.cpp:2609)\n{''.join(objects)}"
                    f"ERROR: {len(resources)} resources still in use at exit.\n   at: clear (core/io/resource.cpp:817)\n{''.join(resources)}")

        def played(said):
            def engine(command, stdout, **_):
                self.assertIn("--verbose", command)
                stdout.write((right + said).encode())
                return subprocess.CompletedProcess(command, 0)

            with tempfile.TemporaryDirectory() as folder, mock.patch.object(subprocess, "run", engine), contextlib.redirect_stdout(io.StringIO()) as shown:
                return EDITOR.play(["godot"], pathlib.Path(folder, "play-fps"), "fps", "fps"), shown.getvalue()

        known = {item: most for item, (_, most) in EDITOR.LEFT["fps"].items()}
        hint = "run `--play --project fps` alone"
        ok, shown = played(lists(known))
        self.assertTrue(ok)
        self.assertNotIn(hint, shown)
        ok, shown = played(lists({**known, "AudioStreamPlaybackOggVorbis": 11}))
        self.assertTrue(ok)
        self.assertIn("AudioStreamPlaybackOggVorbis. If another Godot", shown)
        self.assertIn(hint, played("")[1])
        for more in ({"OggPacketSequence": 7}, {"Node3D": 1}, {"Node - Node path: /root/a": 1}, {"res://sounds/new.ogg (AudioStreamOggVorbis)": 1}, {"res://sounds/land.ogg (AudioStreamOggVorbis)": 2}):
            with self.subTest(more):
                ok, shown = played(lists({**known, "OggPacketSequencePlayback": 1, **more}))
                self.assertFalse(ok)
                self.assertIn(next(iter(more)), shown)
        self.assertFalse(played(lists(known).replace("Leaked instance: OggPacketSequence:", "Leaked", 1))[0])
        self.assertFalse(played(lists(known) + "WARNING: 1 RID of type \"CanvasItem\" was leaked.\n")[0])

    def test_wanted_refusal(self):
        self.assertEqual(GAMES.amiss(REFUSED, REFUSAL), [])
        for said in ("", REFUSED * 2, REFUSED.replace("4:2", "5:2"), REFUSED.replace("later", "count"), *(REFUSED + fault for fault in FAULTS[1:])):
            with self.subTest(said):
                self.assertTrue(GAMES.amiss(said, REFUSAL))


if __name__ == "__main__":
    unittest.main()
