"""Asks Godot the questions that lean/Basis rests on.

    python tools/ask_godot.py GODOT [--accept]

Collects the question of each `asked` and `suppose` in lean/Basis, runs all of
them in one headless Godot, names the version that answered, and lists every
answer that differs from lean/Basis/godot-4.8.json. `--accept` writes the
answers there; the build then says which premise no longer holds. Without it
nothing is written, so another version can be asked to see what depends on it.

A question is a script. Its answer is `refused` if it does not compile,
`compiles` if it does and has no `f()`, `fails` if its `f()` stops with an
error, and otherwise what `f()` gives. Behind the answer stands what Godot
printed when it loaded the script, and then what it printed when `f()` ran, each
message with its line in the script. A premise has to say which message it
expects (`saying`), so a script that is refused for another reason than the one
it is about does not pass, and neither does one that runs into an error on its way.
"""

import concurrent.futures
import json
import os
import pathlib
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
ANSWERS = LEAN / "Basis" / "godot-4.8.json"
RUN = '''extends SceneTree
class Ear extends Logger:
	var heard := PackedStringArray()
	func _log_error(_function: String, _file: String, line: int, code: String, rationale: String, _editor: bool, type: int, traces: Array[ScriptBacktrace]) -> void:
		if type != Logger.ERROR_TYPE_SCRIPT:
			line = traces[0].get_frame_line(0) if traces and traces[0].get_frame_count() else 0
		heard.append("%d: %s" % [line, rationale if rationale else code])
func _process(_delta: float) -> bool:
	var ear := Ear.new()
	OS.add_logger(ear)
	var out := {}
	for code: String in JSON.parse_string(FileAccess.get_file_as_string("res://questions.json")):
		ear.heard.clear()
		var s := GDScript.new()
		s.source_code = code
		var answer := "refused"
		var loading := ""
		if s.reload() == OK:
			answer = "compiles"
			if code.contains("static func f()"):
				loading = " | ".join(ear.heard)
				ear.heard.clear()
				var got: Variant = s.call("f")
				answer = "fails" if got == null and ear.heard else str(got)
		var last := " | ".join(ear.heard)
		out[code] = [answer, loading, last] if code.contains("static func f()") and answer != "refused" else [answer, last, ""]
	OS.remove_logger(ear)
	var file := FileAccess.open("res://answers.json", FileAccess.WRITE)
	file.store_string(JSON.stringify({"engine": Engine.get_version_info().string, "answers": out}, "\\t", false))
	file.close()
	return true
'''
BELOW_NORMAL = 0x4000 if os.name == "nt" else 0


def questions(work):
    """The script of every question, once each."""
    subprocess.run(["lake", "build", "Basis.Form"], cwd=LEAN, check=True, stdout=subprocess.DEVNULL, creationflags=BELOW_NORMAL)

    def of(path):
        asked = work / f"{path.stem}.txt"
        subprocess.run(["lake", "env", "lean", str(path)], cwd=LEAN, env={**os.environ, "BASIS_ASK": str(asked)}, check=True, creationflags=BELOW_NORMAL)
        return asked.read_text(encoding="utf-8").splitlines()

    # Three at a time, since one takes some 0.6 GB.
    with concurrent.futures.ThreadPoolExecutor(3) as pool:
        asked = list(pool.map(of, sorted((LEAN / "Basis").glob("Engine*.lean"))))
    return list(dict.fromkeys(json.loads(line) for lines in asked for line in lines))


def ask(godot, codes, work):
    (work / "project.godot").write_text("config_version=5\n", encoding="utf-8")
    (work / "run.gd").write_text(RUN, encoding="utf-8", newline="\n")
    (work / "questions.json").write_text(json.dumps(codes), encoding="utf-8")
    subprocess.run([godot, "--headless", "--path", str(work), "-s", "res://run.gd"], check=True, timeout=900,
                   stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, creationflags=BELOW_NORMAL)
    return json.loads((work / "answers.json").read_text(encoding="utf-8"))


def main(arguments):
    if not arguments or arguments[1:] not in ([], ["--accept"]):
        print(__doc__)
        return 1
    with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as work:
        work = pathlib.Path(work)
        codes = questions(work)
        new = ask(arguments[0], codes, work)
    old = json.loads(ANSWERS.read_text(encoding="utf-8"))
    differ = {c: (old["answers"].get(c, ["not asked"])[0], a) for c, a in new["answers"].items() if old["answers"].get(c, [None])[0] != a[0]}
    gone = [c for c in old["answers"] if c not in new["answers"]]
    print(f"{new['engine']} answered {len(new['answers'])} questions; {len(differ)} differ from {old['engine'] or 'nothing'}, {len(gone)} are no longer asked")
    for code, (was, (now, *said)) in list(differ.items())[:200 if len(arguments) == 1 else 0]:
        print(f"\n{code.rstrip()}\n  was {was}, now {now}" + (f": {' | '.join(said)[:300]}" if any(said) else ""))
    if arguments[1:]:
        lines = [json.dumps(c, ensure_ascii=False) + ": " + json.dumps(a, ensure_ascii=False) for c, a in new["answers"].items()]
        text = '{"engine": ' + json.dumps(new["engine"]) + ', "answers": {\n' + ",\n".join(lines) + "\n}}\n"
        ANSWERS.write_text(text, encoding="utf-8", newline="\n")
        return 0
    return bool(differ)


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    sys.exit(main(sys.argv[1:]))
