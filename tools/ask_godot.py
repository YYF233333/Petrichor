import json
import os
import subprocess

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


def ask(godot, codes, work):
    (work / "project.godot").write_text("config_version=5\n", encoding="utf-8")
    (work / "run.gd").write_text(RUN, encoding="utf-8", newline="\n")
    (work / "questions.json").write_text(json.dumps(codes), encoding="utf-8")
    subprocess.run([godot, "--headless", "--path", str(work), "-s", "res://run.gd"], check=True, timeout=900,
                   stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, creationflags=BELOW_NORMAL)
    return json.loads((work / "answers.json").read_text(encoding="utf-8"))
