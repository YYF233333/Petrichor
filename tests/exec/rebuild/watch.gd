extends Node

# Plays the scene that the first argument after `--` names, and writes to the file that the
# second one names what its scripts print, report and hold, each with its frame. A third one can
# name a script whose `look` is called before that, and its answer is written too. It judges
# nothing and prints nothing (../rebuild.py).

const FRAMES := 11
# After this frame it writes 100 to each `hp` by its name.
const WRITE_AFTER := 10
const NAMES: Array[String] = ["hp", "parts", "share", "rounds", "halved", "quotient"]

class Seen:
	extends Logger
	var frame := 0
	var prints := []
	var errors := []

	func _log_message(message: String, error: bool) -> void:
		prints.append([frame, message, error])

	func _log_error(function: String, file: String, line: int, code: String, rationale: String, _editor_notify: bool, _error_type: int, _script_backtraces: Array[ScriptBacktrace]) -> void:
		errors.append([frame, rationale if rationale else code, function, file, line])

var seen := Seen.new()
var played: Node
var held := []
var looked: Variant


func _ready() -> void:
	# After the nodes that it watches, in every frame.
	process_priority = 1
	for path in OS.get_cmdline_user_args().slice(2):
		looked = load(path).look()
	OS.add_logger(seen)
	played = (load(OS.get_cmdline_user_args()[0]) as PackedScene).instantiate()
	add_child(played)
	seen.frame = 1


func _process(_delta: float) -> void:
	var values := {}
	for node in played.get_children():
		values[node.name] = {}
		for member in NAMES:
			var value: Variant = node.get(member)
			values[node.name][member] = [member in node, type_string(typeof(value)), value]
	held.append(values)
	if seen.frame == WRITE_AFTER:
		for node in played.get_children():
			node.set("hp", 100)
	if seen.frame == FRAMES:
		OS.remove_logger(seen)
		var out := FileAccess.open(OS.get_cmdline_user_args()[1], FileAccess.WRITE)
		out.store_string(JSON.stringify({"prints": seen.prints, "errors": seen.errors, "held": held, "looked": looked}))
		out.close()
		get_tree().quit()
	seen.frame += 1
