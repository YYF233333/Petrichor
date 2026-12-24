extends SceneTree

# The errors that the engine reports while it is added as a logger.
class Errors:
	extends Logger
	var codes := PackedStringArray()
	var places := []

	func _log_error(function: String, file: String, line: int, code: String, _rationale: String, _editor_notify: bool, _error_type: int, _script_backtraces: Array[ScriptBacktrace]) -> void:
		codes.append(code)
		places.append([code, function, file, line])

var failures := 0

func check(ok: bool, what: String) -> void:
	if ok:
		print("ok   ", what)
	else:
		failures += 1
		printerr("FAIL ", what)
