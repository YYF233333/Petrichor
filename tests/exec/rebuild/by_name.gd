extends RefCounted

# Uses burn.pet as a GDScript does that knows only names, and puts scripts on objects of other
# classes. It judges nothing (../rebuild.py).


class Heard:
	extends Logger
	var errors := []

	func _log_error(_function: String, file: String, line: int, code: String, rationale: String, _editor_notify: bool, _error_type: int, _script_backtraces: Array[ScriptBacktrace]) -> void:
		errors.append([rationale if rationale else code, file, line])


# `callv` gives null where there is nothing to call, and goes on (core/variant/callable.cpp:44-85; 6b1d992).
static func called(method: Variant, delta: float) -> Variant:
	return (method as Callable).callv([delta]) if method is Callable else null


static func look() -> Dictionary:
	var heard := Heard.new()
	OS.add_logger(heard)
	var script: Script = load("res://burn.pet")
	var unit := Node.new()
	unit.set_script(script)
	var found := ["hp", "advance", "accumulated", "take_damage"].filter(func(member: String) -> bool: return member in unit)
	unit.set("advance", 1)
	unit.set("hp", "full")
	var left: Variant = unit.get("hp")
	var advance: Variant = unit.get("advance")
	var states := []
	for delta: float in [0.25, 1.0, 0.25, 1.0, 0.5]:
		states.append([called(advance, delta), unit.get("hp")])
	# The same script comes back to the same object, as another binding.
	unit.set_script(null)
	unit.set_script(script)
	var again := [called(advance, 1.0), unit.get("hp")]
	unit.free()
	# An AnimationPlayer has an `advance` of its own, a Button a `_pressed` that the engine calls,
	# and a Panel neither. The `_process` of count.pet is that of every Node.
	var attached := []
	for pair: Array in [[AnimationPlayer.new(), "burn"], [Button.new(), "press"], [Panel.new(), "press"], [Button.new(), "count"]]:
		var on: Node = pair[0]
		on.set_script(load("res://%s.pet" % pair[1]))
		attached.append(on.get_script() != null)
		on.free()
	OS.remove_logger(heard)
	return {"found": found, "states": states, "left": left, "again": again, "attached": attached, "errors": heard.errors}
