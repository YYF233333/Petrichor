extends SceneTree

# The host of the cases (../steps.py). Takes the steps of each case in cases.gd and
# writes what is seen into seen.txt, a line of JSON for each case, with one before it
# that says which begins: a case can end the whole program.

const Cases := preload("res://cases.gd")

# All that a step prints or reports, in its order.
class Seen extends Logger:
	var now := []

	func _log_message(message: String, error: bool) -> void:
		now.append(["to stderr" if error else "print", message])

	func _log_error(_function: String, _file: String, _line: int, code: String, rationale: String, _editor: bool, _type: int, _traces: Array[ScriptBacktrace]) -> void:
		now.append(["error", rationale if rationale else code])

	func take() -> Array:
		var before := now
		now = []
		return before

var seen := Seen.new()
var out := FileAccess.open("res://seen.txt", FileAccess.WRITE)
var all: Array = Cases.all()
var admitted := {} # A program's path -> why it is not admitted, or "".

var case: Array = []
var step := -1
var object: Object
var steps := []
var objects := 0
var orphans := 0
var pause := 2

func _initialize() -> void:
	OS.add_logger(seen)

# One frame is from here to here. A case begins some frames after the one before it, so
# that what that one left to a later frame does not count.
func _process(_delta: float) -> bool:
	if pause > 0:
		pause -= 1
		return false
	if case.is_empty():
		if all.is_empty():
			out.close()
			return true
		case = all.pop_front()
		say({"begin": case[0]})
		seen.take()
		if not begin():
			case = []
		return false
	if step >= 0:
		steps.append(seen.take())
	step += 1
	while step < case[2].size() and case[2][step][0] == "call":
		object.callv(case[2][step][1], case[2][step][2])
		steps.append(seen.take())
		step += 1
	if step < case[2].size():
		return false
	end()
	return false

func say(line: Dictionary) -> void:
	out.store_line(JSON.stringify(line))
	out.flush()

func begin() -> bool:
	var path: String = case[1]
	if path not in admitted:
		var bytes: PackedByteArray = PetExecTest.admit_core_e(FileAccess.get_file_as_bytes(path + ".e"))
		admitted[path] = "" if bytes else str(seen.take())
		if bytes:
			var file := FileAccess.open(path + ".petk", FileAccess.WRITE)
			file.store_buffer(bytes)
			file.close()
	if admitted[path]:
		say({"case": case[0], "not admitted": admitted[path]})
		return false
	objects = int(Performance.get_monitor(Performance.OBJECT_COUNT))
	orphans = int(Performance.get_monitor(Performance.OBJECT_ORPHAN_NODE_COUNT))
	seen.take()
	# Each case has classes of its own, which nothing has initialized.
	var script := ResourceLoader.load(path + ".petk", "", ResourceLoader.CACHE_MODE_IGNORE) as Script
	var why := seen.take()
	if script == null or not script.can_instantiate():
		say({"case": case[0], "not loaded": str(why)})
		return false
	object = ClassDB.instantiate(script.get_instance_base_type())
	object.set_script(script)
	steps = [seen.take()]
	step = -1
	return true

func end() -> void:
	if object is RefCounted:
		object = null
	elif is_instance_valid(object):
		object.free()
	object = null
	seen.take()
	var nodes := int(Performance.get_monitor(Performance.OBJECT_ORPHAN_NODE_COUNT)) - orphans
	say({"case": case[0], "steps": steps, "left": int(Performance.get_monitor(Performance.OBJECT_COUNT)) - objects - nodes, "nodes": nodes})
	case = []
	pause = 2
