extends SceneTree

# The host of the cases (../steps.py). Takes the steps of each case that the script in the first
# argument lists. Writes what is seen into the file in the second, a line of JSON for each case,
# with one before it that says which begins: a case can end the whole program. Then the third goes
# to stdout and to stderr. What comes behind it was still held when Godot began to end.

# All that a step prints or reports, in its order.
class Seen extends Logger:
	var now := []

	func _log_message(message: String, error: bool) -> void:
		now.append(["to stderr" if error else "print", message])

	func _log_error(_function: String, file: String, line: int, code: String, rationale: String, _editor: bool, _type: int, _traces: Array[ScriptBacktrace]) -> void:
		now.append(["error", rationale if rationale else code, file, line])

	func take() -> Array:
		var before := now
		now = []
		return before

var arguments := OS.get_cmdline_user_args()
var seen := Seen.new()
var out := FileAccess.open(arguments[1], FileAccess.WRITE)
var all: Array = load(arguments[0]).all()
var case: Array = []
var step := -1
var object: Object
var alone := false
var steps := []
var objects := 0
var orphans := 0
var layers := 0
var pause := 2
var released := false

func _initialize() -> void:
	OS.add_logger(seen)

# One frame is from here to here.
func _process(_delta: float) -> bool:
	if pause > 0:
		pause -= 1
		return false
	if released:
		count()
	if case.is_empty():
		if all.is_empty():
			out.close()
			print(arguments[2])
			printerr(arguments[2])
			OS.remove_logger(seen)
			return true
		case = all.pop_front()
		say({"begin": case[0]})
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

func monitor(what: Performance.Monitor) -> int:
	return int(Performance.get_monitor(what))

func begin() -> bool:
	var path: String = case[1]
	alone = path.ends_with("k")
	objects = monitor(Performance.OBJECT_COUNT)
	orphans = monitor(Performance.OBJECT_ORPHAN_NODE_COUNT)
	layers = PetExecTest.live_nodes()
	# Alone, each case has classes of its own, which nothing has initialized.
	var script := ResourceLoader.load(path, "", ResourceLoader.CACHE_MODE_IGNORE if alone else ResourceLoader.CACHE_MODE_REUSE) as Script
	if script == null or not script.can_instantiate():
		say({"case": case[0], "not loaded": seen.take()})
		return false
	object = ClassDB.instantiate(script.get_instance_base_type())
	object.set_script(script)
	steps = [seen.take()]
	step = -1
	return true

# Members and queued nodes go some frames after the object does.
func end() -> void:
	if object is RefCounted:
		object = null
	elif is_instance_valid(object):
		object.free()
	object = null
	released = true
	pause = 3

# The scripts of a project stay loaded, so the number of objects says nothing there.
func count() -> void:
	var nodes := monitor(Performance.OBJECT_ORPHAN_NODE_COUNT) - orphans
	var left := monitor(Performance.OBJECT_COUNT) - objects - nodes if alone else 0
	say({"case": case[0], "steps": steps, "released": seen.take(), "left": left, "nodes": nodes, "layers": PetExecTest.live_nodes() - layers})
	released = false
	case = []
