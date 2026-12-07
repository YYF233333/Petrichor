extends Node

# Hot reload (spec §12.4), with run.py standing in for the editor: when this
# scene asks for a version, run.py puts that version of v1.pet and its
# bytecode in place and sends reload_scripts over the debugger connection, as
# the editor does when a script is saved, then a message of its own. The game
# reloads at the end of the poll that reads reload_scripts
# (core/debugger/remote_debugger.cpp:663-719), so once the message has arrived
# the reload has been handled, whether it was applied or not.

const LIVE := "res://language/hot_reload/v1.pet"
# Headless frames are not paced, so the wait is measured in time.
const MAX_WAIT_MSEC := 30000

var failures := 0
var live: Script
var node: Node # Created under version 1.
var derived: Node # Of derived.pet, which extends v1.pet.
var fresh: Node # Created after version 3 was refused.
var part: RefCounted # Of v1.pet's inner class, created under version 1.
var caller: RefCounted # Of caller.pet, whose calls into v1.pet link under version 1.
var coroutine_results: Array = []
var waiting_for := 0
var asked_at := 0
var reloaded := false


func _check(ok: bool, what: String) -> void:
	if not ok:
		failures += 1
		print("hot reload: FAILED ", what)


func collect(value) -> void:
	coroutine_results.append(await value)


func _ready() -> void:
	EngineDebugger.register_message_capture("hot_reload_test", _on_message)
	live = load(LIVE)
	node = live.new()
	add_child(node)
	node.count = 5
	derived = load("res://language/hot_reload/derived.pet").new()
	add_child(derived)
	derived.count = 5
	# Made through the script: what a version's bytecode names of its own file
	# names the file it was compiled as.
	part = live.get("Part").new()
	_check(node.value() == 1 and derived.value() == 2 and part.value() == 1, "version 1 runs")
	caller = load("res://language/hot_reload/caller.pet").new()
	_check(caller.value_of(node) == 1 and caller.version() == 1, "version 1 runs when another class calls it")
	_check(node.hit() == 101 and live.get("hits") == 1, "version 1 initializes its static variables once")
	collect(node.delayed())
	_ask_for(2)


func _on_message(message: String, _data: Array) -> bool:
	reloaded = message == "reloaded"
	return true


func _ask_for(version: int) -> void:
	waiting_for = version
	asked_at = Time.get_ticks_msec()
	reloaded = false
	print("hot reload: waiting for version ", version)


func _process(_delta: float) -> void:
	if reloaded and waiting_for == 2:
		_check(node.value() == 50, "after a body change, the instance runs the new code on its members")
		_check(derived.value() == 51, "an instance of a class that extends it runs the new code of its base")
		_check(part.value() == 2, "an instance of an inner class runs the new code of its body (spec §4.1)")
		_check(caller.value_of(node) == 50 and caller.version() == 2, "a method and a static method that another class called before reach the new code")
		_check(node.hit() == 1002 and live.get("hits") == 2, "after a body change, static variables keep their values and _static_init() does not run again (spec §4.8)")
		node.tick.emit()
		_check(coroutine_results == [101], "suspended coroutine keeps its old image")
		collect(node.delayed())
		node.tick.emit()
		_check(coroutine_results == [101, 250], "new coroutine runs the new image")
		_ask_for(3)
	elif reloaded and waiting_for == 3:
		_check(node.value() == 50 and derived.value() == 51, "after a member change, the instance keeps its code")
		_check(not live.get_script_property_list().any(func(property): return property.name == "extra"), "after a member change, the script keeps its members")
		fresh = live.new()
		add_child(fresh)
		fresh.count = 2
		_check(fresh.value() == 20, "after a member change, a new instance runs the code from before it")
		_ask_for(4)
	elif reloaded and waiting_for == 4:
		_check(node.value() == 50 and fresh.value() == 20 and derived.value() == 51 and part.value() == 2 and node.hit() == 1003, "after a refused change, a later body change is not applied either")
		node.free()
		fresh.free()
		derived.free()
		_finish()
	elif Time.get_ticks_msec() - asked_at > MAX_WAIT_MSEC:
		_check(false, "version %d arrives within %d ms" % [waiting_for, MAX_WAIT_MSEC])
		_finish()


func _finish() -> void:
	EngineDebugger.unregister_message_capture("hot_reload_test")
	print("hot reload: %d failure(s)" % failures)
	set_process(false)
	get_tree().quit()
