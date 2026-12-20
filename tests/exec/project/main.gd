extends SceneTree

# The executor in Godot (tests/exec/run.py copies the project, the library and
# the artifacts of tests/exec/k as k/<path with - for />.petk). Prints one
# line per check and quits with the number that failed.

class Pinger:
	extends Object
	signal ping

var failures := 0
var frame_task: PetTask
var stopped_task: PetTask
var ping_task: PetTask
var pinger: Pinger
var frames := 0


func check(ok: bool, what: String) -> void:
	if ok:
		print("ok   ", what)
	else:
		failures += 1
		printerr("FAIL ", what)


func artifact(path: String) -> Script:
	return load("res://k/" + path.replace("/", "-") + ".petk")


func _initialize() -> void:
	PetExecTest.allow_unadmitted(true)
	run_cases()
	int_loop()
	call_depth()
	reentry()
	start_waits()


# The cases of tests/exec/runs.txt, whose events and exits are those of
# Lean's semantics, here inside Godot.
func run_cases() -> void:
	var results := PetExecTest.run_cases(FileAccess.get_file_as_string("res://runs.txt"), "res://k")
	var bad := 0
	for line in results:
		if not line.begins_with("ok"):
			bad += 1
			printerr(line)
	check(bad == 0 and results.size() > 0, "%d scripted runs give Lean's events and exits" % results.size())


func int_loop() -> void:
	var expected := 0
	for i in 1000:
		expected += i * i % 7
	for name in ["int_loop", "int_loop_unchecked"]:
		var o: Object = artifact("exec/k/step1/" + name).new()
		check(o.call("run", 1000) == expected, "%s(1000) = %d" % [name, expected])


# spec §4.1.3: the call that would enter layer 1025 fails where it is made.
func call_depth() -> void:
	var o: Object = artifact("exec/k/step1/recurse").new()
	check(o.call("main", 1023) == 1024, "recursion reaches layer 1024")
	check(PetExecTest.depth() == 0, "the depth is back to 0")
	check(o.call("main", 1024) == null and PetExecTest.last_report().contains("CallDepth"), "the call into layer 1025 is a CallDepth error: " + PetExecTest.last_report())
	check(PetExecTest.depth() == 0, "the depth is back to 0 after the error")


func engine_call() -> void:
	var script := artifact("exec/k/step1/get_tree")
	var node := Node.new()
	node.set_script(script)
	root.add_child(node)
	check(node.call("tree_of") == self, "Node.get_tree through ptrcall gives the tree")
	root.remove_child(node)
	check(node.call("tree_of") == null and PetExecTest.last_report().contains("NullFromEngine"), "a null result is the null reply: " + PetExecTest.last_report())
	node.free()


# Reentry through the engine: _notification -> dive -> Object.notification ->
# _notification. Each layer's machine stack, on this thread.
func reentry() -> void:
	var o: Object = artifact("exec/k/step1/reenter").new()
	PetExecTest.record_stack(true)
	o.notification(100000 + 200)
	var marks := PetExecTest.stack_marks()
	PetExecTest.record_stack(false)
	var layers := marks.size() / 2
	var per_layer := (marks[0] - marks[marks.size() - 2]) / float(layers - 1)
	print("stack: %d reentries, %.1f bytes a layer on the main thread" % [layers, per_layer])
	check(layers == 201 and marks[marks.size() - 1] == 200, "200 reentries reach depth 200")
	var before := PetExecTest.last_report()
	o.notification(100000 + 1024)
	check(PetExecTest.depth() == 0 and PetExecTest.last_report() == before, "1024 reentries fit on the main thread")
	PetExecTest.record_stack(true)
	o.notification(100000 + 1025)
	marks = PetExecTest.stack_marks()
	PetExecTest.record_stack(false)
	check(marks[marks.size() - 1] == 1024 and PetExecTest.last_report().contains("CallDepth"), "the 1025th reentry is a CallDepth error: " + PetExecTest.last_report())
	o.free()


# spec §5.3: a task that awaits process_frame, one stopped while it sleeps,
# and one whose signal comes from another thread first.
func start_waits() -> void:
	frame_task = PetExecTest.start_task(artifact("exec/k/step1/wait_frame"), "wait_frame", [self])
	check(frame_task.is_asleep(), "the task sleeps after it starts")
	process_frame.connect(on_frame)
	stopped_task = PetExecTest.start_task(artifact("exec/k/step1/wait_frame"), "wait_frame", [self])
	stopped_task.stop()
	check(stopped_task.is_done() and stopped_task.exit_kind() == "stop" and stopped_task.result() == 0, "a sleeping task stopped takes its stop arm with REQUESTED")
	pinger = Pinger.new()
	ping_task = PetExecTest.start_task(artifact("exec/k/step1/wait_ping"), "wait_ping", [pinger])
	var thread := Thread.new()
	thread.start(func() -> void: pinger.ping.emit())
	thread.wait_to_finish()
	check(ping_task.is_asleep() and PetExecTest.last_report().contains("another thread"), "a signal from another thread leaves the wait: " + PetExecTest.last_report())
	pinger.ping.emit()
	check(ping_task.is_done() and ping_task.result() == 2, "the same signal on the task's thread resumes it")
	pinger.free()


# Connected after the task's wait, so called after it in each emission.
func on_frame() -> void:
	frames += 1
	if frames == 1:
		check(frame_task.is_done() and frame_task.result() == 1, "the task started before the first frame resumed at its process_frame")


# The root enters the tree after _initialize, before the first frame.
func _process(_delta: float) -> bool:
	if frames == 0:
		engine_call()
	if frames >= 1:
		frame_task = null
		stopped_task = null
		ping_task = null
		print("%d failed" % failures)
		quit(failures)
	return false
