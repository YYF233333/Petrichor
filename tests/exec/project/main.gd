extends SceneTree

# The executor in Godot (tests/exec/run.py copies the project, the library and
# the artifacts of tests/exec/k as k/<path with - for />.petk). Prints one
# line per check and quits with the number that failed.

# Runs `action` once when the notification 77 reaches it.
class Pinger:
	extends Resource
	var action := Callable()

	func _notification(what: int) -> void:
		if what == 77 and action.is_valid():
			var run := action
			action = Callable()
			run.call()

# Emits `source`'s changed when the notification 13 reaches it.
class Emitter:
	extends Object
	var source: Resource

	func _notification(what: int) -> void:
		if what == 13 and source != null:
			source.emit_changed()


var failures := 0
var waiter: Object
var counter_node: Node
var freed_counter: Node
var frames := 0


func check(ok: bool, what: String) -> void:
	if ok:
		print("ok   ", what)
	else:
		failures += 1
		printerr("FAIL ", what)


# The checker admits the programs that Lean lowered; the samples written by
# hand use what it does not cover yet (UNADMITTED).
const UNADMITTED := ["exec/k/step1/stop_check"]


func artifact(path: String) -> Script:
	PetExecTest.allow_unadmitted(path in UNADMITTED)
	var script: Script = load("res://k/" + path.replace("/", "-") + ".petk")
	PetExecTest.allow_unadmitted(false)
	return script


func _initialize() -> void:
	PetExecTest.log_tasks(true)
	run_cases()
	int_loop()
	call_depth()
	reentry()
	start_waits()
	stop_checks()
	counter()
	check_failures()
	names()


func ended(entry_and_exit: String) -> bool:
	return entry_and_exit in PetExecTest.task_log()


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


# spec §5.3: tasks that a host entry starts with task.start, detaches to its
# object and lets go of: one awaits process_frame, one whose signal comes
# from another thread first. One let go of undetached stops where it sleeps.
func start_waits() -> void:
	var frame := artifact("exec/k/step1/wait_frame")
	waiter = frame.new()
	waiter.call("start", self)
	check(PetExecTest.task_log().is_empty(), "the task sleeps after it starts")
	process_frame.connect(on_frame)
	waiter.call("start_dropped", self)
	check(ended("script.Waiter.wait_frame stop(reason0)"), "a sleeping task let go of undetached takes its stop arm with REQUESTED")
	var source := Resource.new()
	var pinged: Object = artifact("exec/k/step1/wait_ping").new()
	pinged.call("start", source)
	var thread := Thread.new()
	thread.start(func() -> void: source.emit_signal("changed"))
	thread.wait_to_finish()
	check(not ended("script.Pinged.wait_ping ok(2)") and PetExecTest.last_report().contains("another thread"), "a signal from another thread leaves the wait: " + PetExecTest.last_report())
	source.emit_signal("changed")
	check(ended("script.Pinged.wait_ping ok(2)"), "the same signal on the task's thread resumes it")


# The stop check that the lowering writes into a sync helper: case on the
# context, and in a task a load of rt.task_plan (tests/exec/k/step1/stop_check.k).
func stop_checks() -> void:
	var script := artifact("exec/k/step1/stop_check")
	var o: Object = script.new()
	check(o.call("plain") == 5, "a helper called from a sync entry takes the sync arm of its context")
	var source := Pinger.new()
	o.call("start", source)
	source.emit_changed()
	check(ended("script.Checker.checked ok(6)"), "in a task with no stop planned the helper goes on")
	o.call("start", source)
	source.action = o.free
	source.emit_changed()
	check(ended("script.Checker.checked stop(reason1)") and not is_instance_valid(o), "freeing the task's object while the task runs plans the stop, which the helper's check finds")


# The program of the vertical step as Lean lowers it (tests/core-e/counter.e):
# create sets count to 0, _ready starts tick and detaches it to the node,
# tick awaits a frame and adds step(10) to count.
func counter() -> void:
	var script := artifact("exec/k/lowered/counter")
	counter_node = Node.new()
	counter_node.set_script(script)
	check(counter_node.get("count") == 0, "creating the instance sets count to 0")
	root.add_child(counter_node)
	freed_counter = Node.new()
	freed_counter.set_script(script)
	root.add_child(freed_counter)
	var other := Node.new()
	other.set_script(script)
	other.set("count", 40)
	check(other.get("count") == 40, "count is a property the engine reads and writes")
	other.free()


# Names outside ASCII (spec §1.3.1) reach the engine as written: the member
# and the host method of tests/exec/e/names.e, lowered into exec/k/names.k.
func names() -> void:
	var counter := RefCounted.new()
	counter.set_script(artifact("exec/k/names"))
	check(counter.get("数量") == 7, "the member 数量 is a property under its name: %s" % counter.get("数量"))
	check(counter.has_method("加") and counter.call("加", 2) == 9, "the host method 加 is a method under its name")


# The checks that the lowering writes before what needs them, in a program
# that coree-test lowers (tests/exec/e/peer.e into tests/exec/k/peer.k). In
# each case a notification to a Pinger first ends what the next step needs.
func check_failures() -> void:
	var pinger := Pinger.new()
	var peer := Node.new()
	peer.set_script(artifact("exec/k/peer"))
	check(peer.get("n") == 5, "creating a Peer sets n to 5")
	# The peer holds the only reference to its script: removing it ends the
	# binding while poke runs (spec §4.2.2 第 2 点) and frees the script.
	var script_ref: WeakRef = weakref(peer.get_script())
	var freed := []
	pinger.action = func() -> void:
		peer.set_script(null)
		freed.append(script_ref.get_ref() == null)
	var got: Variant = peer.call("poke", pinger)
	check(freed == [true], "removing the script frees it while poke runs")
	check(got == null and PetExecTest.last_report().begins_with("ProgramError: BindingTerminated"), "reading a member after the script is removed is a BindingTerminated error: " + PetExecTest.last_report())
	peer.set_script(artifact("exec/k/peer"))
	var other := Node.new()
	pinger.action = other.free
	peer.call("ping", pinger, other)
	check(PetExecTest.last_report().begins_with("ProgramError: ObjectFreed"), "an engine call on an object freed meanwhile is an ObjectFreed error: " + PetExecTest.last_report())
	var source := Node.new()
	pinger.action = source.free
	peer.call("start_watch", pinger, source)
	check(ended("script.Peer.watch fault(SignalSourceGone)"), "waiting for a signal of an object freed meanwhile is a SignalSourceGone error")
	peer.free()
	planned_stop()


# A stop planned while the task runs (spec §8.2.3 第 5 点): linger, detached to
# its peer, holds a child task that waits for a node that is never ready;
# freeing the peer while linger runs plans its stop, which its next check
# finds. It stops, and letting go of the child it holds stops that.
func planned_stop() -> void:
	var peer := Node.new()
	peer.set_script(artifact("exec/k/peer"))
	var pinger := Pinger.new()
	var idle := Node.new()
	peer.call("start_linger", pinger, idle)
	check(not ended("script.Peer.linger stop(reason1)") and not ended("script.Peer.child stop(reason0)"), "linger and its child sleep after they start")
	pinger.action = peer.free
	pinger.emit_changed()
	check(ended("script.Peer.linger stop(reason1)") and not is_instance_valid(peer), "freeing the peer while linger runs plans its stop with OWNER_FREED, which linger takes at its next check")
	check(ended("script.Peer.child stop(reason0)"), "stopping, linger lets go of its child, which stops with REQUESTED")
	idle.free()
	deep_wake()


# A wake at layer 1024 (spec §4.1.3 第 2 点): linger sleeps holding a child task,
# and Peer.dive, 1023 calls down, has an Emitter wake it. linger ends in
# CallDepth, and what it holds goes to the finisher: the child stops.
func deep_wake() -> void:
	PetExecTest.log_tasks(true) # Clears the log, where planned_stop's child stopped.
	var peer := Node.new()
	peer.set_script(artifact("exec/k/peer"))
	var pinger := Pinger.new()
	var idle := Node.new()
	peer.call("start_linger", pinger, idle)
	var emitter := Emitter.new()
	emitter.source = pinger
	var diver := Node.new()
	diver.set_script(artifact("exec/k/peer"))
	diver.call("dive", 1023, emitter)
	check(ended("script.Peer.linger fault(CallDepth)") and PetExecTest.depth() == 0, "a wake at layer 1024 ends linger in a CallDepth error")
	check(ended("script.Peer.child stop(reason0)"), "the child task that linger held is let go of, and stops with REQUESTED: %s" % [PetExecTest.task_log()])
	diver.free()
	emitter.free()
	peer.free()
	idle.free()


# Counter's host._ready entered from layer 1024: its check of the depth
# before it calls _ready fails (spec §4.1.3 第 2 点). NOTIFICATION_READY calls
# the script's _ready (scene/main/node.cpp:255-279; 6b1d992).
func deep_ready() -> void:
	var diver := Node.new()
	diver.set_script(artifact("exec/k/peer"))
	diver.call("dive", 1023, counter_node)
	check(PetExecTest.last_report().contains("CallDepth") and PetExecTest.last_report().ends_with("(script.Counter.host._ready)") and PetExecTest.depth() == 0, "counter's _ready entered at layer 1024 is a CallDepth error: " + PetExecTest.last_report())
	diver.free()


# Connected before the counters' waits, so called before them in each emission.
func on_frame() -> void:
	frames += 1
	if frames == 1:
		check(ended("script.Waiter.wait_frame ok(1)"), "the task started before the first frame resumed at its process_frame")


# The root enters the tree after _initialize, before the first frame. Godot
# runs this before it emits process_frame (scene/main/scene_tree.cpp:701, 714;
# 6b1d992).
func _process(_delta: float) -> bool:
	if frames == 0:
		engine_call()
		deep_ready()
		check(counter_node.get("count") == 0 and not ended("script.Counter.tick ok()"), "_ready started tick, which sleeps until the first frame")
		freed_counter.free()
		check(ended("script.Counter.tick stop(reason1)"), "freeing a node stops the tick it owns with OWNER_FREED")
	if frames >= 1:
		check(counter_node.get("count") == 2, "a frame later tick's step(10) made count 2: %s" % counter_node.get("count"))
		waiter = null
		print("%d failed" % failures)
		quit(failures)
	return false
