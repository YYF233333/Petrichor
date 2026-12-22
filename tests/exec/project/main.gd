extends SceneTree

# The executor in Godot (tests/exec/run.py copies the project, the libraries,
# the artifacts of tests/exec/k as k/<path with - for />.petk, beside each
# lowered program its Core-E as k/<same>.e, and tests/core-e/reject). The
# programs that have Core-E load from it, lowered and admitted by Lean in this
# process. Prints one line per check and quits with the number that failed.

# Runs `action` once when the notification 77 reaches it.
class Pinger:
	extends Resource
	var action := Callable()

	func _notification(what: int) -> void:
		if what == 77 and action.is_valid():
			var run := action
			action = Callable()
			run.call()

# The errors that the engine reports while it is added as a logger.
class Errors:
	extends Logger
	var codes := PackedStringArray()

	func _log_error(_function: String, _file: String, _line: int, code: String, _rationale: String, _editor_notify: bool, _error_type: int, _script_backtraces: Array[ScriptBacktrace]) -> void:
		codes.append(code)

# Emits `source`'s changed when the notification 13 reaches it.
class Emitter:
	extends Object
	var source: Resource

	func _notification(what: int) -> void:
		if what == 13 and source != null:
			source.emit_changed()


var failures := 0
var prober: Node
var named: Node
var counter_node: Node
var freed_counter: Node
var frames := 0


func check(ok: bool, what: String) -> void:
	if ok:
		print("ok   ", what)
	else:
		failures += 1
		printerr("FAIL ", what)


# The artifact that the build encoded of a Core-K program.
func artifact(path: String) -> Script:
	return load("res://k/" + path.replace("/", "-") + ".petk")


# The script of a lowered program, of its Core-E, which Lean lowers and admits
# in this process.
func lowered(path: String) -> Script:
	return PetExecTest.load_core_e("res://k/" + path.replace("/", "-") + ".e")


func _initialize() -> void:
	PetExecTest.log_tasks(true)
	run_cases()
	same_artifacts()
	rejected()
	front()
	sigma()
	call_depth()
	reentry()
	counter()
	check_failures()
	names()
	wrong_base()
	rebind()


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


# Each lowered program's Core-E, lowered and admitted in this process, gives
# the artifact that the build's `lake exe admit` gave it, byte for byte, on
# this thread and on another.
func same_artifacts() -> void:
	var names := Array(DirAccess.get_files_at("res://k")).filter(func(name: String) -> bool: return name.ends_with(".e"))
	var differ := []
	for name: String in names:
		var built := FileAccess.get_file_as_bytes("res://k/" + name.get_basename() + ".petk")
		if built.is_empty() or PetExecTest.admit_core_e(FileAccess.get_file_as_bytes("res://k/" + name)) != built:
			differ.append(name)
	check(names.size() > 0 and differ.is_empty(), "%d programs' Core-E, lowered in this process, give the build's artifacts: %s" % [names.size(), differ])
	var text := FileAccess.get_file_as_bytes("res://k/exec-k-probe.e")
	var thread := Thread.new()
	thread.start(func() -> PackedByteArray: return PetExecTest.admit_core_e(text))
	check(thread.wait_to_finish() == FileAccess.get_file_as_bytes("res://k/exec-k-probe.petk"), "probe.e lowered on another thread gives the build's artifact")


# Core-E that Lean rejects does not load: Lean's reason is pushed as an error.
func rejected() -> void:
	var errors := Errors.new()
	OS.add_logger(errors)
	var script := PetExecTest.load_core_e("res://reject/alias.e")
	OS.remove_logger(errors)
	check(script == null and errors.codes.size() == 1 and errors.codes[0].contains("y is not defined here"), "Core-E that Lean rejects does not load, with Lean's reason: %s" % [errors.codes])


# The front end's samples (tests/core-e/body-*.e) as Lean lowers them: each
# loads, makes its instances with class.new and, in the tree, runs its _ready
# override (s06's, checked once the root is in the tree); s09's class extends
# no class and so RefCounted. Their other functions run in tests/exec/runs.txt.
func front() -> void:
	var plain: RefCounted = lowered("exec/k/lowered/body-s09-no-extends").new()
	check(plain.get("count") == 0, "the front end's s09-no-extends loads, its class.new sets count to 0")
	var made := {}
	for name in ["s01-operators", "s02-control", "s03-members", "s04-engine", "s05-tasks", "s06-names", "s07-unicode", "s08-flow"]:
		var script := lowered("exec/k/lowered/body-" + name)
		check(script != null, "the front end's %s loads" % name)
		var node := Node.new()
		node.set_script(script)
		root.add_child(node)
		made[name] = node
	var members: Node = made["s03-members"]
	check(members.get("hits") == 0 and members.get("alive") == true and members.get("limit") == 0, "s03's class.new sets its members")
	check(made["s07-unicode"].get("次数") == 0, "s07's member 次数 is 0")
	named = made["s06-names"]
	made.erase("s06-names")
	for node: Node in made.values():
		node.free()


# A program whose Σ is not the run time's does not load: a line without a
# word of the run time's (exec/k/sigma/no-yields.k), a name it has not
# (exec/k/sigma/unknown-row.k).
func sigma() -> void:
	check(artifact("exec/k/sigma/no-yields") == null, "a program whose engine call says it yields not does not load")
	check(artifact("exec/k/sigma/unknown-row") == null, "a program with a storage family the run time has not does not load")


# spec §4.1.3: the call that would enter layer 1025 fails where it is made.
func call_depth() -> void:
	var o: Object = lowered("exec/k/probe").new()
	check(o.call("main", 1023) == 1024, "recursion reaches layer 1024")
	check(PetExecTest.depth() == 0, "the depth is back to 0")
	check(o.call("main", 1024) == null and PetExecTest.last_report().contains("CallDepth"), "the call into layer 1025 is a CallDepth error: " + PetExecTest.last_report())
	check(PetExecTest.depth() == 0, "the depth is back to 0 after the error")
	o.free()


func engine_call() -> void:
	check(prober.call("tree_of") == self, "Node.get_tree through ptrcall gives the tree")
	var outside: Object = lowered("exec/k/probe").new()
	check(outside.call("tree_of") == null and PetExecTest.last_report().contains("NullFromEngine"), "a null result is the null reply: " + PetExecTest.last_report())
	outside.free()


# Reentry through the engine: _notification -> Object.notification ->
# _notification, a layer each. Each layer's machine stack, on this thread.
func reentry() -> void:
	var o: Object = lowered("exec/k/probe").new()
	PetExecTest.record_stack(true)
	o.notification(100000 + 200)
	var marks := PetExecTest.stack_marks()
	PetExecTest.record_stack(false)
	var layers := marks.size() / 2
	var per_layer := (marks[0] - marks[marks.size() - 2]) / float(layers - 1)
	print("stack: %d reentries, %.1f bytes a layer on the main thread" % [layers, per_layer])
	check(layers == 201 and marks[marks.size() - 1] == 200, "200 reentries reach depth 200")
	var before := PetExecTest.last_report()
	o.notification(100000 + 1023)
	check(PetExecTest.depth() == 0 and PetExecTest.last_report() == before, "1023 reentries, the last into layer 1024, fit on the main thread")
	PetExecTest.record_stack(true)
	o.notification(100000 + 1024)
	marks = PetExecTest.stack_marks()
	PetExecTest.record_stack(false)
	check(marks[marks.size() - 1] == 1024 and PetExecTest.last_report().contains("CallDepth"), "the reentry into layer 1025 is a CallDepth error: " + PetExecTest.last_report())
	o.free()


# spec §5.3: tasks that a host entry starts with task.start, detaches to its
# object and lets go of: one awaits process_frame of its node's tree, one
# whose signal comes from another thread first. One let go of undetached
# stops where it sleeps.
func start_waits() -> void:
	PetExecTest.log_tasks(true) # Clears the log of the tasks before.
	prober = lowered("exec/k/probe").new()
	root.add_child(prober)
	prober.call("start")
	check(PetExecTest.task_log().is_empty(), "the task sleeps after it starts")
	process_frame.connect(on_frame)
	prober.call("start_dropped")
	check(ended("script.Probe.wait_frame stop(reason0)"), "a sleeping task let go of undetached takes its stop arm with REQUESTED")
	var pinged: Object = lowered("exec/k/probe").new()
	pinged.call("start_ping")
	var thread := Thread.new()
	thread.start(func() -> void: pinged.emit_signal("renamed"))
	thread.wait_to_finish()
	check(not ended("script.Probe.wait_ping ok(2)") and PetExecTest.last_report().contains("another thread"), "a signal from another thread leaves the wait: " + PetExecTest.last_report())
	pinged.emit_signal("renamed")
	check(ended("script.Probe.wait_ping ok(2)"), "the same signal on the task's thread resumes it")
	pinged.free()


# The front end's sample counter.pet, as the editor built it before this run
# (tests/exec/run.py): class.new sets count to 0, _ready starts tick and
# detaches it to the node, tick awaits a frame and adds step(10) to count.
func counter() -> void:
	check(FileAccess.get_file_as_bytes("res://.godot/petrichor/counter.petk") == FileAccess.get_file_as_bytes("res://k/exec-k-lowered-body-counter.petk"), "the editor's artifact of counter.pet, with this engine's classes, is the build's of tests/core-e/body-counter.e")
	var script: Script = load("res://counter.pet")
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
	counter.set_script(lowered("exec/k/names"))
	check(counter.get("数量") == 7, "the member 数量 is a property under its name: %s" % counter.get("数量"))
	check(counter.has_method("加") and counter.call("加", 2) == 9, "the host method 加 is a method under its name")


# An object not of the script's base gets no instance of it, as GDScript
# refuses one: Probe's class extends Node, and its tree_of on a RefCounted
# would run Node.get_tree on an object of another class.
func wrong_base() -> void:
	var r := RefCounted.new()
	r.set_script(lowered("exec/k/probe"))
	check(not r.has_method("tree_of"), "a script whose class extends Node makes no instance on a RefCounted")


# The checks that the lowering writes before what needs them, in a program
# that coree-test lowers (tests/exec/e/peer.e into tests/exec/k/peer.k). In
# each case a notification to a Pinger first ends what the next step needs.
func check_failures() -> void:
	var pinger := Pinger.new()
	var peer := Node.new()
	peer.set_script(lowered("exec/k/peer"))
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
	peer.set_script(lowered("exec/k/peer"))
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
# its peer, holds a child task of another peer that waits for it to be ready,
# which it never is; freeing the peer while linger runs plans its stop, which
# its next check finds. It stops, and letting go of the child it holds stops
# that.
func planned_stop() -> void:
	var peer := Node.new()
	peer.set_script(lowered("exec/k/peer"))
	var pinger := Pinger.new()
	var mate := Node.new()
	mate.set_script(lowered("exec/k/peer"))
	peer.call("start_linger", pinger, mate)
	check(not ended("script.Peer.linger stop(reason1)") and not ended("script.Peer.child stop(reason0)"), "linger and its child sleep after they start")
	pinger.action = peer.free
	pinger.emit_changed()
	check(ended("script.Peer.linger stop(reason1)") and not is_instance_valid(peer), "freeing the peer while linger runs plans its stop with OWNER_FREED, which linger takes at its next check")
	check(ended("script.Peer.child stop(reason0)"), "stopping, linger lets go of its child, which stops with REQUESTED")
	mate.free()
	deep_wake()


# A wake at layer 1024 (spec §4.1.3 第 2 点): linger sleeps holding a child task,
# and Peer.dive, 1023 calls down, has an Emitter wake it. linger ends in
# CallDepth, and what it holds goes to the finisher: the child stops.
func deep_wake() -> void:
	PetExecTest.log_tasks(true) # Clears the log, where planned_stop's child stopped.
	var peer := Node.new()
	peer.set_script(lowered("exec/k/peer"))
	var pinger := Pinger.new()
	var mate := Node.new()
	mate.set_script(lowered("exec/k/peer"))
	peer.call("start_linger", pinger, mate)
	var emitter := Emitter.new()
	emitter.source = pinger
	var diver := Node.new()
	diver.set_script(lowered("exec/k/peer"))
	diver.call("dive", 1023, emitter)
	check(ended("script.Peer.linger fault(CallDepth)") and PetExecTest.depth() == 0, "a wake at layer 1024 ends linger in a CallDepth error")
	check(ended("script.Peer.child stop(reason0)"), "the child task that linger held is let go of, and stops with REQUESTED: %s" % [PetExecTest.task_log()])
	diver.free()
	emitter.free()
	peer.free()
	mate.free()


# Counter's extends._ready entered from layer 1024: its check of the depth
# before it calls _ready fails (spec §4.1.3 第 2 点). NOTIFICATION_READY calls
# the script's _ready (scene/main/node.cpp:255-279; 6b1d992).
func deep_ready() -> void:
	var diver := Node.new()
	diver.set_script(lowered("exec/k/peer"))
	diver.call("dive", 1023, counter_node)
	check(PetExecTest.last_report().contains("CallDepth") and PetExecTest.last_report().ends_with("(script.Counter.extends._ready)") and PetExecTest.depth() == 0, "counter's _ready entered at layer 1024 is a CallDepth error: " + PetExecTest.last_report())
	diver.free()


# A reference keeps the binding it was formed with (spec §4.2.2 第 2 点,
# §8.2.2): where the script is taken off its object and put back meanwhile,
# what goes through an old reference is a BindingTerminated error, not a use
# of the new instance (tests/exec/e/rebind.e). The pinger's action puts the
# script back on `other`.
func rebind() -> void:
	var script := lowered("exec/k/rebind")
	var caller := Node.new()
	caller.set_script(script)
	var other := Node.new()
	other.set_script(script)
	var pinger := Pinger.new()
	var put_back := func() -> void:
		other.set_script(null)
		other.set_script(script)
	# The error at the site of the check, or, where a request of the run time
	# raises it, at none.
	var failed := func(what: String, site: String, entry: String) -> void:
		var at := " at " + site if site else ""
		check(PetExecTest.last_report() == "ProgramError: BindingTerminated%s (script.Rebind.extends.%s)" % [at, entry], what + ": " + PetExecTest.last_report())

	other.set("n", 1)
	pinger.action = put_back
	check(caller.call("read_after", pinger, other) == null and other.get("n") == 5, "the new instance's n is 5, set by its class.new")
	failed.call("reading a member through a reference formed before the script was put back", "read_after#func_2", "read_after")
	pinger.action = put_back
	caller.call("write_after", pinger, other)
	failed.call("writing a member through such a reference", "write_after#func_2", "write_after")
	check(other.get("n") == 5, "the write left the new instance's n at 5")
	pinger.action = put_back
	check(caller.call("call_after", pinger, other) == null, "a call through such a reference gives nothing")
	failed.call("calling a method through such a reference", "call_after#func_2", "call_after")
	pinger.action = put_back
	caller.call("start_after", pinger, other)
	failed.call("starting a task through such a reference", "", "start_after")
	check(other.get("n") == 5, "no task ran on the new instance")
	pinger.action = put_back
	caller.call("detach_after", pinger, other)
	failed.call("detaching a task to root(b) of such a reference", "", "detach_after")
	pinger.action = func() -> void: other.set_script(null)
	caller.call("read_after", pinger, other)
	failed.call("reading a member after the script is taken off and not put back", "read_after#func_2", "read_after")
	other.set_script(script)

	# The frame of a method is bound too: put back while peek runs on it, its
	# own self reaches the members no more; the object as a Node still is.
	pinger.action = put_back
	caller.call("peek_other", pinger, other)
	failed.call("a method's self after its script is put back while it runs, past an engine call on self as a Node", "peek#func_4", "peek_other")

	# A member keeps the binding of the reference written there: set by the
	# engine, which takes the binding the object has then.
	caller.set("mate", other)
	pinger.action = put_back
	caller.call("mate_after", pinger)
	failed.call("reading through a member written before the script was put back", "mate_after#func_3", "mate_after")
	check(caller.get("mate") == null, "the member's reference does not go out to the engine")
	check(PetExecTest.last_report().begins_with("ProgramError: BindingTerminated") and PetExecTest.last_report().ends_with("(member mate)"), "reading it from outside is a BindingTerminated error: " + PetExecTest.last_report())
	caller.set("mate", other)
	var through_mate: Variant = caller.call("mate_after", Pinger.new())
	check(through_mate == 5, "a reference the engine passes takes the binding the object has now: %s" % through_mate)
	pinger.action = put_back
	check(caller.call("give_after", pinger, other) == null and PetExecTest.last_report().begins_with("ProgramError: BindingTerminated") and PetExecTest.last_report().ends_with("(script.Rebind.extends.give_after)"), "a returned reference whose binding has ended does not go out: " + PetExecTest.last_report())
	check(caller.call("give_after", Pinger.new(), other) == other, "one whose binding holds does")
	check(caller.call("read_now", other) == 5, "a reference formed after the script was put back reaches the new instance")

	# root(b) closes when the binding ends, not when the object goes: a task
	# detached to it stops with OWNER_FREED.
	PetExecTest.log_tasks(true)
	caller.call("start_linger", other)
	check(PetExecTest.task_log().is_empty(), "linger sleeps until other is renamed")
	other.set_script(null)
	check(ended("script.Rebind.linger stop(reason1)"), "taking the script off stops the task in root(b) with OWNER_FREED")
	other.set_script(script)
	other.name = "renamed"
	check(other.get("n") == 5, "the task did not resume on the new binding")
	caller.free()
	other.free()


# Connected before the counters' waits, so called before them in each emission.
func on_frame() -> void:
	frames += 1
	if frames == 1:
		check(ended("script.Probe.wait_frame ok(1)"), "the task started before the first frame resumed at its process_frame")


# The root enters the tree after _initialize, before the first frame. Godot
# runs this before it emits process_frame (scene/main/scene_tree.cpp:701, 714;
# 6b1d992).
func _process(_delta: float) -> bool:
	if frames == 0:
		start_waits()
		engine_call()
		deep_ready()
		check(named.get("new") == 2, "s06's _ready sets new to create(), 2: %s" % named.get("new"))
		named.free()
		check(counter_node.get("count") == 0 and not ended("script.Counter.tick ok()"), "_ready started tick, which sleeps until the first frame")
		freed_counter.free()
		check(ended("script.Counter.tick stop(reason1)"), "freeing a node stops the tick it owns with OWNER_FREED")
	if frames >= 1:
		check(counter_node.get("count") == 2, "a frame later tick's step(10) made count 2: %s" % counter_node.get("count"))
		print("%d failed" % failures)
		quit(failures)
	return false
