extends "res://checks.gd"

# The executor in Godot (tests/exec/run.py copies the project, the libraries,
# the artifacts of tests/exec/k as k/<path with - for />.petk, beside each
# lowered program its Core-E as k/<same>.e, and tests/core-e/reject). The
# programs that have Core-E load from it, lowered and admitted by Lean in this
# process. Prints one line per check and quits with the number that failed.

class Pinger:
	extends Resource
	var action := Callable()
	var trigger := 77

	func _notification(what: int) -> void:
		if what == trigger and action.is_valid():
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


# Keeps the delta of its last frame.
class Clock:
	extends Node
	var delta := -1.0

	func _process(p_delta: float) -> void:
		delta = p_delta


var drifter: Node2D
var clock: Clock
var prober: Node
var probe_held: RefCounted
var named: Node
var counter_node: Node
var freed_counter: Node
var frames := 0


func file_of(path: String) -> String:
	return "res://k/" + path.replace("/", "-")


# The artifact that the build encoded of a Core-K program, as the engine loads
# it for a game. Null where it does not run.
func artifact(path: String) -> Script:
	var script: Script = load(file_of(path) + ".petk")
	return script if script.can_instantiate() else null


# The script of a lowered program, of its Core-E, which Lean lowers and admits
# in this process. These programs are written by hand and grant the host no
# member by its name (spec §6.3.1). The checks read and write members of such
# a fixture, which is a script of its own each time.
func lowered(path: String) -> Script:
	return PetExecTest.load_fixture(file_of(path) + ".e")


func _initialize() -> void:
	PetExecTest.log_tasks(true)
	run_cases()
	same_artifacts()
	rejected()
	classes()
	sigma()
	same_class()
	call_depth()
	reentry()
	counter()
	check_failures()
	names()
	wrong_base()
	rebind()
	floats()
	maker()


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


# The programs in tests/core-e/body-*.e as Lean lowers them: each
# loads, makes its instances with class.attach and, in the tree, runs its _ready
# override (s06's, checked once the root is in the tree); s09's class extends
# no class and so RefCounted. Their other functions run in tests/exec/runs.txt.
func classes() -> void:
	var plain: RefCounted = lowered("exec/k/lowered/body-s09-no-extends").new()
	check(plain.get("count") == 0, "s09-no-extends loads, its class.attach sets count to 0")
	var made := {}
	for name in ["s01-operators", "s02-control", "s03-members", "s04-engine", "s05-tasks", "s06-names", "s07-unicode", "s08-flow"]:
		var script := lowered("exec/k/lowered/body-" + name)
		check(script != null, "%s loads" % name)
		var node := Node.new()
		node.set_script(script)
		root.add_child(node)
		made[name] = node
	var members: Node = made["s03-members"]
	check(members.get("hits") == 0 and members.get("alive") == true and members.get("limit") == 0, "s03's class.attach sets its members")
	check(made["s07-unicode"].get("次数") == 0, "s07's member 次数 is 0")
	named = made["s06-names"]
	made.erase("s06-names")
	for node: Node in made.values():
		node.free()


# A program whose Σ is not the run time's does not load: a line without a
# word of the run time's (exec/k/sigma/no-yields.k), a name it has not
# (exec/k/sigma/unknown-row.k), a method with a type that does not cross
# (exec/k/sigma/uncrossed.k).
func sigma() -> void:
	check(artifact("exec/k/sigma/no-yields") == null, "a program whose engine call says it yields not does not load")
	check(artifact("exec/k/sigma/unknown-row") == null, "a program with a storage family the run time has not does not load")
	var errors := Errors.new()
	OS.add_logger(errors)
	var no_range := artifact("exec/k/sigma/no-range")
	check(no_range == null and "fitsInt(#1, -2147483648, 2147483647)" in "".join(errors.codes), "Object.notification needs its int32 check before it can run")
	var uncrossed := artifact("exec/k/sigma/uncrossed")
	OS.remove_logger(errors)
	check(uncrossed == null and "GDExtensionManager.load_extension_from_function takes or gives a pointer" in "".join(errors.codes), "a method with a pointer is refused as such: %s" % [errors.codes])
	errors = Errors.new()
	OS.add_logger(errors)
	var guarded := lowered("exec/k/accessor")
	OS.remove_logger(errors)
	check(guarded == null and "the engine can reach hp of script.Guarded, and this run time does not run its setter yet" in "".join(errors.codes), "a class with a setter is refused by the property's name: %s" % [errors.codes])


# Whether the array that the object's `fresh` makes (guarded.e) has the object's own script as the
# type of its items (spec §6.1.2 第 2 点). `callv` gives null for a call that fails, and goes on
# (core/object/object.cpp:833-849; 6b1d992).
func tagged(node: Node) -> bool:
	var made: Variant = node.callv("fresh", [])
	return made is Array and made.get_typed_script() != null and made.get_typed_script() == node.get_script()


# Programs that are loaded each by itself can have a class of one name, script.Guarded here. The
# first one keeps its own while another is refused for its Σ, refused for its class, loaded, and gone.
func same_class() -> void:
	var first := PetExecTest.load_core_e("res://guarded.e")
	var node := Node.new()
	node.set_script(first)
	check(first != null and tagged(node), "a program's array of its class has the script of that class")
	var changed := FileAccess.open("res://guarded-frame.e", FileAccess.WRITE)
	changed.store_string(FileAccess.get_file_as_string("res://guarded.e").replace("request array.new", "storage rt.frame(): int ro\nrequest array.new"))
	changed.close()
	var errors := Errors.new()
	OS.add_logger(errors)
	var refused := PetExecTest.load_core_e("res://guarded-frame.e")
	check(refused == null and tagged(node), "and still has when a program with a class of that name is refused for its Σ")
	refused = PetExecTest.load_core_e("res://k/exec-k-accessor.e")
	OS.remove_logger(errors)
	check(refused == null and tagged(node), "and when one is refused for what its class has")
	check(errors.codes.size() == 2 and "the run time has no rt.frame" in errors.codes[0] and "does not run its setter yet" in errors.codes[1], "each for that reason alone: %s" % [errors.codes])
	var second := PetExecTest.load_core_e("res://guarded.e")
	var other := Node.new()
	other.set_script(second)
	check(second != null and second != first and tagged(other) and tagged(node), "two such programs that run each have their own")
	other.free()
	var left: WeakRef = weakref(second)
	second = null
	check(left.get_ref() == null and tagged(node), "and the first one has it when the second is gone")
	node.free()


# spec §4.1.3: the call that would enter layer 1025 fails where it is made.
func call_depth() -> void:
	var o: Object = lowered("exec/k/probe").new()
	check(o.call("main", 1023) == 1024, "recursion reaches layer 1024")
	check(PetExecTest.depth() == 0, "the depth is back to 0")
	check(o.call("main", 1024) == null and PetExecTest.last_report().contains("CallDepth"), "the call into layer 1025 is a CallDepth error: " + PetExecTest.last_report())
	check(PetExecTest.depth() == 0, "the depth is back to 0 after the error")
	o.free()


func engine_call() -> void:
	var before := probe_held.get_reference_count()
	check(prober.call("tree_of") == self, "Node.get_tree through ptrcall gives the tree")
	check(probe_held.get_reference_count() == before, "a normal return releases the RefCounted")
	var outside: Object = lowered("exec/k/probe").new()
	var other := RefCounted.new()
	outside.set("held", other)
	var other_before := other.get_reference_count()
	check(outside.call("tree_of") == null and PetExecTest.last_report().contains("NullFromEngine"), "a null result is the null reply: " + PetExecTest.last_report())
	check(other.get_reference_count() == other_before, "a program error releases the RefCounted")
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


func start_waits() -> void:
	PetExecTest.log_tasks(true) # Clears the log of the tasks before.
	prober = lowered("exec/k/probe").new()
	root.add_child(prober)
	probe_held = RefCounted.new()
	prober.set("held", probe_held)
	var before := probe_held.get_reference_count()
	prober.call("start")
	check(probe_held.get_reference_count() == before + 1, "the sleeping frame holds the RefCounted")
	check(PetExecTest.task_log().is_empty(), "the task sleeps after it starts")
	process_frame.connect(on_frame)
	prober.call("start_dropped")
	check(ended("script.Probe.wait_frame stop(reason0)"), "an undetached child stops with REQUESTED when its synchronous entry exits")
	check(probe_held.get_reference_count() == before + 1, "the stopped child released its RefCounted")
	var pinged: Object = lowered("exec/k/probe").new()
	pinged.call("start_ping")
	var thread := Thread.new()
	thread.start(func() -> void: pinged.emit_signal("renamed"))
	thread.wait_to_finish()
	check(not ended("script.Probe.wait_ping ok(2)") and PetExecTest.last_report().contains("another thread"), "a signal from another thread leaves the wait: " + PetExecTest.last_report())
	pinged.emit_signal("renamed")
	check(ended("script.Probe.wait_ping ok(2)"), "the same signal on the task's thread resumes it")
	pinged.free()


# tests/core-e/body-counter.e attaches with count at 0. Its _ready starts tick
# and detaches it to the node. After a frame tick adds step(10) to count.
func counter() -> void:
	var path := "exec/k/lowered/body-counter"
	var closed := Node.new()
	closed.set_script(artifact(path))
	var script := PetExecTest.load_fixture(file_of(path) + ".petk")
	closed.set("count", 40)
	check(closed.has_method("_ready") and not "count" in closed and closed.get("count") == null, "the script that the engine loads runs and keeps count to itself, also beside a fixture of its file (spec §6.3.1)")
	closed.free()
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
	var closed := RefCounted.new()
	closed.set_script(PetExecTest.load_core_e("res://k/exec-k-names.e"))
	closed.set("数量", 1)
	check(closed.get("数量") == null and closed.call("加", 2) == 9, "beside it, a script that is no fixture keeps its member to itself (spec §6.3.1): %s" % closed.get("数量"))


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
	task_threads()
	task_sources()
	task_delivery_failure()
	root_threads()
	reenter_cleanup()


func planned_stop() -> void:
	var peer := Node.new()
	peer.set_script(lowered("exec/k/peer"))
	var pinger := Pinger.new()
	var mate := Node.new()
	# start_linger takes another Peer of this program. Loading the fixture again would make a different class.
	mate.set_script(peer.get_script())
	peer.call("start_linger", pinger, mate)
	check(not ended("script.Peer.linger stop(reason1)") and not ended("script.Peer.child stop(reason1)"), "linger and its child sleep after they start")
	pinger.action = peer.free
	pinger.emit_changed()
	check(ended("script.Peer.linger stop(reason1)") and not is_instance_valid(peer), "freeing the peer while linger runs plans its stop with OWNER_FREED, which linger takes at its next check")
	check(ended("script.Peer.child stop(reason1)"), "the child inherits OWNER_FREED from linger")
	mate.free()
	deep_wake()


func task_threads() -> void:
	var script := lowered("exec/k/rebind")
	var caller: Object = script.new()
	var other: Object = script.new()
	PetExecTest.log_tasks(true)
	caller.call("start_linger", other)
	var wait: Callable = other.renamed.get_connections()[0].callable
	var thread := Thread.new()
	thread.start(func() -> void: other.set_script(null))
	thread.wait_to_finish()
	check(not wait.is_valid() and other.get_script() == null, "ending the binding on another thread revokes the wait immediately")
	check(PetExecTest.task_log().is_empty(), "the thread ending the binding must not drive the sleeping frame: %s" % [PetExecTest.task_log()])
	caller.call("read_now", caller)
	check(PetExecTest.task_log() == PackedStringArray(["script.Rebind.linger stop(reason1)"]) and other.renamed.get_connections().is_empty(), "the next entry on the task's thread drains its stop and disconnects the wait: %s" % [PetExecTest.task_log()])
	other.set_script(script)
	PetExecTest.log_tasks(true)
	thread.start(func() -> void: caller.call("start_linger", other))
	thread.wait_to_finish()
	check(other.renamed.get_connections().is_empty() and PetExecTest.task_log().size() == 1, "thread exit drains pending tasks before the thread can disappear: %s" % [PetExecTest.task_log()])
	other.free()
	caller.free()


func task_sources() -> void:
	var listener: Object = lowered("exec/k/maker").new()
	var bar := ProgressBar.new()
	PetExecTest.log_tasks(true)
	listener.call("start_listen", bar)
	var wait: Callable = bar.value_changed.get_connections()[0].callable
	bar.free()
	check(not wait.is_valid(), "a saved wait cannot claim a signal after its source is freed")
	listener.call("another", 1).free()
	check(PetExecTest.task_log() == PackedStringArray(["script.Maker.listen stop(reason2)"]), "the owner drains the lost source with AWAITED_FREED: %s" % [PetExecTest.task_log()])
	listener.free()


func task_delivery_failure() -> void:
	var script := lowered("exec/k/peer")
	var peer: Object = script.new()
	var mate: Object = script.new()
	var pinger := Pinger.new()
	PetExecTest.log_tasks(true)
	peer.call("start_linger", pinger, mate)
	var wait: Callable = pinger.changed.get_connections()[0].callable
	wait.call(42)
	check(PetExecTest.task_log().size() == 2 and ended("script.Peer.linger fault(CallArgs)") and ended("script.Peer.child stop(reason0)"), "a bad delivery fails the wait and drains its child: %s" % [PetExecTest.task_log()])
	check(not wait.is_valid() and mate.ready.get_connections().is_empty(), "the failed wait and its child cannot be resumed")
	peer.free()
	mate.free()


func root_threads() -> void:
	var script := lowered("exec/k/rebind")
	var caller: Object = script.new()
	var other: Object = script.new()
	PetExecTest.take_report()
	caller.call("start_linger", other)
	var worker := Thread.new()
	worker.start(func() -> void: caller.call("start_linger", other))
	worker.wait_to_finish()
	check(PetExecTest.last_report().contains("ForeignThread") and other.renamed.get_connections().size() == 1, "a second thread cannot detach a task into a live root: %s" % PetExecTest.last_report())
	other.renamed.emit()
	check(other.get("n") == 77, "the original task still runs on its own thread")
	other.free()
	caller.free()


# During free_func, a second set_script could free the same instance twice
# (6b1d992, core/object/object.cpp:1060–1062).
class Held:
	extends RefCounted
	var owner: Node
	var steps: Array

	func _notification(what: int) -> void:
		if what == NOTIFICATION_PREDELETE:
			owner.set_script(null)
			steps.append("released")


func reenter_cleanup() -> void:
	unbind_before_next_call(false)
	unbind_before_next_call(true)


func unbind_before_next_call(in_callback: bool) -> void:
	var script := lowered("exec/k/peer")
	var peer: Node = script.new()
	var other: Node = script.new()
	var steps := []
	var held := Held.new()
	held.owner = peer
	held.steps = steps
	peer.call("start_watch", held, other)
	held = null
	var observer := Pinger.new()
	observer.action = func() -> void: steps.append("called")
	if in_callback:
		var remover := Pinger.new()
		remover.action = func() -> void: peer.set_script(null)
		observer.trigger = 0
		other.call("ping", remover, observer)
	else:
		peer.set_script(null)
		other.call("poke", observer)
	check(steps == ["released", "called"], "release retired members before the next notification (in callback: %s): %s" % [in_callback, steps])
	peer.free()
	other.free()


func deep_wake() -> void:
	PetExecTest.log_tasks(true) # Clears the log, where planned_stop's child stopped.
	var peer := Node.new()
	peer.set_script(lowered("exec/k/peer"))
	var pinger := Pinger.new()
	var mate := Node.new()
	mate.set_script(peer.get_script())
	peer.call("start_linger", pinger, mate)
	var emitter := Emitter.new()
	emitter.source = pinger
	var diver := Node.new()
	diver.set_script(peer.get_script())
	diver.call("dive", 1023, emitter)
	check(ended("script.Peer.linger fault(CallDepth)") and PetExecTest.depth() == 0, "a wake at layer 1024 ends linger in a CallDepth error")
	check(ended("script.Peer.child stop(reason0)"), "linger failed, so the child stops with REQUESTED: %s" % [PetExecTest.task_log()])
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
	# The error at the site of the check, or of the request of the run time that
	# raises it.
	var failed := func(what: String, site: String, entry: String) -> void:
		check(PetExecTest.last_report() == "ProgramError: BindingTerminated at %s (script.Rebind.extends.%s)" % [site, entry], what + ": " + PetExecTest.last_report())

	other.set("n", 1)
	pinger.action = put_back
	check(caller.call("read_after", pinger, other) == null and other.get("n") == 5, "the new instance's n is 5, set by its class.attach")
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
	failed.call("starting a task through such a reference", "start_after#func_2", "start_after")
	check(other.get("n") == 5, "no task ran on the new instance")
	pinger.action = put_back
	caller.call("detach_after", pinger, other)
	failed.call("detaching a task to root(b) of such a reference", "detach_after#func_4", "detach_after")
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
	caller.call("read_now", caller)
	check(ended("script.Rebind.linger stop(reason1)"), "taking the script off stops the task in root(b) with OWNER_FREED")
	other.set_script(script)
	other.name = "renamed"
	check(other.get("n") == 5, "the task did not resume on the new binding")
	caller.free()
	other.free()


# Floats to and from the engine (tests/exec/e/engine-floats.e): Node2D's
# rotation is a float of 32 bits, Timer's wait_time one of 64
# (extension_api.json, `meta`). A Vector2 rounds to 32 bits too.
func floats() -> void:
	var drift := Node2D.new()
	drift.set_script(lowered("exec/k/engine-floats"))
	var rounded := Vector2(0.1, 0).x
	check(rounded != 0.1 and drift.call("turn", 0.1) == rounded and drift.rotation == rounded, "a method with a float of 32 bits rounds 0.1, going in and coming out: %.17f" % drift.call("turn", 0.1))
	var timer := Timer.new()
	check(drift.call("wait", timer, 0.1) == 0.1 and timer.wait_time == 0.1, "one of 64 bits keeps 0.1")
	check(drift.call("one_shot", timer, true) == true and timer.one_shot and drift.call("one_shot", timer, false) == false and not timer.one_shot, "a bool goes in and comes out as one byte")
	timer.free()

	# What the host passes is converted to the declared type (spec §6.1.2
	# 第 1 点) or refused.
	var changed := []
	# 0.0, -0.0, 1.5, 0.1, the least above 0, the greatest, both infinities, two NANs.
	# From their bits: GDScript keeps 0.0 and -0.0 as one constant.
	for bits: int in [0, 1 << 63, 0x3ff8000000000000, 0x3fb999999999999a, 1, 0x7fefffffffffffff, 0x7ff0000000000000, 0x7ff0000000000000 | 1 << 63, 0x7ff8000000000000, 0x7ff8000000000123]:
		var bytes := PackedByteArray()
		bytes.resize(8)
		bytes.encode_s64(0, bits)
		var out: Variant = drift.call("same", bytes.decode_double(0))
		if typeof(out) != TYPE_FLOAT or PackedFloat64Array([out]).to_byte_array() != bytes:
			changed.append([bits, out])
	check(changed.is_empty(), "a float goes through a method with all its bits, -0.0 and NAN too: %s" % [changed])
	var got: Variant = drift.call("same", 5)
	check(typeof(got) == TYPE_FLOAT and got == 5.0, "a float parameter takes the int 5 as 5.0")
	check(drift.call("same", 9007199254740993) == 9007199254740992.0, "and 2^53 + 1 as the nearest float")
	# Members, which the engine reads and writes as properties.
	check(drift.get("speed") == 1.5 and drift.call("pace") == 1.5, "class.attach sets the member speed to 1.5")
	drift.set("speed", 0.1)
	check(drift.get("speed") == 0.1 and drift.call("pace") == 0.1, "a float member keeps 0.1 in all 64 bits")
	drift.set("speed", 2)
	check(typeof(drift.get("speed")) == TYPE_FLOAT and drift.call("pace") == 2.0, "and takes the int 2 as 2.0")
	var said := []
	for x: Variant in [true, "3", null]:
		drift.set("speed", x)
		said.append(PetExecTest.last_report())
	check(drift.get("speed") == 2.0, "but not true, a text or null: %s" % drift.get("speed"))
	check(said == ["ProgramError: WriteRefused (member speed: float takes no bool true)", "ProgramError: WriteRefused (member speed: float takes no String 3)", "ProgramError: WriteRefused (member speed: float takes no Nil <null>)"], "and each of them is reported: %s" % [said])

	# A Vector2 is the engine's own value in a slot.
	var place := Vector2(0.1, -7.5)
	check(drift.call("place", place) == place and drift.position == place and drift.get("home") == place, "a Vector2 goes through a method, a member and the engine: %s" % drift.position)
	check(drift.call("place", Vector2i(3, -4)) == Vector2(3, -4), "a Vector2 parameter takes a Vector2i")
	drift.set("home", 3)
	check(drift.get("home") == Vector2(3, -4), "but no int: %s" % drift.get("home"))
	drift.free()
	var peer := Node.new()
	peer.set_script(lowered("exec/k/peer"))
	peer.set("n", 3.0)
	check(typeof(peer.get("n")) == TYPE_INT and peer.get("n") == 3, "an int member takes the float 3.0 as 3: %s" % peer.get("n"))
	peer.set("n", -9223372036854775808.0)
	check(peer.get("n") == -9223372036854775807 - 1, "and -2^63: %s" % peer.get("n"))
	peer.set("n", 7)
	for x: Variant in [1.5, NAN, INF, 9223372036854775808.0, true]:
		peer.set("n", x)
	check(peer.get("n") == 7, "but not 1.5, NAN, INF, 2^63 or true: %s" % peer.get("n"))
	peer.free()

	# In the tree from the first frame on, one before the other.
	drifter = Node2D.new()
	drifter.set_script(lowered("exec/k/engine-floats"))
	clock = Clock.new()
	root.add_child(drifter)
	root.add_child(clock)


# Objects that a script makes, and a script attached to one that is there
# (spec §5.1.2; tests/exec/e/maker.e): both have their members set, once.
func maker() -> void:
	var first := Node.new()
	first.set_script(lowered("exec/k/maker"))
	check(first.get("n") == 5, "attaching a script runs its class.attach")
	var second: Node = first.call("another", 8)
	check(second != null and second != first and second.get_script() == first.get_script() and second.get("n") == 8 and first.get("n") == 5, "C.new() in a script makes another object of the class: %s" % second)
	var third: Node = second.call("another", 9)
	check(third.get("n") == 9 and second.get("n") == 8, "and that one can make a third")
	third.free()
	second.free()
	first.free()


# An awaited signal that carries a float. A slider tells its value only in the
# tree (scene/gui/range.cpp:134-142; 6b1d992).
func awaited_float() -> void:
	var node := Node.new()
	node.set_script(lowered("exec/k/maker"))
	var bar := HSlider.new()
	bar.step = 0
	root.add_child(bar)
	node.call("start_listen", bar)
	check(node.get("heard") == 0.0, "listen sleeps until the slider moves")
	bar.value = 0.1
	check(node.get("heard") == 0.1, "and gets the float that value_changed carries: %s" % node.get("heard"))
	node.free()
	bar.free()


# Connected before the counters' waits, so called before them in each emission.
func on_frame() -> void:
	frames += 1
	if frames == 1:
		check(probe_held.get_reference_count() == 2, "the resumed task released its RefCounted")
		check(ended("script.Probe.wait_frame ok(1)"), "the task started before the first frame resumed at its process_frame")


# The root enters the tree after _initialize, before the first frame. Godot
# runs this before it emits process_frame (scene/main/scene_tree.cpp:701, 714;
# 6b1d992).
func _process(_delta: float) -> bool:
	# A script error ends the function it is in, and with it the way to the end below.
	if Engine.get_process_frames() > 600:
		printerr("FAIL a script error above kept the checks from their end")
		quit(1)
		return false
	if frames == 0:
		start_waits()
		engine_call()
		awaited_float()
		deep_ready()
		check(named.get("new") == 2, "s06's _ready sets new to create(), 2: %s" % named.get("new"))
		named.free()
		check(counter_node.get("count") == 0 and not ended("script.Counter.tick ok()"), "_ready started tick, which sleeps until the first frame")
		freed_counter.free()
	if frames == 1:
		check(ended("script.Counter.tick stop(reason1)"), "freeing a node stops the tick it owns with OWNER_FREED")
		check(counter_node.get("count") == 2, "a frame later tick's step(10) made count 2: %s" % counter_node.get("count"))
		check(clock.delta >= 0.0 and drifter.get("last") == clock.delta, "the engine calls _process(delta) with the frame's delta: %s" % drifter.get("last"))
		check(drifter.rotation == Vector2(clock.delta, 0).x, "_process turns its node by it: %s" % drifter.rotation)
	if frames >= 10:
		print("%d failed" % failures)
		quit(failures)
	return false
