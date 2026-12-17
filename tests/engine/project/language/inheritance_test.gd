extends Node

# Inheritance between classes of this language, run by language_test.gd.

var failures := 0

func check(ok: bool, what: String) -> void:
	if not ok:
		failures += 1
		printerr("inheritance: FAILED: ", what)

func collect(value, results: Array) -> void:
	results.append(await value)

func readied(node, again: Callable) -> String:
	node.trace = ""
	again.call()
	return node.trace + str(node.leaf_ready)

func run(_errors) -> int:
	var scene: PackedScene = load("res://language/inherit_leaf.tscn")
	var node = scene.instantiate()
	check(node.trace == "BCLIJ", "base-to-leaf members then nearest user constructor")
	add_child(node)
	check(node.trace == "BCLIJERSVYZ", "inherited connection and onready before explicit ready chain")
	check(node.target == node.get_node("Target"), "inherited non-null export restored")
	check(node.target_hidden(), "$Target of the base scene, changed by the inherited scene")
	check(node.read() == 14 and node.callback().call() == 14, "virtual self calls and inherited method values")
	node.bump()
	check(node.read() == 15, "subclass accesses protected inherited member")
	check(not node.freed_forward(), "super forwarding does not access a freed object")
	var caller := InheritCaller.new()
	check(node.dispatch() == 5 and caller.call_map(node) == 5, "virtual default dispatch and optional native-slot conversion")
	check(node.map(4) == 7 and caller.convert(node, node.target) == node.target, "extra default and parameter/return variance, through an override of a pub method that GDScript calls by name without writing pub (spec §4.2)")
	check(node.level() == 3 and node.call("level") == 3, "GDScript calls by name an override of an override of a pub method, neither writing pub (spec §4.2)")
	check(node.option_layers() == [true, true, true], "an override whose parameter has one more Option, or whose result one fewer, keeps the layer as a Some (spec §3.14)")
	var narrowed: Array = node.narrowed_layers()
	check(narrowed == ["Some(None)", "Some(Some(5))", "Some(Some(None))", "Some(None)", "Some(None)", "Some(None)", "Some(None)"], "an override whose result has fewer Options inside an Option, or whose parameter more, of an int, a struct or a function type, keeps each layer, called through the base and as a method value (spec §3.14, §4.2): %s" % [narrowed])
	var again := [readied(node, node.ready_again), readied(node, caller.ready_other.bind(node)), readied(node, node.ready_by_value), readied(node, node.ready_value()), readied(node, node.ready_base)]
	check(again == ["RSVYZ3", "RSVYZ3", "RSVYZ3", "RSVYZ3", "YZ3"], "_ready() called on self, on another object and through a method value, also by the engine, first runs the @onready initializers of the leaf's whole chain once, and super._ready() none, also from a class without _ready(): %s" % [again])
	check(node is InheritBase and node is InheritChild and node is InheritLeaf, "engine script ancestry")
	check(caller.cast_node(node) == node and caller.test_node(node), "Pet casts and type tests")
	var typed: Array[InheritBase] = [node]
	check(typed[0] == node, "typed array accepts a derived script")
	var results: Array = []
	collect(caller.wait(node), results)
	var handle = caller.keep(node, node.target)
	var objects: Array = []
	collect(caller.consume(handle), objects)
	node.tick.emit()
	check(node.trace.ends_with("T"), "derived-only callback accepts an inherited self signal")
	check(results == [5], "inherited suspended method resumes with virtual dispatch")
	check(objects == [node.target], "covariant async result crosses a Task entry")
	node.trace = ""
	node.notification(777)
	check(node.trace == "NM", "notification base-to-derived")
	node.trace = ""
	node.notification(777, true)
	check(node.trace == "MN", "notification derived-to-base")
	node.trace = ""
	node.defer()
	await get_tree().process_frame
	await get_tree().process_frame
	check(node.frames > 0, "inherited engine virtual enables processing")
	check(node.trace == "O", "a method the base names in call_deferred() runs, overridden, on a derived instance")
	node.free()
	return failures
