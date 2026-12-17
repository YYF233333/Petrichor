extends Node

# Runs compiled code of the first language subset (architecture §5 step 3),
# then the checks of coroutines, default values and inheritance:
#   godot --headless --path . res://language/language.tscn

const ErrorLog := preload("res://error_log.gd")
# Begins what a check says when it checks what only this language does: a
# program error, its text or what follows from it, or a rule that GDScript
# does otherwise. Converted back, a script does what GDScript does there,
# so the reverse group (run.py) does not compare it.
const OWN := "(own) "
const LAMBDA_EACH_ERROR := "lambda_check.pet:427: Argument \"l\" of run_each(): expected Array[func(RefCounted) -> String], found (func(Resource) -> String)? at index 0."

var failures := 0
var errors := ErrorLog.new()

signal relayed(items: Array)


func _relay(_bound: int) -> int:
	relayed.emit([1])
	return 7


func _check(condition: bool, what: String) -> void:
	if condition:
		print("language: ok: ", what)
	else:
		failures += 1
		printerr("language: FAILED: ", what)


# The errors reported since the last call are exactly `expected`, which names
# the program error each call raised (spec §8.1).
func _check_errors(expected: Array[String], what: String) -> void:
	var mismatch := errors.compare(expected, "language")
	_check(mismatch.is_empty(), what if mismatch.is_empty() else "%s: %s" % [what, mismatch])


func _ready() -> void:
	OS.add_logger(errors)
	var c: LanguageCheck = LanguageCheck.new()
	add_child(c)
	_first_subset(c)
	var v: ValuesCheck = ValuesCheck.new()
	var texture := ImageTexture.create_from_image(Image.create(2, 3, false, Image.FORMAT_RGBA8))
	v.texture = texture
	add_child(v)
	_exports_before_ready(v)
	_must_assign()
	_late()
	_values(c, v, texture)
	_strings()
	var target := TargetCheck.new()
	var plain_node := Node.new()
	_interfaces(v, target, plain_node)
	_accessors()
	_async_setters()
	_match_and_payloads(c)
	_typed_by_classes(v, target, plain_node)
	_detached_self(v)
	_direct_calls(v, target, plain_node)
	_division_by_zero(c)
	_autoloads(c)
	_onready()
	_freed_references()
	_gdscript_classes(c)
	_structs()
	_releases()
	_containers()
	await _frames_and_freeing(c)
	_owner_requirement()
	_parent_requirement()
	_constants()
	_static_methods()
	_iteration()
	_lambdas()
	_boxes()
	_inner_classes()
	_static_variables()
	_variants()
	_init_parameters()
	_property_hooks()
	_annotations()
	_abstract()

	_check(var_to_str(_number_uses(3)) == var_to_str(_number_uses(3.0)), "the uses after which a migration lets an int join a float give for 3 what they give for 3.0")

	_gdscript_static_view()
	_struct_exports()
	_error_names()

	for test: GDScript in [preload("res://language/coroutines_test.gd"), preload("res://language/defaults_test.gd"), preload("res://language/inheritance_test.gd"), preload("res://language/rest_test.gd")]:
		var part: Node = test.new()
		add_child(part)
		failures += await part.run(errors)
		part.queue_free()

	_check_errors([], "no other errors")
	OS.remove_logger(errors)
	print("language: %d failure(s)" % failures)
	get_tree().quit(1 if failures > 0 else 0)


func _first_subset(c: LanguageCheck) -> void:
	_check(c.from_init == 10, "_init() runs after the member initializers")
	_check(c.property_can_revert("offset") and c.property_get_revert("offset") == Vector2(400, 0), "the inspector reverts a member to its constant initializer")
	c.set("items", c.property_get_revert("items"))
	c.get("items").append(3)
	_check(c.get("items") == [1, 2, 3] and c.property_get_revert("items") == [1, 2], "an array a member reverts to is its own")
	_check(c.property_can_revert("level") and c.property_get_revert("level") == 0, "a member without an initializer reverts to its type's default")
	_check(c.add(2, 3) == 5, "int arithmetic")
	_check(c.divide(7, 2) == 3, "int division truncates (spec §5.1)")
	_check(c.scale(3) == 6.0, "an int argument is accepted for a float parameter")
	_check(c.sum_odd_to(6) == 9, "while, if and continue")
	_check(c.count_to(10) == 4 and c.count_to(4) == 3 and c.count_to(-1) == 0, "for over an int, with continue and break")
	_check(c.sign_of(-3) == -1 and c.sign_of(4) == 1 and c.neither(false, false) and not c.neither(true, false), "conditional expressions, ! and ;")
	var received := []
	c.counted.connect(func(total): received.append(total))
	c.emit_count(5)
	_check(c.has_signal("counted") and received == [5], "a signal of the class, connected from GDScript and emitted")
	var add_method: Callable = c.add
	var toggle := Button.new()
	toggle.toggled.connect(c.choose_if)
	toggle.toggled.emit(true)
	toggle.free()
	_check(add_method.call(2, 3) == 5 and c.chosen == 4 and c.get("summed") == null, "a pub method reads as a Callable, which GDScript calls and connects; one without pub is not reached by name (spec §10.5)")
	_check(c.describe(-1) == "negative" and c.describe(0) == "zero" and c.describe(4) == "positive", "elif chains and early returns")
	_check(c.fib(15) == 610, "recursive calls")
	_check(c.truncate(2.7) == 2 and c.truncate(-2.7) == -2, "int() truncates toward zero")
	_check(c.wrap() < 0, "int arithmetic wraps around")
	_check(c.both(true, false) and not c.both(true, true), "and, or and not")
	var chosen: Array[int] = []
	for args in [[true, false], [false, true], [false, false]]:
		c.choose(args[0], args[1])
		chosen.append(c.chosen)
	_check(chosen == [1, 2, 3], "a void function that ends with if/elif/else returns from each branch")
	c.chosen = 0
	c.choose_if(false)
	var skipped_if := c.chosen
	c.choose_if(true)
	var taken_if := c.chosen
	c.choose_in_loop(false)
	var skipped_loop := c.chosen
	c.choose_in_loop(true)
	_check(skipped_if == 0 and taken_if == 4 and skipped_loop == 4 and c.chosen == 5, "a void function that ends with an if without else, or with a loop, returns either way")
	var literals := c.literals()
	_check(typeof(literals[0]) == TYPE_STRING_NAME and literals[0] == &"idle" and typeof(literals[1]) == TYPE_NODE_PATH and literals[1] == ^"c/d", "&\"…\" is a StringName and ^\"…\" a NodePath")
	_check(typeof(literals[2]) == TYPE_STRING and literals[2] == "a" and typeof(literals[3]) == TYPE_STRING_NAME and literals[3] == &"b", "a string literal is built as the string type it goes to")
	_check(literals.slice(4, 7) == [true, true, 2], "a StringName literal compares with a String, names a method, and converts to NodePath")
	# As GDScript reads the same line, which keeps the \n of a CRLF break (spec §2.2).
	_check(literals[7] == "é😀\
" + r"\n", "escapes, a line continued in a string, and a raw string")
	_check(c.state_of(&"idle") == "idle" and c.state_of(&"run") == "moving" and c.state_of(&"walk") == "moving" and c.state_of(&"jump") == "other", "match over a StringName")
	_check(c.children() == 0, "engine methods called on self")
	c.add_child(Node.new())
	_check(c.children() == 1, "engine calls see the current state")
	c.speed = 0.5
	_check(c.scale(3) == 1.5, "a member set from GDScript")


func _exports_before_ready(v: ValuesCheck) -> void:
	var unready: ValuesCheck = ValuesCheck.new()
	add_child(unready)
	_check_errors(["values_check.pet:139: \"texture\" has not been assigned before ready. Assign it on every path of _init(), set it in the scene, or pass it to new(texture = ...) or instantiate(texture = ...), so that the compiler checks it."], "the program error names the export that was not assigned, and the ways to assign it that the compiler checks, the scene among them")
	_check(v.readied and not unready.readied, "a node that becomes ready without an export it must be assigned stops before _ready()")
	unready.queue_free()


# Members that must be assigned and are not exported (spec §6.2, §6.4).
func _must_assign() -> void:
	var given := MustAssignCheck.new()
	given.target = self
	given.hit = {"damage": 3}
	add_child(given)
	var unassigned := MustAssignCheck.new()
	unassigned.target = self
	add_child(unassigned)
	_check_errors(["must_assign_check.pet:10: \"hit\" has not been assigned before ready. Assign it on every path of _init(), or pass it to new(hit = ...) or instantiate(hit = ...), so that the compiler checks it."], "a node made without a member its creator must assign stops when it becomes ready, and the error names the ways the compiler checks, but not the scene")
	_check(given.readied and given.damage() == 3 and not unassigned.readied, "members the creator assigned are there when the node is ready")
	var unread := MustAssignCheck.new()
	unread.damage()
	unread.free()
	_check_errors(["must_assign_check.pet:17: \"hit\" has not been assigned."], "reading a member before it is assigned is a program error")
	var creator := MustAssignCreator.new()
	add_child(creator)
	_check(creator.made() == [7, 8, true, true], "new(...) and instantiate(...) assign the members given by name before the node is ready")


# @late members and static variables (spec §6.3).
func _late() -> void:
	var late := LateCheck.new()
	add_child(late)
	late.target_name()
	late.shared_name()
	late.set("target", null)
	_check_errors(["late_check.pet:16: \"target\" has not been assigned.", "late_check.pet:19: \"LateCheck.shared\" has not been assigned."], OWN + "reading an @late member or static variable before it is assigned is a program error that names it, and the node becomes ready without it")
	_check(late.aim(self) == name and late.shared_name() == name and late.gradient == null, "an @late member reads once code assigns it; GDScript reads null before")
	late.target = late
	late.set("target", null)
	_check_errors(["late_check.pet:6: \"target\" was not written: expected Node, found None."], OWN + "null from the engine onto an assigned @late member is a program error")
	_check(late.target_name() == late.name, OWN + "an @late member takes another value, and keeps it when null is refused")
	late.queue_free()
	var late_stored: LateCheck = load("res://language/late.tscn").instantiate()
	_check(late_stored.gradient is Gradient, "a scene that stores an @late export assigns it")
	late_stored.free()


func _values(c: LanguageCheck, v: ValuesCheck, texture: ImageTexture) -> void:
	_check(v.ready_notifications == 1, "_notification() receives the engine's notifications, named by their bare names (spec §4.1)")
	_check(str(v) == "ValuesCheck 1", "str() gives what _to_string() returns")
	var made := ResourceCheck.new()
	_check(made.resource_name == "made" and made.get_reference_count() == 1, "a RefCounted of this language uses self in _init() and is held once")
	var half_made := InitCheck.new()
	_check_errors(["init_check.pet:7: Division by zero."], OWN + "the program error of the member initializer")
	_check(half_made == null, OWN + "a program error in a member initializer ends the construction before _init(), and GDScript's new() gives null (spec §6.1)")
	var endless := EndlessDefault.new()
	_check_errors(["endless_default.pet:8: Stack overflow: more than 1024 calls deep. Check for infinite recursion."], OWN + "the program error of a field's default that constructs its struct again")
	_check(endless == null, OWN + "a field's default that constructs its struct again recurses until the calls nest past 1024, a program error (spec §3.6, §8.1)")
	var ordered := OrderCheck.new()
	_check(ordered.seen == 0 and ordered.later == 9 and ordered.written == 1 and ordered.overwritten == 3, "member initializers run in declaration order, literals among them")
	_check(v.scaled(2) == Vector3(2, 4, 6), "Vector3 * float through the engine's operator")
	_check(is_equal_approx(v.length_of(3, 4), 5.0), "a constructor and a method of a built-in type")
	_check(v.up_plus(Vector3(1, 0, 0)) == Vector3(1, 1, 0), "a constant of a built-in type")
	_check(v.negated() == Vector3(-1, -2, -3), "a unary operator of a built-in type")
	v.position = Vector3(0, 1, 0)
	v.lift(0.5)
	_check(v.position == Vector3(0, 1.5, 0), "position.y += writes the property back")
	_check(v.field_write() == Vector3(1, 5, 2), "members of a local value")
	_check(v.interpolate(0.5) == Vector3(0.5, 1, 1.5), "lerp typed by its arguments (spec §10.3)")
	_check(v.clamp_int(15) == 10 and v.clamp_int(-1) == 0, "clamp of int stays int")
	_check(v.cosine(0) == 1.0, "a typed utility function")
	var rng := RandomNumberGenerator.new()
	rng.seed = 42
	_check(v.seeded(42) == rng.randf_range(0.0, 1.0), "an object member made with new(), its property and its method")
	_check(v.same(Vector3.ONE, Vector3.ONE) and not v.same(Vector3.ONE, Vector3.ZERO), "== of a built-in type")
	_check(v.node_name() == v.name, "a StringName property")
	v.name = &"petrichor_leak_probe"
	_check(v.read_name(5) == 5, "a slot overwritten in a loop")
	_check(v.maybe(null) == 1 and v.maybe(v) == 1, "a T? parameter accepts null and an object")
	# The engine returns a null object as an OBJECT Variant, not as null.
	var no_node = get_node_or_null("missing")
	# A failed entry check is a program error, and the caller gets the default
	# value (spec §8.1, §10.1).
	var refused = v.callv("takes_node", [no_node])
	_check_errors(["values_check.pet:67: Argument \"n\" of takes_node(): expected Node3D, found None."], "the program error names the parameter, its type and what it got")
	_check(typeof(no_node) == TYPE_OBJECT and refused == 0 and v.takes_node(v) == 1, "a T parameter refuses a null object from the engine")
	_check(v.itself() == v, "self is the instance")
	var unwrapped_none = v.unwrapped(null)
	_check_errors(["values_check.pet:72: unwrap() found None."], "the program error of unwrap()")
	var wrong_type = v.callv("unwrapped", ["4"])
	_check_errors(["values_check.pet:71: Argument \"x\" of unwrapped(): expected int?, found String."], "the program error of a String for an int? parameter")
	_check(v.unwrapped(4) == 4 and unwrapped_none == 0 and wrong_type == 0, "an int? parameter takes an int or null, and unwrap() of None is a program error")
	_check(v.optional_name(true) == "petrichor" and v.optional_name(false) == null, "a String? result is a String or null")
	var plain := Node.new()
	var freed := Node3D.new()
	freed.free()
	_check(v.as_node3d(v) == v and v.as_node3d(plain) == null and v.callv("as_node3d", [freed]) == null, "as gives None for another class and for a freed object")
	plain.free()

	var ints: Array[int] = [1, 2, 3]
	var floats: Array[float] = [1.0]
	var untyped_refused = v.callv("array_sum", [[1, 2]])
	var other_type_refused = v.callv("array_sum", [floats])
	_check_errors(["values_check.pet:87: Argument \"values\" of array_sum(): expected Array[int], found Array.", "values_check.pet:87: Argument \"values\" of array_sum(): expected Array[int], found Array[float]."], "the program errors give the array types")
	_check(v.array_sum(ints) == 6 and untyped_refused == 0 and other_type_refused == 0, "an Array[int] parameter takes only an array typed with int")
	var named: Array[Node] = [v, c]
	_check(v.names_of(named) == "%s%s" % [v.name, c.name], "for over an Array[Node]")
	named.append(null)
	var with_null = v.names_of(named)
	_check_errors(["values_check.pet:96: Expected Node, found None."], "the program error of the null element")
	_check(with_null == "", "a null element of Array[Node] is a program error when it is read")
	var subclass_typed: Array[RestCheck] = []
	v.callv("names_of", [subclass_typed])
	_check_errors(["values_check.pet:93: Argument \"nodes\" of names_of(): expected Array[Node], found Array[RestCheck]."], "an array typed with a subclass is refused, as containers do not vary with their element type (spec §3.14)")
	_check(v.queue_demo() == "a1", "pop_front() of Array[String] gives a String?")
	var out_of_bounds = v.element(ints, 3)
	var no_part = v.part("a", 2)
	_check_errors(["values_check.pet:107: Index 3 is out of bounds (size 3).", "values_check.pet:113: Index 2 is out of bounds (size 1)."], "the program errors give the index and the size")
	_check(v.element(ints, 0) == 1 and v.element(ints, -1) == 3 and out_of_bounds == 0, "an index out of bounds is a program error; a negative one counts from the end")
	var holder := Node.new()
	holder.add_child(Node.new())
	var area := Area2D.new()
	var layered := Node2D.new()
	var past_int32 = v.child_at(holder, 2147483648)
	v.set_layer(area, -1)
	v.set_z(layered, -2147483649)
	_check_errors(["values_check.pet:246: 2147483648 is out of range for the engine's int32.", "values_check.pet:252: -1 is out of range for the engine's uint32.", "values_check.pet:249: -2147483649 is out of range for the engine's int32."], "the program errors give the value and the engine's integer type")
	_check(past_int32 == null and v.child_at(holder, 0) == holder.get_child(0), "an int beyond int32 passed to an int32 parameter is a program error")
	_check(area.collision_layer == 1 and layered.z_index == 0, "a value out of range written to a uint32 or an int32 property is a program error and leaves it unchanged")
	v.set_layer(area, 4294967295)
	v.set_z(layered, 7)
	_check(area.collision_layer == 4294967295 and layered.z_index == 7, "values within range reach the engine")
	var seeded := RandomNumberGenerator.new()
	seeded.seed = 5
	v.raise_z(layered, 2147483647)
	v.set_seed(seeded, -1)
	_check_errors(["values_check.pet:287: 2147483654 is out of range for the engine's int32."], "a compound assignment is checked too")
	v.raise_z(layered, 1)
	_check(layered.z_index == 8 and seeded.seed == -1, "a value out of range is not written; one within range is, and a uint64 passes bitwise (spec §10.6)")
	var preloaded := v.preloaded()
	_check(preloaded[0] is CompressedTexture2D and preloaded[1] is Gradient and preloaded[2] == "made", "preload() of an imported file, a resource and a resource with a script of this language")
	for node in [holder, area, layered]:
		node.free()
	var to_pop: Array[int] = [1, 2, 3]
	var empty_ints: Array[int] = []
	var last: int = v.popped(to_pop, -1)
	var past_end = v.popped(to_pop, 2)
	var from_empty = v.popped(empty_ints, 0)
	_check_errors(["values_check.pet:110: Index 2 is out of bounds (size 2).", "values_check.pet:110: Index 0 is out of bounds (size 0)."], "the program errors of pop_at()")
	_check(last == 3 and past_end == 0 and from_empty == 0 and to_pop == [1, 2], "pop_at() gives T, and an index out of bounds is a program error, also on an empty array")
	_check(v.part("a,b,c", 1) == "b" and no_part == "", "PackedStringArray from split() with its default arguments")
	_check(v.players.is_typed() and v.players.get_typed_class_name() == &"Node3D", "a member of type Array[Node3D] starts as an empty typed array")
	var missing_resource = v.loaded("res://language/missing.tres")
	_check_errors(["Cannot open file 'res://language/missing.tres'.", "Failed loading resource: res://language/missing.tres.", "Error loading resource: 'res://language/missing.tres'."], "a resource that does not exist is the engine's to report")
	_check(v.loaded("res://language/nodes.tscn") is PackedScene and missing_resource == null, "load() with a path known at run time")
	_check(v.loaded_scene() == "from the scene", "load() of a literal path is typed by the scene it loads")
	_check(v.pressed() == false, "a method of the Input singleton")
	# The engine frees some singletons after it has closed the library: the
	# run ends in a crash if one still has a binding of it.
	for singleton in Engine.get_singleton_list():
		v.is_node(Engine.get_singleton(singleton))
	_check(v.ticks() > 0, "a method of the Time singleton, and every engine singleton taken as an Object")
	var listed_properties := {}
	for property in v.get_property_list():
		listed_properties[property.name] = property
	_check(listed_properties.has("Tuning") and listed_properties["Tuning"].usage == PROPERTY_USAGE_SUBGROUP, "@export_subgroup shows a heading in the inspector")
	_check(listed_properties["tuning"].hint == PROPERTY_HINT_RANGE and listed_properties["tuning"].hint_string == "0.0,10.0,0.5", "@export_range gives the range hint")
	_check(listed_properties["texture"].hint == PROPERTY_HINT_RESOURCE_TYPE and listed_properties["texture"].hint_string == "Texture2D", "an exported resource is picked from resources")
	var detached := ValuesCheck.new()
	var unassigned_size = detached.texture_size()
	_check_errors(["values_check.pet:142: \"texture\" has not been assigned."], "the program error names the export that is read")
	detached.texture = texture
	_check(unassigned_size == Vector2() and detached.texture_size() == Vector2(2, 3) and v.texture_size() == Vector2(2, 3), "reading an export that was not assigned is a program error")
	var detached_root = detached.tree_root_name()
	# The engine reports the missing tree too, as for GDScript.
	_check_errors(["Parameter \"data.tree\" is null.", "values_check.pet:169: Expected SceneTree, found None."], "the program error of get_tree() outside the tree")
	detached.free()
	_check(v.tree_root_name() == &"root" and detached_root == &"", "get_tree() is T, and a program error outside the tree")
	_check(v.captured() == Input.MOUSE_MODE_CAPTURED, "an integer constant of an engine class")
	var deep = v.recurse(0)
	_check_errors(["values_check.pet:146: Stack overflow: more than 1024 calls deep. Check for infinite recursion."], "the program error of infinite recursion")
	_check(deep == 0, "infinite recursion is a program error, not a crash")
	_check(v.asserted(true, true) == 0, "a passing assert does not evaluate its message (spec §8.3)")
	v.asserted(false, true)
	v.asserted(false, false)
	_check_errors(["values_check.pet:306: Assertion failed: not ok", "values_check.pet:307: Assertion failed."], "a failed assert is a program error in debug builds")
	_check(v.messages == 1, "a failed assert evaluates its message")
	var hooked: Label = load("res://language/label_hook.gd").new()
	var control := Control.new()
	var mesh_holder := MeshInstance3D.new()
	_check(v.property_accessors(hooked, control, mesh_holder) == "direct 4.0 true" and hooked.get_text() == "direct" and hooked.hooked == ["by name"] and control.get_offset(SIDE_LEFT) == 4.0 and mesh_holder.get_mesh() is BoxMesh, "engine properties go through their getter and setter, and a script's _set only takes by-name access (spec §10.5)")
	hooked.free()
	control.free()
	mesh_holder.free()
	_check(v.conversions(2, "42", &"name") == "[true, false, 42, 0, 1.5, \"name\", 5]", "bool(), int() and String() of other than a number are the engine's constructors (spec §3.14)")
	_check(v.assignment_order() == "[[0, 0], [10, 10]]", "an assignment evaluates its right side, then its place's indexes, also a compound one (spec §3.6)")
	v.slot = 0
	v.assign_out_of_bounds()
	_check_errors(["values_check.pet:350: Index 0 is out of bounds (size 0)."], "the program error of an index out of bounds in an assignment's place")
	_check(v.slot == 1, "an error in an assignment's place comes after its right side ran (spec §3.6)")
	var constants: Array[float] = v.gdscript_constants()
	_check(constants.slice(0, 3) == [PI, TAU, INF] and is_nan(constants[3]) and v.hidden_pi() == 3, "PI, TAU, INF and NAN are GDScript's, and a declaration hides them")
	_check(v.gdscript_functions() == [2, 4, 2, 1, 3, "é", 233, "gdscript_functions", 362, true, false], "len(), char(), ord(), get_stack() and is_instance_of() give what GDScript's give (spec §2.6)")
	var misused := [v.ord_of("ab"), v.char_of(-1)]
	_check_errors(["values_check.pet:368: ord() takes one character, found a String of length 2.", "values_check.pet:371: -1 is out of range for the engine's char32."], "ord() of other than one character and char() of a code that is no char32 are program errors")
	_check(misused == [0, ""], "the program errors end the callers")
	var heir := RestChild.new()
	var heir_base: Script = load("res://language/rest_check.pet")
	_check(v.instance_of([heir, RefCounted.new(), null, 3], heir_base) == [false, true, false, false, false] and v.instance_of([heir], heir.get_script()) == [false, true], "is_instance_of() of a Script value: the script or one it extends, never of a freed object, None or other values (spec §2.6)")
	_check(v.instance_of([self, heir], get_script()) == [false, true, false] and v.instance_of([heir, self], GDScript.new()) == [false, false, false], "is_instance_of() of a GDScript script, and of a script without a path, which is only itself")
	_check(v.freed_type_object() == [true, true, true, false, false], "is_instance_of() of TYPE_OBJECT is true of a freed object, as typeof() tells, and of a class name false")
	heir.free()
	_check(v.variant_sides() == [TYPE_STRING_NAME, TYPE_NIL, "a", 3, false], "a typed container keeps Variant as its keys or values, which the engine leaves untyped (spec §3.13)")
	_check(v.engine_enum_names() == ["EASE_OUT", Tween.EASE_IN_OUT, MOUSE_BUTTON_RIGHT, 3], "the name of an engine's enum as a value gives its names and values (spec §3.7)")
	_check(v.dynamic_names("add_dynamic", &"dynamic_done") == [2, &"dynamic_done", &"add_dynamic"], "Callable(object, name) and Signal(object, name) with a name known only at run time (spec §10.4)")
	var gone_node := Node.new()
	gone_node.free()
	_check(v.name_or_dash(null) == "-" and v.name_or_dash(v) == str(v.name) and v.callv("name_or_dash", [gone_node]) == "-", "== None narrows, and a freed object is None in T?")
	var motion := InputEventMouseMotion.new()
	motion.relative = Vector2(3, 0)
	_check(v.relative_x(motion) == 3.0 and v.relative_x(InputEventKey.new()) == 0.0, "is narrows, also on the right of and")
	_check(v.doubled(4) == 8 and v.doubled(null) == -1, "an int? narrowed to int")
	_check(v.incremented(4) == 5 and v.incremented(null) == null, "a compound assignment to a narrowed int?")


func _interfaces(v: ValuesCheck, target: TargetCheck, plain_node: Node) -> void:
	_check(v.hit(target, 2.5) and v.hit(target, 1) and not v.hit(plain_node, 1) and v.taken_by(target) == 3.5, "is with an interface of another script, and its method")
	var placed := TargetCheck.new()
	_check(v.shift(placed, Vector2(2, 3)) == 1.5 and placed.position == Vector2(2, 3), "interface properties: a member of this language and an engine property")
	_check(placed.engine_typed() == "true true", "an engine property has its getter's type, a resource's class and an enum")
	placed.free()


func _accessors() -> void:
	var accessors := AccessorCheck.new()
	_check(accessors.speed == 1.0 and accessors.writes == 0 and accessors.doubled == 6 and accessors.named == -1, "initializers write the field, and reads go through the getter")
	_check(accessors.had_script, "the initializers of new() run with the script on the object, as in GDScript (spec §6.1)")
	accessors.speed = -2.0
	accessors.set("named", 5)
	_check(accessors.speed == 0.0 and accessors.writes == 1 and accessors.named == 104, "writes from the engine go through the setter")
	accessors.inside()
	_check(accessors.speed == 0.0 and accessors.writes == 2 and accessors.doubled == 14 and accessors.named == 100, "within the class, accessors run, and in their own the name is the field")
	accessors.free()


# An async setter (spec §4.4, §6.5).
func _async_setters() -> void:
	var titled := AccessorCheck.new()
	titled.title = "a"
	titled.set("title", "b")
	_check(titled.synced == ["start a", "start b"] and titled.title == "", "a write before ready goes on where the async setter first waits")
	add_child(titled)
	_check(titled.synced == ["start a", "start b", "ready", "set a", "set b"] and titled.title == "b", "the setters go on in order once ready is emitted, after _ready, and the last value stays")
	titled.title = "c"
	_check(titled.synced.back() == "set c" and titled.title == "c", "a write after ready runs the whole setter")
	titled.free()
	var stored: AccessorCheck = load("res://language/accessor_scene.tscn").instantiate()
	_check(stored.synced == ["start stored"], "a value stored in a scene starts the setter")
	_check(stored.had_script, "the initializers of a scene's node run with the script on the object, as in GDScript (spec §6.1)")
	add_child(stored)
	_check(stored.synced == ["start stored", "ready", "set stored"] and stored.title == "stored", "the setter of a value stored in a scene goes on once ready")
	stored.free()
	var never_ready := AccessorCheck.new()
	never_ready.title = "gone"
	never_ready.free()
	_check_errors([], "a node freed before ready cancels its setter silently")


func _match_and_payloads(c: LanguageCheck) -> void:
	_check(c.classify("middle", 0) == "center" and c.classify("bottom", 0) == "b:bottom" and c.classify("x", 0) == "zero" and c.classify("x", 2) == "small" and c.classify("x", 101) == "big" and c.classify("x", 50) == "other", "match: literals, commas, var with when, and _")
	var bound_before: String = c.classify("x", 7)
	c.bounds = Vector2i(50, 0)
	_check(bound_before == "bound" and c.classify("x", 7) == "other" and c.classify("x", 50) == "bound", "match: a pattern read when the match runs")
	var touch: Array[StringName] = [&"touch", &"zoom"]
	var pad: Array[StringName] = [&"pad", &"a", &"b"]
	var alone: Array[StringName] = [&"touch"]
	var alive: Dictionary[String, int] = {"hp": 3, "mp": 1}
	var dead: Dictionary[String, int] = {"hp": 0, "mp": 1, "sp": 2}
	var without_mp: Dictionary[String, int] = {"hp": 3, "sp": 1}
	var always := ["move (1.0, 2.0, 3.0)", "one"]
	_check(c.shapes(touch, alive) == ["touch zoom", "hp 3, mp"] + always and c.shapes(pad, dead) == ["pad", "dead"] + always and c.shapes(alone, without_mp) == always, "array and dictionary patterns: of the size unless .., item by item, and a key alone")
	_check(c.widened() == [3.0, 3.0], "the integer vectors widen to float ones, also into a function value's parameter")
	_check(c.commands() == [["idle", "move (1.0, 2.0, 3.0)", "x 2", "attack"], true, true, true, true], "enums with payloads: made, matched, compared, ordered and kept in containers")
	var attack := {"$variant": "ATTACK", "power": 4, "label": "y", "extra": 0}
	_check(c.passed(attack) == {"$variant": "ATTACK", "power": 4, "label": "y"} and c.passed({"$variant": "IDLE"}) == {"$variant": "IDLE"}, "an enum with payloads goes through the engine as a Dictionary with \"$variant\"")
	_check(c.doubled(null) == -1 and c.doubled(0) == 0 and c.doubled(5) == 10, "match over T?: None, Some(value) and var bound to the value inside")
	_check(c.results() == [["ok 4", "not a number: x", "ok 3", "not a number: y"], 4, -1, 15, 40, 15, true, true, true, true, 4, null], "Result: matched, taken apart by its methods, and returned early by ?, as T? is")
	_check(c.parsed("4") == {"$variant": "Ok", "value": 4} and c.parsed("x") == {"$variant": "Err", "error": "not a number: x"} and c.result_or({"$variant": "Ok", "value": 5}) == 5 and c.result_or({"$variant": "Err", "error": "e"}) == -1, "Result goes through the engine as an enum with payloads")
	c.unwrapped_err()
	_check_errors(["language_check.pet:205: unwrap() found Err(\"not a number: x\")."], "unwrap() of Err is a program error that shows the error")
	var listed_commands := [{"$variant": "IDLE"}, {"$variant": "MOVE", "target": Vector3(1, 2, 3)}]
	_check(c.converted(3.0) == [3, null, null, null] and c.converted(3.5) == [null, "expected int, found float", null, null] and c.converted(listed_commands)[2] == 2 and c.converted({"$variant": "ATTACK", "power": 4.0, "label": "y"})[3] == {"$variant": "ATTACK", "power": 4, "label": "y"}, "try_from() decodes as a struct's field is, an int from a whole float too, or gives the entry check's message: %s" % [c.converted(3.5)])
	_check(c.options(3) == [3, 3, 6, 4, 3, 3, 3, {"$variant": "Ok", "value": 3}, {"$variant": "Ok", "value": 3}] and c.options(null) == [-1, -2, null, null, 7, 8, null, {"$variant": "Err", "error": "none"}, {"$variant": "Err", "error": "missing"}], "the methods of T?, ok_or() making a Result")
	_check(c.and_then_none(3) == 4 and c.and_then_none(9) == null and c.and_then_none(null) == null, "a lambda returning None and an int returns int? (spec §4.6)")


func _typed_by_classes(v: ValuesCheck, target: TargetCheck, plain_node: Node) -> void:
	var listed_targets: Array = v.targets(target)
	_check(listed_targets.get_typed_script() == TargetCheck and v.as_target(target) == target and v.as_target(plain_node) == null, "an array typed with a class of this language, and as to one")
	var refused_target = v.callv("taken_by", [plain_node])
	_check_errors(["values_check.pet:202: Argument \"target\" of taken_by(): expected TargetCheck, found Node."], "the program error names the class of this language by its class_name")
	_check(refused_target == 0.0, "a parameter of a class of this language refuses another object of its engine class")
	var with_target: Array[Object] = [target]
	var with_plain: Array[Object] = [plain_node]
	var refused_interface = v.callv("damage_through", [plain_node, 1.0])
	var refused_array = v.callv("count_damageable", [with_plain])
	_check_errors(["values_check.pet:235: Argument \"target\" of damage_through(): expected CombatCheck.Damageable, found Node.", "values_check.pet:239: Argument \"targets\" of count_damageable(): expected Array[CombatCheck.Damageable], found Node at index 0."], "the program errors name the interface, and the element that does not implement it")
	# Reported at the member, since a write by name, as the remote inspector's,
	# may come from no script (spec §7.5).
	v.set("damageable", plain_node)
	_check_errors(["values_check.pet:233: \"damageable\" was not written: expected CombatCheck.Damageable?, found Node."], "the program error of a write names the member, its type and what came")
	_check(refused_interface == false and v.damage_through(target, 0.0), "a parameter of an interface takes only an object that implements it")
	_check(refused_array == 0 and v.count_damageable(with_target) == 1, "an array of an interface takes only objects that implement it")
	_check(v.mortal_signal(target) == "[\"fall\"] true", "a signal an interface requires connects and emits through it, and an object of an interface is one of those it extends")
	_check(CombatCheck.new().spawned() == "Node2D", "a method that a child interface redeclares with a narrower result is called through the parent")
	_check(CombatCheck.new().fired() == [3, 5], "a call through an interface that leaves out an argument takes the implementation's default")
	_check(CombatCheck.new().fired_in_turn() == [1, 10, 1, 10], "one call through an interface reaches each implementer in turn")
	_check(CombatCheck.new().pathed() == "[(1.0, 1.0), (2.0, 2.0)]", "a packed array changed through an interface's property is written back, which an engine property's copy needs (spec §3.8)")
	_check(v.objects_found() == [true, true, true, true], "instance_from_id() and get_object() give the object, or None once it is freed")
	var orders := []
	for pair in [["apple", "banana"], ["b", "b"], ["é", "z"]]:
		var a: String = pair[0]
		var b: String = pair[1]
		orders.append(v.ordered(a, b, a == b, true) == [a < b, a <= b, a > b, a >= b, (a == b) < true, (a == b) > true])
	_check(orders == [true, true, true], "Strings, and bools by < and >, are ordered as the engine orders them (spec §5.2)")
	var vector := Vector3(1, 2, 3)
	vector[1] = 5
	var basis := Basis()
	basis[1][0] += 1
	_check(v.parts(Vector3(1, 2, 3), Basis(), 1) == [vector, basis, 5.0, 4, 0.5], "a value of a fixed size is indexed as the engine indexes it (spec §3.1)")
	var past := [v.part_at(Vector3.ONE, 3), v.part_at(Vector3.ONE, -1)]
	_check_errors(["values_check.pet:462: Index 3 is out of bounds (size 3).", "values_check.pet:462: Index -1 is out of bounds (size 3)."], "an index out of a value of a fixed size is a program error, a negative one too, as the engine refuses it")
	_check(past == [0.0, 0.0], "the program errors end the callers")
	_check(v.damageable == null, "a member of an interface refuses an object that does not implement it")
	v.damageable = target
	_check(v.damageable == target, "a member of an interface takes an object that implements it")
	var other_values := ValuesCheck.new()
	v.through_class(target)
	v.through_interface(target)
	v.through_instance(other_values)
	_check_errors(["target_check.pet:13: Division by zero.", "target_check.pet:13: Division by zero.", "values_check.pet:230: Division by zero."], "each program error is reported where it happened, in the callee")
	_check(v.after_failure == 0, "a program error in a method of another class, of an interface or of another instance ends the caller too")
	other_values.free()


# Spec §3.3: self freed or detached while its method runs.
func _detached_self(v: ValuesCheck) -> void:
	var lost_script := FreeCheck.new()
	var firing := FreeCheck.new()
	firing.fired.connect(func(): firing.set_script(null))
	var called := FreeCheck.new()
	var read_after_detach = lost_script.detach_and_read()
	var read_after_signal = firing.fire_and_read()
	var read_through_call = v.through_detached(called)
	_check_errors(["free_check.pet:22: self was freed, or lost its script, while this method ran.", "free_check.pet:34: self was freed, or lost its script, while this method ran.", "free_check.pet:22: self was freed, or lost its script, while this method ran."], OWN + "the program errors of reading a member of a detached self")
	_check(read_after_detach == 0 and lost_script.get_script() == null, OWN + "reading a member after self lost its script is a program error")
	_check(read_after_signal == 0 and firing.get_script() == null, OWN + "reading a member after a signal handler took the emitter's script is a program error")
	_check(read_through_call == 0 and v.after_failure == 0, OWN + "the same through a call from another class, which it ends too")
	var returning := FreeCheck.new()
	_check(returning.detach_and_return(21) == 42 and returning.get_script() == null, "a method that removes its script and then uses no member or self ends normally")
	for node in [lost_script, firing, called, returning]:
		node.free()


func _direct_calls(v: ValuesCheck, target: TargetCheck, plain_node: Node) -> void:
	plain_node.name = &"Plain"
	_check(v.direct_results(target, plain_node) == "[2, 4] [3] 2 true Plain", "a direct call passes a default value and returns typed arrays, options and objects")
	target.free()
	plain_node.free()
	var timer: Timer = v.start_timer()
	timer.timeout.emit()
	_check(v.timeouts == 1 and v.last_timer == timer, "a private method connected through a method value, with a bound argument")
	v.stop_listening(timer)
	timer.timeout.emit()
	_check(v.timeouts == 1 and not timer.timeout.has_connections(), "disconnect() finds the connection by an equal method value")
	var listed: Array[float] = v.literal()
	_check(listed == [1.0, 2.5] and listed.get_typed_builtin() == TYPE_FLOAT, "an array literal takes its element type from where it goes")
	v.transform = Transform3D(Basis(), Vector3(7, 0, 0))
	_check(v.origin_x() == 7.0, "a member of a member of a property")


# Spec §2.2: strings that go on to the next line have the values GDScript
# gives them, also in the copies with CRLF line breaks that run.py writes.
# The paths are literal, for the reverse group to rename.
func _strings() -> void:
	var cases := [
		["LF", load("res://language/strings_check.pet"), load("res://language/strings_reference.gd"), ["ab", "cd", "e\nf", "g\nh", "i\\\nj", "k\n\t\tl"]],
		["CRLF", load("res://language/strings_check_crlf.pet"), load("res://language/strings_reference_crlf.gd"), ["a\nb", "c\nd", "e\r\nf", "g\r\nh", "i\\\r\nj", "k\r\n\t\tl"]],
	]
	for each: Array in cases:
		var own: Array[String] = each[1].new().values()
		var reference: Array[String] = each[2].new().values()
		_check(own == reference and own == each[3], "strings that go on to the next line read as in GDScript, with %s line breaks: %s, GDScript %s" % [each[0], own, reference])


func _division_by_zero(c: LanguageCheck) -> void:
	var zero := c.divide(1, 0)
	_check_errors(["language_check.pet:20: Division by zero."], "the program error of division by zero")
	_check(zero == 0, "after a program error the caller gets the default value (spec §8.1)")
	_check(LanguageCheck.WRAPPED == Vector2i(-2147483648, -7) and c.divided(Vector2i(-2147483648, 7), Vector2i(-1, 2)) == Vector2i(-2147483648, 3) and c.remainder(Vector3i(-2147483648, 7, -7), -1) == Vector3i.ZERO and c.positive_modulo(-9223372036854775807 - 1, -1) == 0, OWN + "the minimum divided by -1 wraps in an integer vector's components and in posmod(), as for ints, in code and in constants")
	c.divided(Vector2i.ONE, Vector2i(1, 0))
	c.remainder(Vector3i.ONE, 4294967296)
	c.positive_modulo(1, 0)
	_check_errors(["language_check.pet:289: Division by zero.", "language_check.pet:292: Modulo by zero.", "language_check.pet:295: Modulo by zero."], OWN + "an integer vector divided by a component 0, or by an int that is 0 in 32 bits, and posmod() by 0 are program errors, as for ints")
	c.floored(NAN)
	c.snapped_to(INF, 1)
	_check_errors(["language_check.pet:298: Cannot convert nan to int: out of range.", "language_check.pet:301: Cannot convert inf to int: out of range."], OWN + "floori() and snappedi() of what int cannot hold are program errors, as int(x) is")


# Spec §7.3: an autoload's name is the node registered at startup.
func _autoloads(c: LanguageCheck) -> void:
	var registered := get_node("/root/Registered")
	_check(c.registered_by_path() == registered, "a literal path from the root to an autoload reaches it (spec §7.3)")
	var own_name := name
	registered.name = "Renamed"
	name = "Registered"
	_check(c.registered() == registered, "an autoload's name is the node registered at startup, also once it is renamed and another node takes its name (spec §7.3)")
	var taken = c.registered_by_path()
	_check_errors(["language_check.pet:308: Expected res://language/registered.gd, found res://language/language_test.gd."], OWN + "the program error gives the autoload's class and what the path found")
	_check(taken == null, OWN + "a literal path from the root to an autoload is typed as its class, so a node of another class at that place is a program error (spec §7.3)")
	name = own_name
	registered.name = "Registered"


func _onready() -> void:
	var nodes: Node = load("res://language/nodes.tscn").instantiate()
	var early = nodes.early_text()
	_check_errors(["nodes_check.pet:16: \"caption_label\" is read before the node is ready."], OWN + "the program error names the @onready member")
	var early_length = nodes.early_length()
	_check_errors(["nodes_check.pet:33: \"caption_length\" is read before the node is ready."], OWN + "so does one of a value type, which is never None")
	add_child(nodes)
	_check(early == "" and nodes.ready_text() == "from the scene" and nodes.early_text() == "from the scene", "@onready members are set when the node is ready, and reading one before is a program error")
	_check(early_length == 0 and nodes.early_length() == "from the scene".length(), "an @onready member of a value type is read once its initializer has run (spec §6.3)")
	var caption: Label = nodes.get_node("Caption")
	_check(nodes.caption() == "from the scene" and nodes.caption_node() == caption, "$X reads the node the scene has (spec §7.1)")
	_check(nodes.title() == "unique", "%Name reads the node the scene gives that unique name (spec §7.1)")
	nodes.set_caption("set")
	_check(caption.text == "set", "a property written through $X")
	caption.free()
	var impostor := Node.new()
	impostor.name = "Caption"
	nodes.add_child(impostor)
	var replaced = nodes.caption_node()
	impostor.free()
	var gone = nodes.caption_node()
	# The engine reports the missing node too, as for GDScript.
	_check_errors(["nodes_check.pet:25: Expected Label, found Node.", "Node not found: \"Caption\" (relative to \"/root/LanguageTest/NodesCheck\").", "nodes_check.pet:25: Expected Label, found None."], OWN + "the program errors give the class $X expects and what it found")
	_check(replaced == null and gone == null, "$X whose node has changed class or is gone is a program error")


# Spec §3.3: a T? to a freed object reads as None where it leaves the language as an object.
func _freed_references() -> void:
	var refs := FreedRefCheck.new()
	var held := Node.new()
	refs.hold(held)
	held.free()
	var orphan := Node.new()
	refs.written(orphan)
	_check(typeof(refs.returned()) == TYPE_NIL and typeof(refs.held) == TYPE_NIL and typeof(refs.get("held")) == TYPE_NIL, "a T? to a freed object reaches GDScript as None, returned or read as a member")
	var converted: Array = refs.as_variants()
	_check(converted[0] == "<Freed Object>" and converted.slice(1, 4).all(func(x): return typeof(x) == TYPE_OBJECT) and typeof(converted[4]["n"]) == TYPE_OBJECT, "converted to Variant, it keeps the freed object, as in GDScript, also in an encoded struct")
	_check(typeof(refs.listed()[0]) == TYPE_NIL, "and in an Array[Node?]")
	_check(orphan.owner == null, "and written to a property")
	refs.adopted(orphan)
	refs.owned(orphan)
	refs.appended()
	_check_errors(["freed_ref_check.pet:34: The object given to the engine was freed. It was freed at res://language/freed_ref_check.pet:33 in function 'adopted'.", "freed_ref_check.pet:39: The object given to the engine was freed. It was freed at res://language/freed_ref_check.pet:38 in function 'owned'.", "freed_ref_check.pet:45: The object given to the engine was freed. It was freed at res://language/freed_ref_check.pet:44 in function 'appended'."], "a freed object in a T is a program error as an engine argument, an engine property and an element of Array[Node]")
	_check(orphan.get_child_count() == 0 and orphan.owner == null, "and the engine does not get it")
	_check(not refs.valid(), "is_instance_valid() of a freed object in a T is false")
	_check(refs.identities() == [true, true, false, true, false, true, false], "== compares objects by ObjectID, two freed ones too, and a freed one in a T? is None (spec §5.2)")
	var matcher := FreeCheck.new()
	_check(matcher.matched_freed() == "none", "a match takes a freed object in a T? as None")
	matcher.free()
	orphan.free()
	refs.free()


# Spec §11.1: GDScript classes as reflection shows them.
func _gdscript_classes(c: LanguageCheck) -> void:
	var view := GdViewCheck.new()
	var base := GdViewBase.new()
	var child := GdViewChild.new()
	_check(view.doubled(base) == 42 and view.doubled(child) == 42, "a method of a GDScript class is called, on an instance of a GDScript subclass too")
	_check(view.faster(base) == 3.0 and base.speed == 3.0, "a member of a GDScript class is read and written")
	var scores := []
	base.scored.connect(func(points: int): scores.append(points))
	view.score(base)
	_check(scores == [7], "a signal of a GDScript class is emitted with its argument")
	_check(view.tallied(base) == 6, "a GDScript class's typed Dictionaries keep their types, as a member, a parameter and a result")
	_check(view.shared_with_gd(base) == "[9] [5]", "a packed array is the same array in GDScript, as an argument and as a member (spec §3.8)")
	base.buddy = child
	_check(view.buddy_is_child(base), "a member typed by a GDScript class holds an instance of a subclass, which is tests")
	_check(view.as_child(child) == child and view.as_child(base) == null and view.as_base(child) == child, "as names GDScript classes, and an instance of a subclass is one of its base")
	_check(view.through_classes() == [2, 10, 15, 5, 3, 1, true, 16.0, true, "res://language/preload_unit.gd", 2, 2, 16, true], "new() with the arguments of _init, static methods and constants through a class_name and a preload, of GDScript and of this language")
	_check(view.made_by_value() == 4, "new of a GDScript class as a value constructs with the arguments of _init")
	_check(view.counted(base) == [1, 2], "for over an object of a GDScript class that defines _iter_* (spec §5.7)")
	view.unit = load("res://language/preload_unit.gd").new(5)
	_check(c.unit_level(view) == 5, "another class reads a member typed by a preloaded GDScript class without a class_name (spec §2.1)")
	view.unit.free()
	view.free()
	base.free()
	child.free()


# Spec §3.6: structs, which the engine sees as Dictionaries (§10.1).
func _structs() -> void:
	var s := StructCheck.new()
	add_child(s)
	_check(s.changed() == "7 3 (5.0, 2.0) 1 member hit 7", "a field changes where its struct lives, and an assignment copies")
	_check(s.equal(3, 3) and not s.equal(3, 4) and s.equal_sources(s), "structs compare field by field, objects by identity")
	_check(s.defaults() == "0 true 0.0" and s.loop_fresh() == 13, "a struct starts at its fields' defaults, and one made in a loop has every field written anew")
	_check(s.make(3) == {"damage": 3, "point": Vector2(1, 2), "crit": false, "tag": "hit"}, "a struct reaches the engine as a Dictionary keyed by field name")
	_check(s.last_hit == {"damage": 7, "point": Vector2(5, 2), "crit": false, "tag": "member"}, "a struct member is read through reflection as a copy")
	var hit := {"damage": 7.0, "point": Vector2(), "crit": true, "source": s, "tag": "gd"}
	_check(s.damage_of(hit) == 7, "a Dictionary decodes into a struct at the entry, an int field also from a float that is an integer")
	var fractional = s.damage_of({"damage": 7.5, "point": Vector2(), "crit": true, "source": null, "tag": "gd"})
	var missing = s.damage_of({"damage": 7})
	_check_errors(["struct_check.pet:90: Argument \"hit\" of damage_of(): StructCheck.Hit.damage: expected int, found float.", "struct_check.pet:90: Argument \"hit\" of damage_of(): StructCheck.Hit.point is missing."], "the program errors name the field that does not decode")
	_check(fractional == 0 and missing == 0, "a Dictionary without a field or with a field of another type is refused")
	_check(s.maybe_damage() == -1, "a struct T? starts at None")
	s.maybe = hit
	_check(s.maybe_damage() == 8 and s.maybe["damage"] == 8 and s.maybe["source"] == s, "a struct T? is written back after a narrowed local changed")
	var heard := []
	s.hit_taken.connect(func(h): heard.append(h["damage"]))
	s.emit_hit(5)
	_check(s.received == 5 and heard == [5], "a signal passes a struct as a Dictionary, which a handler of this language decodes")
	var other := StructCheck.new()
	s.remote(other)
	_check(other.last_hit["damage"] == 42 and other.last_hit["tag"] == "hit", "a field of another instance's member is written back through the engine")
	other.last_hit = {"damage": 5, "point": Vector2(), "crit": "yes"}
	_check_errors(["struct_check.pet:46: \"last_hit\" was not written: StructCheck.Hit.crit: expected bool, found String."], "the program error of a struct member's write names the field")
	_check(other.last_hit["damage"] == 42, "a write that fails the entry check leaves the whole struct as it was (spec §7.5)")
	s.assign_after()
	s.crit_meanwhile()
	s.move_meanwhile()
	s.mark_meanwhile()
	_check(s.assigned == "3 true (14.0, 9.0) [1, 5]", "an assignment, or a method that changes its base, reads, changes and writes back after the await: what changed during it stays (spec §3.6)")
	_check(s.methods() == "10 15 6 (2.0, 0.0) 1 2 15", "a struct's method runs on a copy of the value it is called on, and a lambda in it captures that copy")
	s.await_method()
	s.resumed.emit()
	_check(s.awaited == 4 and s.inherited(4) == 9, "an async method of a struct keeps its copy across an await; a subclass calls the methods it inherits")
	_check(s.tickets() == "1 0 2 3 4 5", "a field's default that is no constant is computed for each construction that leaves the field out, also from another class")
	_check(s.damage_of({"damage": 7.0, "point": Vector2()}) == 7, "a Dictionary without the fields that have defaults decodes at the entry (spec §3.6)")
	_check(s.through_json() == [true, 1, 2, "t", 10, true, true], "a struct goes through JSON and back, its enum fields from floats; a key left out takes its field's default, computed only then (spec §3.6, §10.8)")
	_check(s.json_error("{\"best\": 1}") == "StructCheck.Saved.level is missing" and s.json_error("{\"level\": 1, \"foes\": [{\"name\": \"a\"}, {\"name\": \"b\", \"hp\": \"x\"}]}") == "StructCheck.Saved.foes[1].hp: expected int, found String" and s.json_error("{\"level\": 1, \"foes\": [{\"name\": \"a\", \"mood\": 2}]}") == "StructCheck.Saved.foes[0].mood: expected StructCheck.Mood, found 2, which is none of its values", "try_from() names where a decoded value does not fit, into containers: %s" % [[s.json_error("{\"best\": 1}"), s.json_error("{\"level\": 1, \"foes\": [{\"name\": \"a\"}, {\"name\": \"b\", \"hp\": \"x\"}]}"), s.json_error("{\"level\": 1, \"foes\": [{\"name\": \"a\", \"mood\": 2}]}")]])
	var bare = s.pick(null, null)
	_check(bare == {"aim": null, "count": 1} and not bare.has("held") and s.pick(s, Vector2(2, 2)) == {"held": s, "aim": Vector2(2, 2), "count": 1}, "a T? field that is None has no key, unless its default is not None (spec §3.6, §10.1)")
	_check(s.pick_parts(bare) == [true, Vector2.ZERO, 1] and s.pick_parts({"count": 2}) == [true, Vector2.ONE, 2], "a missing key takes the field's default, and None for a T? field without one")
	s.pick_parts({"aim": null})
	_check_errors(["struct_check.pet:252: Argument \"p\" of pick_parts(): StructCheck.Pick.count is missing."], "a missing key of another field without a default is refused")
	_check(s.aimed(null) == {"$variant": "AT", "offset": 2} and s.aim_parts(s.aimed(null)) == [true, 2] and s.found(null) == {"$variant": "Ok"} and s.found_none({"$variant": "Ok"}), "a None field of a variant or of Result has no key, and its missing key decodes as None (spec §3.7)")
	s.decode_fragile()
	_check_errors(["struct_check.pet:224: Division by zero."], "a default that fails while decoding is a program error")
	_check(not s.after_fragile, "a default that fails while decoding ends the function that decodes (spec §8.1)")
	var struct_script: Script = load("res://language/struct_check.pet")
	struct_script.set("fragile", {})
	_check_errors(["struct_check.pet:224: Division by zero."], "a default that fails while a static variable is written by name is the only program error")
	s.free()
	other.free()


# Spec §6.8: references released by scope, not after their last use.
func _releases() -> void:
	var releases := ReleaseCheck.new()
	_check(releases.statement() == "a,next", "a temporary is released at the end of its statement")
	_check(releases.block() == "in,b,out", "a local is released when its block is left, not after its last use")
	_check(releases.iterations() == "end0,l0,end1,l1,k,after", "a loop's locals are released at the end of each iteration and at break")
	_check(releases.headers() == "c,if,w,m,arm,bound,n,it,it,i0,i1,after", OWN + "a header's temporaries are released before its block, and a for loop keeps what it iterates over")
	_check(releases.deleted() == "true,slot,emitted", OWN + "a RefCounted being deleted calls its own engine methods and properties, also by name (spec §6.6)")
	_check_errors(["release_check.pet:48: self cannot be used as a value while the object is being deleted: nothing may keep it."], OWN + "self as a value in a helper of PREDELETE is a program error")


# Spec §3.8: Dictionary[K, V], elements assigned in place, keys that cannot change.
func _containers() -> void:
	var containers := ContainerCheck.new()
	_check(containers.counted() == "16 11 true 2 3 b", "a Dictionary[K, V] is indexed, assigned, iterated over its keys, and get(k) gives None for a missing key")
	_check(containers.contained() == "[true, true, true, true, false, true, true, false, true, true, false, true]", "in is has() or contains(), x converted as they take it; on an object it looks for a member by name (spec §5.1)")
	_check(containers.formatted(7, 2) == "7 2 { \"damage\": 3, \"tags\": [] } <2> [002.5]" and containers.formatted(7, null) == "7 <null> { \"damage\": 3, \"tags\": [] } <<null>> [002.5]", "% formats a value of any type, this language's own as they enter the engine (spec §5.1)")
	containers.misformatted()
	_check_errors(["container_check.pet:167: String formatting error: not enough arguments for format string."], "a format error is a program error")
	var won: Dictionary = containers.scored("ann", 3)
	containers.scored("ann", 2)
	_check(won.is_typed() and won.get_typed_key_builtin() == TYPE_STRING and won["ann"] == 5 and containers.scores.is_typed(), "a Dictionary[K, V] is the engine's typed dictionary, shared")
	containers.missing_key()
	_check_errors(["container_check.pet:26: The Dictionary has no key \"nope\"."], "the program error of a missing key")
	_check(containers.elements() == "[10, 2, 8] (4.0, 0.0) [(0.0, 2.0), (3.0, 3.0)] [7]", "elements are assigned in place, also a packed array's, and a member of an element is written back")
	_check(containers.packed_elements() == "[[1]] { \"a\": [2] }", "a method changes a packed array in a container where it is")
	_check(containers.packed_reads() == "207 -0.5 abb", "elements of packed arrays are read and iterated in their slots' types")
	_check(containers.packed_helpers() == "2 -1 f=x", "a helper appends to a packed array it is given or changes its elements, and the caller sees it (spec §3.8)")
	_check(containers.packed_shared() == "[7, 2, 3] [7, 8] [7, 9] (1.0, 1.0)", "a packed array is shared by assignment, a lambda's capture and a struct's copy, and copied by duplicate() and its constructor")
	var given := PackedInt32Array([1])
	containers.filled(given)
	_check(given == PackedInt32Array([1, 2]), "a packed array from GDScript is the same array in this language")
	_check(containers.engine_points() == "(5.0, 5.0) 3 (2.0, 2.0) (9.0, 9.0)", "a packed array an engine property hands out is a copy, which a change along the chain writes back")
	_check(containers.constants_copied() == "[1, 2] [[3]]", "a packed array read from a constant or a read-only container is a copy")
	_check(containers.default_not_copied() == "[4] [5, 9]", "get() on a read-only Dictionary hands back the caller's default, not a copy")
	_check(containers.packed_keys() == "true [[1]]", "a packed key is copied when it goes in and when it comes out")
	var moved: Array = containers.moved(10000)
	_check(moved[0] < 200000 and moved[1] == Vector2(2, 1) and moved[2] == Vector2(2, 1) and moved[3] == Vector2.ZERO, "an element of a member's packed array, or of a struct field's, is written in place, not in a copy of the whole array")
	containers.moved_out_of_bounds()
	_check_errors(["container_check.pet:561: Index 100000 is out of bounds (size 100000)."], "the program error of assigning out of bounds in a member")
	_check(containers.particles.size() == 100000 and containers.particles[0] == Vector2(2, 1), "a member is as it was after an assignment out of bounds in it")
	_check(containers.place_order() == "[0, 9] [5, 5] 0", "a member container is read before a call in its index that replaces it, to assign and to read (spec §3.6)")
	_check(containers.sort_replaced() == "[1, 2, 3] [7]", "sort_custom() on a member sorts the array it was called on, though its function replaces the member")
	containers.sort_freeing(ContainerCheck.new())
	_check_errors(["container_check.pet:606: self was freed, or lost its script, while this method ran. It was freed at res://language/container_check.pet:604 in function '<lambda>'."], "a member used after sort_custom()'s function freed self is a program error (spec §3.3)")
	_check(containers.released_at_end() == "11 11", "a member's container read in a statement stays alive until the statement ends, though a call in it replaces the member (spec §6.8)")
	_check(containers.other_place_order() == "[0, 9] [5, 5]", "another object's member container is read before a call in its index replaces it, also when the object is self (spec §3.6)")
	var twin := ContainerCheck.new()
	_check(containers.other_aliases(twin, twin) == "[2, 2] (2.0, 2.0)", "two variables of one object read and change its member and its struct's field as copies would")
	_check(containers.other_fields(twin) == "[0, 5] (1.0, 0.0)", "an element of a container and a field of a vector in another object's struct member are changed where they are")
	_check(containers.other_letters(containers) == "ab", "a loop over a member of self, through another variable, goes over what it held as the loop began, though the body replaces the member")
	var later: Array[int] = [7, 8, 9]
	twin.other_items = later
	_check(containers.other_rebound(containers, twin) == 12, "a loop over another object's member goes over that object's, though the body points the variable at another")
	_check(containers.other_sort_replaced(twin) == "[1, 2, 3] [7]", "sort_custom() on another object's member sorts the array it was called on, though its function replaces the member")
	_check(containers.other_sort_freeing(twin) == "[1, 2, 3]", "sort_custom() on another object's member sorts the array, though its function frees the object")
	containers.other_freed()
	_check_errors(["container_check.pet:680: The object was freed. It was freed at res://language/container_check.pet:679 in function 'other_freed'."], "a member of a freed object is a program error where it is written")
	containers.other_failed_first(0)
	_check_errors(["container_check.pet:686: The object was freed. It was freed at res://language/container_check.pet:685 in function 'other_failed_first'."], "a freed object is reported before the index that fails after it is read (spec §3.6)")
	var early := ContainerCheck.new()
	containers.other_early(early)
	early.free()
	_check_errors(["container_check.pet:690: \"ready_items\" is read before the node is ready."], "an @onready container of another instance is read before it is ready")
	var peer := ContainerCheck.new()
	_check(containers.other_members(peer) == "5 8 6", "members of another instance are read and written in their slots, through a setter, also those that are not pub (spec §4.2)")
	_check(peer.get("kept_hits") == null and peer.get("kept_calls") == null and not peer.get_property_list().any(func(p): return p["name"] in ["kept_hits", "kept_calls"]), "a container that keeps boxes is not listed by reflection, even when pub (spec §10.5)")
	containers.early_member(peer)
	_check_errors(["container_check.pet:209: \"children_at_ready\" is read before the node is ready."], "an @onready member of another instance is read before it is ready")
	_check(containers.method_values(peer) == "5 0", "methods of another instance are values, one without pub and one of the engine (spec §3.11)")
	containers.freed_receiver()
	_check_errors(["container_check.pet:226: The function value's object was freed. It was freed at res://language/container_check.pet:225 in function 'freed_receiver'."], "a method value whose object was freed is not called (spec §3.11)")
	_check(containers.function_elements() == "3 false true 1 true", "containers keep function values boxed, and Array(x) gives their Callables (spec §3.8)")
	_check(containers.static_values() == "[3, 2, 1] true 1", "static functions are values, of this language and of the engine, which the engine calls and compares (spec §3.11)")
	_check(containers.struct_method_values() == "5 4 10", "a struct's methods are values, an instance method with a copy of the struct (spec §3.11)")
	_check(containers.private_signals() == "[3] @_done", "a non-pub signal connects and emits in this language under the name only it uses (spec §10.5)")
	_check(containers.literal_names() == "7 true true", "literal member names are static references, the method and the signal they name as values are (spec §10.4)")
	_check(not containers.has_signal("_done") and containers.has_signal("@_done") and not containers.get_signal_list().any(func(s): return String(s.name).ends_with("_done")), "a non-pub signal is hidden from lookup by its name and from the list (spec §10.5)")
	peer.free()
	containers.out_of_bounds()
	_check_errors(["container_check.pet:45: Index 1 is out of bounds (size 1)."], "the program error of assigning out of bounds")
	_check(containers.keys_frozen() == "true false 2 true", "a key is a read-only copy, and the original stays free to change")
	containers.change_key()
	_check_errors(["container_check.pet:58: The Array is read-only, as Dictionary keys and the containers of constants are; change a duplicate() of it instead."], "changing a key is a program error")
	_check(containers.cyclic_keys() == "1 true true true false", "a key that holds itself is copied as it is, and one that holds a container twice shares its copy")
	_check_errors(["Max recursion reached"], "the engine stops hashing a key that holds itself")
	var untyped: Dictionary = containers.untyped()
	_check(untyped == {&"name": 1, &"plain": 2, "v": Vector2(1, 2), "node": containers} and typeof(untyped.keys()[0]) == TYPE_STRING_NAME, "an untyped Dictionary takes any value, and a key written as a name is a StringName")
	var typed_scores: Dictionary[String, int] = {"a": 1}
	_check(containers.typed_entry(typed_scores) == 1, "a typed Dictionary passes the entry check")
	containers.callv("typed_entry", [{"a": 1}])
	_check_errors(["container_check.pet:66: Argument \"d\" of typed_entry(): expected Dictionary[String, int], found Dictionary."], "an untyped Dictionary is refused where Dictionary[K, V] is expected")
	_check(containers.boxed() == "15 true 0 1 5 false 2 true true 3", "containers of structs and T? keep them boxed, matched and hashed by value, and a deep copy copies inside them")
	_check(str(containers.hits_out()) == "[ContainerCheck.Hit(damage = 1, tags = [])]", "a box prints as its value")
	_check(containers.received({"states": {"a": {"damage": 4.0, "tags": ["t"]}}, "name": "m"}) == "4 t m 1", "a struct decodes its container fields into new containers")
	_check(containers.sent() == {"a": {"damage": 1, "tags": []}}, "Dictionary(d) encodes the structs in it")
	_check(containers.struct_keys() == "true false true", "a struct key is a frozen copy")
	containers.change_struct_key()
	_check_errors(["container_check.pet:116: The Array is read-only, as Dictionary keys and the containers of constants are; change a duplicate() of it instead."], "changing an Array in a struct key is a program error")
	_check(containers.variant_keys() == "true true [1] false", "a Variant field of a struct key freezes a container in the key's copy, and a deep copy copies what it holds (spec §3.8)")
	_check(containers.nested() == "[[1, 2], [3, 4], [5]] true", "a container of containers keeps their types, and resize() fills in typed ones")
	_check(containers.grid_row(0) == 1, "an inner container of its type is read")
	containers.grid.append([2, 3])
	containers.grid_row(1)
	_check_errors(["container_check.pet:126: Expected Array[int], found Array."], "an inner container of another type is a program error when read")
	_check(containers.ordered() == "[1, 2, 2, 3] a 2 1 3 true true 1", "structs order by their fields, T? with None first, and containers of them sort, search and find their least and greatest")
	var no_ints: Array[int] = []
	var some_ints: Array[int] = [3, 1]
	_check(containers.least(some_ints) == 1 and containers.first(some_ints) == 3, "min() and front() give an element")
	containers.least(no_ints)
	containers.first(no_ints)
	_check_errors(["container_check.pet:145: min() of an empty array.", "container_check.pet:148: front() of an empty array."], "min() and front() of an empty array are program errors")
	_check(containers.recursive() == "leaf true 1 true true true", "a struct and an enum with payloads hold themselves through containers, which encode and decode")
	_check(containers.literal_keys() == "true true leaf", "a literal's key is a read-only copy, and a struct takes an element of its own field")
	_check(containers.deep(100, "compare") and containers.deep(100, "decode") and containers.deep(100, "copy") and containers.deep(100, "rest"), "a value nested 100 levels deep is compared, decoded, deep-copied and passed as a rest argument")
	for walk in ["compare", "decode", "copy"]:
		containers.deep(101, walk)
	for walk in ["show", "hash", "copy"]:
		containers.endless(walk)
	containers.untangle()
	var too_deep := "The value nests more than 100 levels deep, or holds itself."
	_check_errors(["container_check.pet:357: " + too_deep, "container_check.pet:352: " + too_deep, "container_check.pet:354: " + too_deep, "container_check.pet:373: " + too_deep, "container_check.pet:369: " + too_deep, "container_check.pet:372: " + too_deep], "comparing, decoding, copying, showing or hashing a value nested deeper, or that holds itself, is a program error")
	_check(containers.nested_options() == "none empty true true true 4 true true <null> true", "T?? tells an empty array from a None element and a missing key from a None value, and each level is peeled once")
	_check(containers.maybe_sum(some_ints) == 4 and containers.maybe_sum(null) == 0, "an Array[T]? takes an Array[T] or null")
	containers.callv("maybe_sum", [[1]])
	_check_errors(["container_check.pet:412: Argument \"values\" of maybe_sum(): expected Array[int]?, found Array."], "an Array[T]? is refused an array of another type")
	_check(containers.typed_constructors() == "23 Node 2", "a typed Array or Dictionary is constructed from its element types and scripts")
	_check(containers.run_to_end() == "20 202 [1, 2] [2, 3] true [5, 3, 15] true false 20 [3, 7] [\"a\"]", "map(), filter(), reduce(), any() and all() go to the array's end at each step, their function gets a copy of the element, and filter() keeps the value it tested, in an Array of its type (spec §3.8)")
	for method in ["map", "filter", "reduce", "any", "all", "sort_custom", "bsearch_custom", "find_custom", "rfind_custom"]:
		containers.call_back(method)
	containers.call_back_freed(false)
	containers.call_back_freed(true)
	var freed_at := " It was freed at res://language/container_check.pet:823 in function 'call_back_freed'."
	_check_errors(["container_check.pet:800: map() passes 1 argument(s), but the function takes 2.", "container_check.pet:802: filter() passes 1 argument(s), but the function takes 2.", "container_check.pet:804: reduce() passes 2 argument(s), but the function takes 1.", "container_check.pet:806: any() passes 1 argument(s), but the function takes 2.", "container_check.pet:808: all() passes 1 argument(s), but the function takes 2.", "container_check.pet:810: sort_custom() passes 2 argument(s), but the function takes 1.", "container_check.pet:812: bsearch_custom() passes 2 argument(s), but the function takes 1.", "container_check.pet:814: find_custom() passes 1 argument(s), but the function takes 2.", "container_check.pet:816: rfind_custom() passes 1 argument(s), but the function takes 2.", "container_check.pet:828: The function value's object was freed." + freed_at, "container_check.pet:826: The function value's object was freed." + freed_at], OWN + "a function that map(), sort_custom() and the like cannot call is a program error that says why (spec §3.8)")
	var called := "[true, false, true] [3, 2] 6 true false [1, 2, 3] 1 0 2"
	_check(containers.called_back(func(x): return x > 1, func(x, y): return x < y, func(x, y): return x + y) == called and containers.bound_called_back() == called, "map(), sort_custom() and the like call a function written in GDScript or bound with bind()")
	_check(["element", "value", "key"].all(func(at): return containers.marked_read(true, at) == 1), "an element, a value and a key of an interface type that an untyped view put in are read when they implement it")
	for at in ["element", "value", "key"]:
		containers.marked_read(false, at)
	var unmarked := "Expected ContainerCheck.Marked?, found ContainerCheck.Unmarked."
	_check_errors(["container_check.pet:873: " + unmarked, "container_check.pet:875: " + unmarked, "container_check.pet:876: " + unmarked], OWN + "an element, a value and a key that do not implement their interface type are program errors where they are read (spec §3.9)")
	_check(containers.null_keys() == "true <null> true" and containers.none_key(false), OWN + "find_key() tells a null key of Dictionary[Variant, V] from a missing one (spec §3.4)")
	containers.none_key(true)
	_check_errors(["container_check.pet:892: Expected Node, found None."], OWN + "a None key that an untyped view put in Dictionary[Node, V] is a program error where find_key() gives it")
	_check(containers.popped(""), "pop_front() and pop_back() of an empty Array[Node] give None")
	containers.popped("front")
	containers.popped("back")
	_check_errors(["container_check.pet:901: Expected Node, found None.", "container_check.pet:903: Expected Node, found None."], OWN + "a None that an untyped view put in Array[Node] is a program error where pop_front() and pop_back() give it (spec §3.8)")
	_check(containers.filled_from("") == "[[1]]", "assign() fills a container of containers from an untyped one")
	for at in ["assign", "append_array", "enum"]:
		containers.filled_from(at)
	var misfit_row := "Array[Array[int]] holds Array[int], not Array[String], which the Array given has at index 0."
	_check_errors(["container_check.pet:922: " + misfit_row, "container_check.pet:924: " + misfit_row, "container_check.pet:926: Array[ContainerCheck.Light] holds ContainerCheck.Light, not 27, which the Array given has at index 1."], OWN + "assign() and append_array() of an untyped container check its elements against the whole type, inner types and enum values too (spec §3.8)")
	_check(containers.added_through_view() == 8, "get_or_add() through an untyped view leaves out the default for a key the Dictionary has")
	_check(containers.assigned_across() == "0 0", OWN + "assign() of an empty container typed otherwise empties the container")
	containers.free()


func _frames_and_freeing(c: LanguageCheck) -> void:
	var frames_before: int = c.frames
	c.defer()
	var freeing := FreeCheck.new()
	var freer := FreeCheck.new()
	_check(freer.free_other(freeing) == 0, "a call whose callee read a member after freeing self gives the default value")
	_check_errors(["free_check.pet:17: self was freed, or lost its script, while this method ran. It was freed at res://language/free_check.pet:16 in function 'free_and_read'."], OWN + "the program error of reading a member after self was freed, which says where (spec §3.3)")
	_check(not is_instance_valid(freeing), OWN + "a method of this language that frees self frees it")
	var queued := FreeCheck.new()
	freer.queue(queued)
	await get_tree().process_frame
	await get_tree().process_frame
	_check(c.frames > frames_before, "_process runs every frame")
	_check(c.deferred == 2, "Callable.call_deferred() with an argument runs at the end of the frame")
	freer.call_queued()
	_check_errors(["free_check.pet:48: The function value's object was freed. queue_free() was called on it at res://language/free_check.pet:45 in function 'queue'."], OWN + "an object deleted at the end of the frame shows where queue_free() was called")
	# A build without threads starts none (core/os/thread.h:144, 198; ed1daf0).
	if OS.has_feature("threads"):
		freer.free_on_thread()
		_check_errors(["free_check.pet:56: The object was freed. It was freed at res://language/free_check.pet:54 in function '<lambda>'."], OWN + "a free on a thread that has ended shows where")
	freer.free_in_init()
	_check_errors(["free_check.pet:66: self was freed, or lost its script, while this method ran. It was freed at res://language/free_check.pet:65 in function '_init'."], OWN + "new as a value whose _init() frees self and then fails touches the object no more (spec §3.3)")
	freer.free_through(FreeCheck.new())
	_check_errors(["free_check.pet:76: self was freed, or lost its script, while this method ran. It was freed at res://language/free_check.pet:75 in function 'freed_by'."], OWN + "an engine method called on a self freed through another reference is a program error")
	freer.free()


func _owner_requirement() -> void:
	var owned: TargetCheck = preload("res://language/owner.tscn").instantiate()
	add_child(owned)
	var component: OwnerCheck = owned.get_node("Component")
	component.hurt(2.0)
	_check(component.taken() == 2.0 and owned.taken == 2.0, "@owner reads and writes through the owner, typed by the requirement")
	owned.remove_child(component)
	component.taken()
	var other_owner := Node2D.new()
	other_owner.add_child(component)
	component.owner = other_owner
	component.taken()
	_check_errors(["owner_check.pet:7: owner: expected CombatCheck.Placed, found None (@owner).", "owner_check.pet:7: owner: expected CombatCheck.Placed, found Node2D (@owner)."], "@owner checks every read, after the engine or code changed the owner")
	other_owner.free()
	owned.free()


func _parent_requirement() -> void:
	var parent_2d := Node2D.new()
	parent_2d.position.x = 3.0
	var parented := ParentCheck.new()
	parent_2d.add_child(parented)
	_check(parented.parent_x() == 3.0, "@parent types get_parent() by the requirement")
	parent_2d.remove_child(parented)
	parented.parent_x()
	var plain_parent := Node.new()
	plain_parent.add_child(parented)
	_check_errors(["parent_check.pet:7: Expected Node2D, found None.", "parent_check.pet:2: The parent: expected Node2D, found Node (@parent)."], OWN + "@parent is checked as the node gets a parent, and get_parent() without one is a program error")
	var fitting := Node.new()
	parent_2d.add_child(fitting)
	fitting.set_script(ParentCheck)
	var misplaced := Node.new()
	plain_parent.add_child(misplaced)
	misplaced.set_script(ParentCheck)
	_check_errors(["parent_check.pet:2: The parent: expected Node2D, found Node (@parent)."], OWN + "@parent is checked as the script joins a node that has a parent")
	plain_parent.free()
	parent_2d.free()


func _constants() -> void:
	var k := ConstantCheck.new()
	_check(k.day() == 86400000, "a constant the compiler computes (spec §4.5)")
	_check(k.extents() == Vector3(0.5, 0.5, 0.5) and k.half_x() == 0.5 and k.tint() == Color(1, 1, 1, 0.5), "constants of engine types, computed when the class loads")
	_check(k.angle() == deg_to_rad(30) and k.slope() == tan(deg_to_rad(30)), "math functions that return float, computed by the engine")
	_check(k.right() and k.red() == Color.RED, "a bool and a Color from a string, computed by the engine")
	_check(k.names() == ["a", "b"] and k.hp() == 100 and k.read_only(), "containers in constants are read-only")
	k.change()
	_check_errors(["constant_check.pet:68: The Array is read-only, as Dictionary keys and the containers of constants are; change a duplicate() of it instead."], "changing a constant's container through a variable is a program error")
	_check(k.limit() == 3 and ConstantCheck.LIMIT == 3 and ConstantCheck.FALLBACK == null, "a constant of T? is Some of its value or None, which GDScript reads as null")
	_check(k.bits(182, 3) == 361 and k.shift(1, 62) == 1 << 62, "bitwise operators and their assignments at run time (spec §5.1)")
	k.shift(1, 64)
	k.shift(-1, 1)
	_check_errors(["constant_check.pet:91: Cannot compute 1 << 64: a shift by 64 or more bits is undefined.", "constant_check.pet:91: Cannot compute -1 << 1: a shift takes operands that are not negative."], "a shift of a negative int or by 64 or more bits is a program error")
	_check(k.power(3, 39) == 4052555153018976267 and k.power(2, 64) == 0 and k.power(2, -1) == 0 and k.power(-1, -3) == -1 and ConstantCheck.POWERS == [64, -4, 4052555153018976267, 0, -1], "** of ints is exact and wraps as * does, in code and in constants (spec §5.1)")
	_check(ConstantCheck.ROOT == pow(2.0, 0.5) and k.root(2.0) == pow(2.0, 0.5), "** of floats is the engine's pow")
	_check(ConstantCheck.NEGATED == [false, true] and k.negated(true, false, 1) == [true, false, "true", true, 0], "not after another operator takes what follows up to and, or or a conditional, as in GDScript (spec §1.2)")
	_check(ConstantCheck.POSITIVE == [3, -2.5, Vector2(1, -2)] and k.positive(3, Vector2(1, 2)) == [3, 8, Vector2(1, 2), Vector2(-1, -2)], "unary + gives its operand, as in GDScript (spec §1.2)")
	_check(ConstantCheck.DECIMALS == k.decimals(0.9999), "an engine function that returns int gives a constant what it gives a function body, on each engine")
	k.power(0, -1)
	_check_errors(["constant_check.pet:103: Cannot compute 0 ** -1: division by zero."], "0 to a negative power is a program error")
	_check(ConstantCheck.DAY_MS == 86400000 and ConstantCheck.NAMES == ["a", "b"] and k.MASK == 9, "GDScript reads a pub constant through the class and through an instance (spec §11.3)")
	var constant_map: Dictionary = (k.get_script() as Script).get_script_constant_map()
	_check(constant_map.get("ANGLE") == deg_to_rad(30) and not constant_map.has("SECRET") and k.secret() == 7, "the engine sees the pub constants only (spec §10.5)")
	_check(k.global_constants() == [KEY_ESCAPE, MOUSE_BUTTON_RIGHT, PROPERTY_HINT_FILE_PATH, INT64_MIN], "the engine's global constants have the engine's values")
	_check(k.mode_of(3) == 3 and k.takes_mode(3) == 4 and k.mode == 3 and ConstantCheck.Mode == {"CALM": 0, "ANGRY": 3} and ConstantCheck.LARGE == 1, "an enum's values are ints, and GDScript reads its name as a Dictionary (spec §3.7)")
	k.mode_of(1)
	k.takes_mode(2)
	_check_errors(["constant_check.pet:118: 1 is none of the values of ConstantCheck.Mode.", "constant_check.pet:121: Argument \"m\" of takes_mode(): expected ConstantCheck.Mode, found 2, which is none of its values."], "an int that is none of an enum's values is a program error, also at the entry")
	var mode_property := {}
	for property in k.get_property_list():
		if property.name == "mode":
			mode_property = property
	_check(mode_property.get("hint") == PROPERTY_HINT_ENUM and mode_property.get("hint_string") == "Calm:0,Angry:3", "an exported enum is a drop-down, as GDScript's")
	_check(k.button_of(2) == MOUSE_BUTTON_RIGHT and k.button_of(1000) == 1000 and k.process_name(Node.PROCESS_MODE_ALWAYS) == "always" and k.process_name(1000) == "other", "the engine's enums are open: their values are not checked (spec §3.7)")
	var angry: Array[int] = [3]
	var stray: Array[int] = [99]
	_check(k.mode_name(angry) == "angry", "an exhaustive match over an enum of this language takes every path (spec §5.6)")
	k.mode_name(stray)
	_check_errors(["constant_check.pet:140: Expected ConstantCheck.Mode, found 99, which is none of its values."], "an int that is none of the enum's values is a program error when read from a container (spec §3.7)")
	_check(k.through_call() == [86400000, 10, -7, 8, 4], "a constant read through a value keeps the call or the index that computes it, also in an expression around it (spec §1.2)")
	var awaited := []
	var pending = k.through_await()
	var take := func(): awaited.append(await pending)
	take.call()
	k.step.emit()
	_check(pending is Signal and awaited == [8] and k.made == 5, "a constant read through an await suspends there (spec §1.2)")
	_check(k.through_class() == [6, 2, 4, 3, 1, 10], "an inner class reached through a call keeps the call, also for its constants, static members and new() (spec §4.1)")
	var colors := ColorCheck.new()
	_check(ColorCheck.GRASS == Color8(34, 139, 34) and colors.name_of(Color8(34, 139, 34)) == "grass" and colors.name_of(Color.RED) == "other", "Color.from_rgba8() in a constant and a pattern is the Color8() of GDScript (spec §4.5, §5.6, §13.4)")


func _static_methods() -> void:
	var statics := StaticChild.new()
	_check(statics.made(), "new() of classes of this language runs their initializers and _init() (spec §4.6)")
	_check(statics.own_static() == 8 and statics.through_base() == 7, "static methods of classes of this language, through the class's name (spec §4.8)")
	_check(statics.engine_static() and statics.builtin_static(), "static methods of engine classes and built-in types")
	_check(statics.on_objects(statics) == ["child", "check", true, true], "a static method called on an object is found from its class up, and one of an engine class or a built-in type is that type's (spec §4.8)")
	var tried := statics.tried()
	# Which error a missing file sets differs by platform
	# (platform/android/file_access_android.cpp:63-65; ed1daf0).
	FileAccess.open("res://missing.txt", FileAccess.READ)
	var missing := FileAccess.get_open_error()
	_check(tried == [true, missing, missing, "[\"static_check\"]", "", true, missing, true], "the try_ version of an engine method gives Ok, or Err of the error the engine set, which ? passes on (spec §10.3): %s" % [tried])
	var scenes := statics.scenes()
	var nodes_scene: PackedScene = load("res://language/nodes.tscn")
	var by_name: Script = load("res://language/static_check.pet")
	_check(scenes[0] == [nodes_scene, nodes_scene] and scenes[1] == nodes_scene and scenes[2] and scenes[3] and is_same(by_name.get("SCENES"), scenes[0]) and by_name.get("BY_NAME") == {"nodes": nodes_scene}, "a constant's containers of preloads, the same read-only container for every reader (spec §4.5)")
	statics.free()
	var eager_path := "res://language/eager.tres"
	var cached_before := ResourceLoader.has_cached(eager_path)
	var eager = load("res://language/eager_check.pet").new()
	_check(not cached_before and ResourceLoader.has_cached(eager_path) and eager.gradient() == load(eager_path), "a preload in a function body loads with the class, before the function runs (spec §7.6)")


# for over objects whose class defines _iter_* (spec §5.7).
func _iteration() -> void:
	var iteration = load("res://language/iteration_check.pet").new()
	var down := []
	for n in iteration.countdown(3):
		down.append(n)
	_check(down == [3, 2, 1] and iteration.counted(3) == [3, 2, 1] and iteration.counted(0) == [], "for over an object of this language, also from GDScript, whose _iter_* are not pub")
	_check(iteration.pairs(3) == 36, "each loop over an object keeps its own state")
	var spoiled = iteration.spoiled()
	_check_errors(["iteration_check.pet:58: _iter_next() left 2 elements in the Array it got, which must hold the iteration state as its one element."], "the program error of an Array of the state that does not hold one element")
	_check(spoiled == [] and not iteration.finished, "a program error in _iter_next() ends the loop's caller too (spec §8.1)")
	_check(iteration.characters("aé😀") == ["a", "é", "😀"] and iteration.characters("") == [], "for over a String gives its characters, each a String")
	_check(iteration.character("aé😀", 1) == "é" and iteration.character("aé😀", -1) == "😀", "a String's index gives a character, a negative one counting from the end")
	var ranges: Array = iteration.ranges()
	_check(ranges[0] == [2, 5, 8, 11, 5, 3, 1, 0, 1, 2, 9223372036854775805] and ranges[1] == [0, 1, 2] and ranges[2] == [-1, -3, -5] and ranges[3] == [], "range() gives what GDScript's gives, for counting from its bounds and step as they were on entry")
	_check(ranges[1].get_typed_builtin() == TYPE_INT, "range() gives an Array[int]")
	var by_zero = [iteration.counted_by(0), iteration.listed_by(0)]
	_check_errors(["iteration_check.pet:116: The step of range() is 0.", "iteration_check.pet:122: The step of range() is 0."], "a step of 0 is a program error, also in a for, which GDScript runs zero times")
	_check(by_zero == [[], []], "a program error in range() ends the caller")
	var sounds := Node.new()
	sounds.add_child(AudioStreamPlayer.new())
	sounds.add_child(AudioStreamPlayer.new())
	var players: int = iteration.players(sounds)
	sounds.add_child(Node2D.new())
	var one: Array[Node] = [sounds]
	var some: Array[Node] = [sounds, null]
	var left: Array[Node] = [Node.new()]
	left[0].free()
	var mixed = [iteration.players(sounds), iteration.present(one), iteration.present(some), iteration.present(left)]
	_check_errors(["iteration_check.pet:102: Expected AudioStreamPlayer, found Node2D.", "iteration_check.pet:109: Expected Node, found None.", "iteration_check.pet:109: Expected Node, found a freed object."], "an element that is not of the loop variable's type is a program error, None and a freed object too")
	_check(players == 2 and mixed == [0, 1, 0, 0], "a loop variable of a class of the elements, or of their type without ?, takes the elements of its type")
	var own_typed: Array = iteration.own_containers()
	_check(own_typed[0].get_typed_script() == iteration.get_script() and own_typed[0].is_read_only() and own_typed[1].get_typed_value_script() != null and own_typed[1].is_empty(), "a constant holds a container of a class of its own file, built as the file loads (spec §7.6)")
	sounds.free()


# Lambdas (spec §3.11).
func _lambdas() -> void:
	var lambdas := LambdaCheck.new()
	add_child(lambdas)
	_check(lambdas.by_value() == [1, 1], "a lambda captures values as they are where it is made, a struct as a copy (spec §3.11)")
	_check(lambdas.shared() == [5, 5], "a lambda shares the containers it captures, and self")
	_check(lambdas.connected() == 40, "a lambda connected to a signal takes what the signal passes")
	var parent := Node.new()
	parent.name = "P"
	_check(lambdas.nested(parent) == "in P", "a lambda in a lambda captures through it, as narrowed where it is made")
	parent.free()
	_check(lambdas.static_lambda() == 3, "a lambda in a static function")
	_check(lambdas.calls() == [12, 45, 42] and lambdas.sorted() == [3, 2, 1], "call(), callv() and bind() of lambdas, and a lambda the engine calls")
	_check(lambdas.make_adder(3).call(4) == 7, "GDScript calls a lambda of this language")
	_check(lambdas.from_callable() == [3, 6, 9, 4], "a Callable local holding a lambda goes into containers of its function type, whose elements call it (spec §5.4)")
	_check(lambdas.from_method_value() == [3, 6, 9], "so does one holding a method value")
	_check(str(lambdas.named()) == "on_tick(lambda)" and str(lambdas.make_adder(1)) == "(anonymous lambda)", "a lambda's name labels its Callable, as in GDScript")
	lambdas.after_error = -1
	lambdas.failing_call()
	lambdas.failing_bound()
	_check_errors(["lambda_check.pet:91: Index 5 is out of bounds (size 1).", "lambda_check.pet:96: Index 7 is out of bounds (size 1)."], "a program error in a lambda reports where it is")
	_check(lambdas.after_error == -1, "a program error in a lambda called with call() aborts the caller, also after bind() (spec §8.1)")
	lambdas.failing_narrowed()
	_check(lambdas.after_error == -1, "so does one through a Callable narrowed to the lambda's type (spec §5.4)")
	lambdas.failing_untyped()
	_check_errors(["lambda_check.pet:102: Index 3 is out of bounds (size 1).", "lambda_check.pet:109: Index 4 is out of bounds (size 1)."], "a program error in a lambda reports where it is, also through a Callable")
	_check(lambdas.after_error == 1, "through a Callable that is not narrowed, the caller goes on with the default result (spec §8.1)")
	_check(lambdas.undo_redo() == [1, 2, 3, -1, 1, 2, 3], "UndoRedo runs a lambda without self, a static function and a struct's method, whose object is the script as in GDScript")
	# A function value gets only what its own types take, however it came in
	# (spec §3.11): GDScript passes any Callable as a function type.
	_check(lambdas.call_typed(lambdas.node_namer()) == "" and lambdas.call_resource(lambdas.node_namer()) == "" and lambdas.method_untyped() == "", "a lambda or a method value is called only with an object its parameter takes")
	_check_errors(["lambda_check.pet:157: Argument \"n\" of <lambda>(): expected Node2D, found Resource.", "lambda_check.pet:149: Argument \"n\" of <lambda>(): expected Node2D, found Resource.", "lambda_check.pet:152: Argument \"n\" of name_node(): expected Node2D, found Resource."], "calling it with another object is a program error, in the caller's chain for a function type and in the callee's through an untyped Callable (spec §8.1)")
	_check(lambdas.untyped_misfits() == ["", "", ""], "an untyped Callable passes no int that is none of an enum's values, no array typed otherwise and no null Callable for a function type")
	_check_errors(["lambda_check.pet:181: Argument \"l\" of <lambda>(): expected LambdaCheck.Level, found 7, which is none of its values.", "lambda_check.pet:181: Argument \"a\" of <lambda>(): expected Array[int], found Array[String].", "lambda_check.pet:181: Argument \"g\" of <lambda>(): expected func() -> int, found a null Callable."], "each is a program error of the callee")
	_check(lambdas.node_from(lambdas.returns_resource()) == "", "a function value's result is checked against the function type it came in as")
	_check(lambdas.nested_options() == [true, true, true, true, true], "a coroutine, a struct's method, a static function, a lambda with captures and new, as values, keep Some(None) (spec §10.1)")
	_check_errors(["lambda_check.pet:189: Result of <lambda>(): expected Node, found Resource."], "a result of another type is a program error")
	_check(lambdas.spread_options() == [true, true] and lambdas.bound_options() == [true, true, true], "through callv() and after bind() too, and a function value's result and arguments keep Some(None) (spec §8.1)")
	_check(lambdas.added_options() == [true, true, true, true, true], "each Option that a function type adds to a function value's parameter or result is a Some, as an assignment adds it (spec §3.14)")
	_check(lambdas.async_options() == [true, true, true, true], "so it is for a coroutine's result, also after it suspends and through settled() (spec §9.2)")
	lambdas.add_made()
	_check_errors(["lambda_check.pet:244: Result of new(): expected Node, found LambdaCheck.Plain."], "so is that of new as a value")
	var failing_lambda := lambdas.out_of_bounds()
	lambdas.after_error = 0
	lambdas.call_relay(func(): failing_lambda.call([1]))
	_check_errors(["lambda_check.pet:254: Index 2 is out of bounds (size 1)."], "a program error in a lambda GDScript calls reports where it is")
	_check(lambdas.after_error == 2, "a GDScript lambda that a function value of this language calls is an engine entry, and the caller goes on (spec §8.1)")
	_check(lambdas.get_child_count() == 0, "which is not passed on")
	relayed.connect(failing_lambda, CONNECT_ONE_SHOT)
	_check(lambdas.call_given(_relay.bind(0)) == 8, "a failing signal handler in a bound GDScript callback leaves the outer call running")
	_check_errors(["lambda_check.pet:254: Index 2 is out of bounds (size 1)."], "the signal handler reports its own error")
	_check(lambdas.call_given(Callable()) == 0, "a function type takes no null Callable")
	_check_errors(["lambda_check.pet:191: Argument \"f\" of call_given(): expected func() -> int, found a null Callable."], "a null Callable for a function type fails the entry check (spec §4.3)")
	var dropped := Node.new()
	var dropped_count := Callable(dropped, "get_child_count")
	dropped.free()
	_check(lambdas.call_given(dropped_count) == 0, "a function value whose object was freed is not called")
	_check_errors(["lambda_check.pet:192: The function value's object was freed."], "calling it is a program error, in release builds too (spec §3.3)")
	_check(lambdas.call_given(Callable.create(5, "no_such_method")) == 0, "a Callable of a method its value lacks is not called")
	_check_errors(["Parameter \"method\" is null.", "lambda_check.pet:192: The function value cannot be called."], "calling it is a program error that tells no object was freed, as the engine reports it as it does a freed object (core/variant/callable.cpp:50-52)")
	var on_self: Callable = lambdas.bound_to_self()
	_check(on_self.is_valid() and on_self.get_object() == lambdas and on_self.call() == 5, "a lambda that uses self is bound to it")
	lambdas.free()
	_check(not on_self.is_valid(), "a lambda whose node was freed is not valid")
	var caller := LambdaCheck.new()
	_check(caller.call_any(dropped_count) == "" and caller.call_any(on_self) == "", "an untyped Callable whose object was freed is not called")
	_check_errors(["lambda_check.pet:196: The function value's object was freed.", "lambda_check.pet:196: The function value's object was freed."], "calling it is a program error of the caller, of the engine's and of this language (spec §3.3, §3.11)")
	caller.free()
	var reader: Callable = LambdaHolder.new().reader()
	_check(reader.call() == 5, "a lambda keeps its RefCounted self alive")
	var static_script: Script = load("res://language/static_check.pet")
	for i in 3:
		_check(static_script.get("NODES") == load("res://language/nodes.tscn"), "a pub preloaded constant read by name is the loaded resource, each time")


# A box, in which a container keeps a value of this language's own type, is a
# Callable to GDScript. Only one of a function type holds a function value
# (spec §3.14, §10.1).
func _boxes() -> void:
	var boxes := LambdaCheck.new()
	var function: Callable = boxes.function_boxes()[0]
	var maybe_resource: Callable = boxes.option_boxes()[0]
	var nested: Callable = boxes.nested_boxes()[0]
	var payload: Callable = boxes.payload_boxes()[0]
	_check(boxes.run_maybe(function) == "RefCounted", OWN + "a box of a function value is the function where an Option of another function type is expected, called as one of unknown signature (spec §3.11)")
	var results := [boxes.run_maybe(maybe_resource), boxes.run_maybe(nested), boxes.run_given(payload), boxes.run_handler({"run": maybe_resource}), boxes.run_made(func(): return payload)]
	boxes.set("handler", nested)
	results.append(boxes.run_handler_member())
	boxes.maybe_runs_out().append(maybe_resource)
	results.append(boxes.run_first())
	boxes.listen()
	boxes.handed.emit(payload)
	boxes.await_sent()
	boxes.sent.emit(nested)
	_check(results == ["", "", "", "", "", "default", ""] and boxes.heard == 0, OWN + "a box of another type is no function value, though it holds one: %s %d" % [results, boxes.heard])
	_check_errors([
		"lambda_check.pet:351: Argument \"f\" of run_maybe(): expected (func(RefCounted) -> String)?, found (func(Resource) -> String)?.",
		"lambda_check.pet:351: Argument \"f\" of run_maybe(): expected (func(RefCounted) -> String)?, found (func(RefCounted) -> String)??.",
		"lambda_check.pet:347: Argument \"f\" of run_given(): expected func(RefCounted) -> String, found LambdaCheck.Payload.",
		"lambda_check.pet:355: Argument \"h\" of run_handler(): LambdaCheck.Handler.run: expected func(RefCounted) -> String, found (func(Resource) -> String)?.",
		"lambda_check.pet:360: A function value returned an unexpected Callable.",
		"lambda_check.pet:363: \"handler\" was not written: expected func(RefCounted) -> String, found (func(RefCounted) -> String)??.",
		"lambda_check.pet:378: Expected (func(RefCounted) -> String)?, found (func(Resource) -> String)?.",
		"lambda_check.pet:387: Argument \"f\" of <lambda>(): expected func(RefCounted) -> String, found LambdaCheck.Payload.",
		"lambda_check.pet:391: Await result: expected func(RefCounted) -> String, found (func(RefCounted) -> String)??",
	], OWN + "it fails the entry check where a function type is expected, also in an Option, a struct's field, a member, a signal's argument, an await's result and a function value's result, and where it is read out of a container (spec §10.1)")
	_check(boxes.callable_back(payload) == payload, OWN + "a Callable parameter takes a box as the Callable the engine has (spec §3.11)")
	var given: Array[Callable] = [func(r): return "given " + r.get_class()]
	_check(boxes.run_each(given) == "given RefCounted", OWN + "a Callable that GDScript gives in a container where a function type is expected is taken, as where a parameter expects one, and checked as it is called (spec §3.11)")
	var other: Array[Callable] = [maybe_resource]
	_check(boxes.run_each(other) == "", OWN + "a box of another type in such a container is not")
	_check_errors([LAMBDA_EACH_ERROR], OWN + "it fails the entry check of the container (spec §10.1)")
	_check(boxes.call_any(maybe_resource) == "" and boxes.call_given(maybe_resource.bind(1)) == 0, OWN + "a box of another type called as a Callable, also bound, is not called")
	_check_errors(["lambda_check.pet:196: The function value cannot be called.", "lambda_check.pet:192: The function value cannot be called."], OWN + "calling it is a program error that tells no object was freed")
	boxes.free()


# Inner classes (spec §4.1).
func _inner_classes() -> void:
	var inner := InnerCheck.new()
	add_child(inner)
	var shots := inner.shots()
	_check(shots == [6, 16, 24, true, false], "inner classes run, using the static functions and constants of the classes around them: %s" % [shots])
	_check(inner.alternated() == [29, 16, 29], "one member read and one call meet a subclass and its base in turn")
	_check(inner.get_property_list().any(func(p): return p.name == "held"), "a member typed by an inner class is listed without loading a file")
	var shot_script: Script = inner.shot_script()
	_check(shot_script.resource_path == "" and shot_script.get_global_name() == &"" and shot_script.get_instance_base_type() == &"RefCounted", "an inner class is a script of its own, without a path or a global name")
	var shot = shot_script.new()
	_check(shot.get_script() == shot_script and shot.boosted() == 12, "an object of an inner class has its script")
	var inner_file: Script = load("res://language/inner_check.pet")
	_check(inner.global_scripts() == [inner_file, LambdaCheck], "a class_name as a value is its script")
	_check(inner_file.get_script_constant_map().get("Shot") == shot_script and not inner_file.get_script_constant_map().has("Trail") and inner_file.get("Shot") == shot_script and InnerCheck.Shot == shot_script, "a pub inner class is a constant of the class around it, which GDScript reads (spec §10.5)")
	var trail_node := Node.new()
	inner.attach(trail_node)
	_check(trail_node.get_script() != null and trail_node.get("label") == "trail" and trail_node.get_script().resource_path == "", "set_script() sets an inner class at run time")
	trail_node.free()
	_check(inner.copy_label() == "copy", "an inner class extends the class around it")
	inner.failing()
	_check_errors(["inner_check.pet:26: Index 5 is out of bounds (size 1)."], "a program error in an inner class reports the line of its file")
	inner.free()


# Static variables (spec §4.8).
func _static_variables() -> void:
	var static_vars: Script = load("res://language/static_vars.pet")
	_check(static_vars.get("log") == ["StaticVars", "_static_init", "Late"], "static initialization runs when the class loads, _static_init() last, then the inner classes': %s" % [static_vars.get("log")])
	_check(static_vars.get("doubled") == 2 and static_vars.get("from_inner") == 6 and static_vars.get("names") == { "a": 2 } and static_vars.get("Late").get("order") == 2, "static initializers run in declaration order, and a class they read is initialized first")
	_check(StaticInheritedUser.new().read_through_sub() == 5, "a static variable read through the name of a class that inherits it loads that class, whose static initialization runs first (spec §4.8)")
	var static_uses: Script = load("res://language/static_uses.pet")
	_check(static_uses.get("log") == ["outer", "outer done", "inner", "inner done", "later"], "an inner class initializes in its turn as the file loads, though a class before it makes or calls it first: %s" % [static_uses.get("log")])
	var static_object := StaticVars.new()
	_check(static_object.instance_count() == 8 and static_object.through_object(static_object) == 1 and static_object.get("count") == 1, "a static variable is read in its class and through objects")
	static_vars.set("label", "abc")
	static_vars.set("count", 4)
	_check(static_vars.get("label") == "ABC" and static_object.instance_count() == 11, "GDScript writes a pub static variable through the class, past its setter")
	_check(static_vars.get("hidden") == null, "a static variable that is not pub is not reached by name (spec §10.5)")
	StaticSub.new().set_count(9)
	_check(static_vars.get("count") == 9, "a subclass shares the static variables of its base")
	load("res://language/static_cycle_a.pet")
	_check_errors(["static_cycle_b.pet:2: Static initialization cycle: StaticCycleA.x → StaticCycleB.y → StaticCycleA.x.", "static_cycle_a.pet:3: StaticCycleB.y cannot be used: the static initialization of StaticCycleB failed."], "a cycle between static initializations is a program error that lists it")
	load("res://language/static_order.pet")
	_check_errors(["static_order.pet:8: res://language/static_order.pet.b is used before its initializer runs: static variables are initialized in declaration order."], OWN + "a static variable used before its initializer runs is a program error")
	load("res://language/static_place_order.pet")
	_check_errors(["static_place_order.pet:8: res://language/static_place_order.pet.items is used before its initializer runs: static variables are initialized in declaration order."], OWN + "a static container used in place before its initializer runs is the same program error")
	var unload_user = load("res://language/static_unload_user.pet").new()
	var bumps := [unload_user.bump(), unload_user.bump(), unload_user.bump()]
	_check(bumps == ["1ab", "2abb", "3abbb"], "a class marked @static_unload stays loaded, with its static variables (spec §4.8): %s" % [bumps])
	var preload_log: Script = load("res://language/preload_log.pet")
	var preload_user = load("res://language/preload_user.pet").new()
	var exported_hint: Dictionary = preload_user.get_property_list().filter(func(property): return property.name == "exported")[0]
	_check(not preload_user.typed(RefCounted.new()) and preload_log.get("ran") == ["valued"], OWN + "loading a file loads a script its constant names as a value, and not one it names only in types, also in an export (spec §2.1): %s" % [preload_log.get("ran")])
	_check(exported_hint.hint == PROPERTY_HINT_RESOURCE_TYPE and exported_hint.hint_string == "Resource", "an export of a class without a global name is picked by the nearest class along its bases that has one, as in GDScript")
	var cycle_board: Node = load("res://language/cycle_board.pet").new()
	_check(cycle_board.owns_abilities(), "a file that a preload names only as a type preloads that file in turn, and both load and run (spec §2.1, §7.6)")
	cycle_board.free()
	var typed_self: Script = load("res://language/typed_self.pet")
	_check(typed_self.get("all").get_typed_script() == typed_self and typed_self.get("by_name").get_typed_value_script() == typed_self and typed_self.get("first").get_script() == typed_self, "a static initializer makes containers of its own class typed by its script, and objects of it, while its file loads (spec §3.8)")


# Variant (spec §3.13), untyped containers (§3.8).
func _variants() -> void:
	var variants := VariantCheck.new()
	var freed_node := Node.new()
	freed_node.free()
	var held_node := Node.new()
	held_node.name = "held_node"
	_check([variants.describe(null), variants.describe(5), variants.describe(held_node), variants.describe(freed_node)] == ["none no-node", "int no-node", "node", "none no-node"], "== None, is and as tell what a Variant holds, a freed object as None (spec §3.13)")
	_check(variants.narrowed(4) == 50 and variants.narrowed("abc") == 3 and variants.narrowed(null) == -1 and variants.node_name(held_node) == "held_node", "is narrows a Variant, read as its type and written back")
	held_node.free()
	_check(variants.echo([1, "a"]) == [1, "a"] and variants.to_int("12") == 12 and variants.to_int(2.7) == 2, "a Variant passes through, and int(v) converts as GDScript's int() does")
	variants.kept = Vector2(1, 2)
	_check(variants.kept == Vector2(1, 2), "a member of type Variant holds any value")
	_check(variants.same(3, 3) and variants.same(3.0, 3) and not variants.same(4, 3), "== of a Variant follows the engine's operator table (spec §5.2)")
	_check([variants.matched(1), variants.matched(1.0), variants.matched("a"), variants.matched(&"a"), variants.matched(2.5), variants.matched([1])] == [1, 0, 2, 2, 3, 0], "a match over a Variant compares the type first, String and StringName alike (spec §5.6)")
	var counted: Array[int] = [1, 2, 3]
	_check([variants.shape_of([1, "a"]), variants.shape_of(counted), variants.shape_of([1.0, 2]), variants.shape_of([]), variants.shape_of({"type": "move", "x": 3}), variants.shape_of({"type": "jump"}), variants.shape_of({"type": "move", "x": 3, "y": 4}), variants.shape_of(PackedInt32Array([1, 2])), variants.shape_of("x")] == ["one then a", "one then 2", "other", "empty", "move 3", "typed", "other", "other", "other"], "array and dictionary patterns over a Variant: any Array or Dictionary, its items compared type first")
	variants.to_int(Vector2())
	variants.same("3", 3)
	_check_errors(["variant_check.pet:48: int() cannot convert Vector2.", "variant_check.pet:52: Cannot compare String with int."], "a conversion the engine cannot make, and a comparison not in its table, are program errors")
	var typed_ints: Array[int] = [1, 2]
	_check(variants.grow_typed() == 3 and variants.is_ints(typed_ints) and typed_ints == [1, 2, 4] and not variants.is_ints([1, 2]) and variants.has_through(typed_ints, 2), "a typed array goes where an untyped one is expected, and is narrows it back (spec §3.8)")
	variants.append_through(typed_ints, "x")
	variants.has_through(typed_ints, 1.5)
	var variant_scores: Dictionary[String, int] = {}
	variants.set_through(variant_scores, "a", "b")
	_check_errors(["variant_check.pet:68: Array[int] holds int, not String.", "variant_check.pet:72: Array[int] holds int, not float.", "variant_check.pet:76: Dictionary[String, int] holds int, not String."], "through an untyped view, a value that does not fit is a program error")
	_check(typed_ints == [1, 2, 4] and variant_scores.is_empty(), "the writes that did not fit left the containers as they were")
	var inner_nodes: Array[InnerNode] = []
	var plain := Node.new()
	variants.append_through(inner_nodes, plain)
	_check_errors(["variant_check.pet:68: Array[Node (a GDScript without a path)] holds Node (a GDScript without a path), not Node."], OWN + "through an untyped view, an object that is not of a GDScript inner class does not fit an Array of it, whose script, having no path, the error names by its engine class and language (spec §3.8)")
	_check(inner_nodes.is_empty() and not variants.is_nodes(inner_nodes), "an Array of a GDScript inner class is no Array of its engine class (spec §3.8)")
	plain.free()
	var lefts := Array([], TYPE_OBJECT, &"RefCounted", load("res://language/same_name/left/unit.pet"))
	variants.append_through(lefts, load("res://language/same_name/right/unit.pet").new())
	_check_errors(["variant_check.pet:68: Array[res://language/same_name/left/unit.pet] holds res://language/same_name/left/unit.pet, not res://language/same_name/right/unit.pet."], OWN + "a class of a file without class_name is named by its path, which tells apart two files of the same name")
	variants.get_through(variant_scores, 1)
	_check_errors(["variant_check.pet:162: Dictionary[String, int] has keys of type String, not int."], "through an untyped view, a key looked up that does not fit is a program error (spec §3.8)")
	variants.get_through({"hp": null}, "hp")
	_check_errors([], "a key whose value is null is found, not missing")
	var assigned: Array[int] = variants.assign_from([1, 2])
	_check(assigned == [1, 2] and assigned.is_typed(), "assign() copies the elements of an untyped array into a typed one")
	variants.assign_from([1, 1.5])
	_check_errors(["variant_check.pet:95: Array[int] holds int, not float, which the Array given has at index 1."], "assign() of an element that does not fit is a program error")
	_check(variants.pop_kind([]) == "empty" and variants.pop_kind([null]) == "some" and variants.get_kind({}, "hp") == "missing" and variants.get_kind({"hp": null}, "hp") == "found", "Variant? tells an empty array and a missing key from null (spec §3.4)")
	_check(variants.none_or(null, true) == [true, false] and variants.none_or(null, false) == [false, true], "the None literal is None of Variant?, and a Variant compared with a Variant? is wrapped first, so null is not None (spec §3.4, §5.2)")
	_check(variants.matches_freed(null), "a freed object in a pattern over a Variant is None, as wherever it is read (spec §3.3, §5.6)")
	var shared := [1]
	_check(variants.hit_as_variant() == {"damage": 3} and not variants.literal().is_typed() and variants.array_of(shared) == 2 and shared.size() == 2, "a struct is encoded in a Variant, a literal there is untyped, and Array(v) is the same array")


# _init() with parameters (spec §4.2, §6.1, §6.2).
func _init_parameters() -> void:
	var constructed := ConstructCheck.new(3, "x")
	var constructed_kept := ConstructKept.new(4)
	_check(constructed.left == 3 and constructed.right == "x" and constructed.steps == ["initializer", "_init"] and constructed_kept.left == 4 and constructed_kept.right == "b", "GDScript passes the arguments of new(...) to the nearest _init() by position")
	_check(constructed.made_in_order() == ["argument", "initializer", "_init", "made 2 b"], "new(...) evaluates its arguments, then runs the initializers, then _init() with them")
	_check(ConstructSub.new("x").subclasses() == ["7 n n [\"initializer\", \"_init\"]", "5 k [\"initializer\", \"_init\"]", "0 own [\"initializer\"]"], "each class has its own _init(), a base's runs through super, and a class without one takes its base's")
	_check(constructed.private_size() == 8 and load("res://language/construct_private.pet").callv("new", []) == null, "a class whose _init() is not pub is made only through its own methods")
	_check_errors(["ConstructPrivate cannot be constructed here: its _init() is not pub.", "Error calling method from 'callv': 'PetScript::new': Method not found."], "GDScript cannot construct a class whose _init() is not pub")
	_check(constructed.made_by_value() == "4 c [\"initializer\", \"_init\"] 5 b 9", "new as a value constructs as new(...) does, also where _init() is not pub")
	_check(constructed.inherited_init_by_value() == 2, "an inherited _init called through Leaf.new uses the override's default argument")
	constructed.failed_initializers()
	_check(constructed.recorded().is_empty(), "a program error in the initializers that new(...) runs ends the caller's chain, and _init() does not run (spec §6.1)")
	constructed.failed_init()
	_check(constructed.recorded() == ["failing _init"], "so does one in the _init() that new() runs")
	constructed.failed_by_value()
	var by_value: bool = constructed.recorded().is_empty()
	constructed.failed_through_engine()
	_check(by_value and constructed.recorded().is_empty(), "so does one in the initializers that new as a value runs, called directly or through the engine")
	var out_of_bounds := "construct_check.pet:62: Index %d is out of bounds (size 0)."
	_check_errors([out_of_bounds % 1, out_of_bounds % 2, out_of_bounds % 1, out_of_bounds % 3], "each such program error is reported once")
	RefCounted.new().set_script(load("res://language/construct_check.pet"))
	_check_errors(["construct_check.pet:12: ConstructCheck was constructed without arguments, but its _init() requires them; construct it with new(...)."], "the engine constructing a class whose _init() has required parameters is a program error")
	var node_made := ConstructNode.new(self)
	add_child(node_made)
	_check(node_made.readied and node_made.target == self and node_made.size == 3, "new(...) passes its arguments to a Node's _init(), which provides a member that must be assigned")
	node_made.queue_free()
	var loaded: ConstructResource = load("res://language/construct_resource.tres")
	_check(ConstructResource.new(7, 8).size == 8 and loaded.size == 4 and loaded.health == 25, "loading a Resource runs its _init() with the defaults, before the values the file saved")
	var copied := loaded.copy()
	_check(copied != loaded and copied is ConstructResource and copied.health == 25, "duplicate() of a resource of this language gives its class")


# Object's methods that the engine calls through the instance (spec §10.5).
func _property_hooks() -> void:
	var hooks := PropertyHooksSub.new()
	hooks.set("extra", 7)
	_check(hooks.get("sub_only") == "sub" and hooks.get("base_only") == "base base_only" and hooks.get("extra") == 7 and hooks.get("shown") == 1 and hooks.get("kept") == "base kept", "by name, the members come first, then each class's _get() and _set(), the subclass's first; a member without pub is none there")
	var usages := {}
	for property in hooks.get_property_list():
		usages[property.name] = property.usage
	_check(usages.has("extra") and usages.has("sub_extra") and usages["hidden"] == PROPERTY_USAGE_NO_EDITOR and usages["process_priority"] == PROPERTY_USAGE_NO_EDITOR and usages["shown"] != PROPERTY_USAGE_NO_EDITOR, "each class adds its properties, and _validate_property() changes the members and the engine's properties")
	_check(hooks.property_can_revert("extra") and hooks.property_get_revert("extra") == 5 and hooks.property_can_revert("shown") and hooks.property_get_revert("shown") == 1, "_property_can_revert() and _property_get_revert() answer before the members' initial values")
	var after_detach = hooks.get("detached")
	_check_errors(["property_hooks.pet:15: self was freed, or lost its script, while this method ran."], OWN + "the program error of a base's _get() reading a member after the subclass's took the script")
	_check(after_detach == null and hooks.get_script() == null, OWN + "a base's _get() runs after the subclass's took the script")
	hooks.free()


# Annotations describe a class to the engine as GDScript's do (spec §2.3).
func _annotations() -> void:
	var annotated := AnnotationCheck.new()
	var reference := AnnotationReference.new()
	var annotated_properties := {}
	for property in annotated.get_property_list():
		annotated_properties[property.name] = property
	var mismatched: Array[String] = []
	for property in reference.get_property_list():
		var own: Dictionary = annotated_properties.get(property.name, {})
		if property.usage & PROPERTY_USAGE_SCRIPT_VARIABLE and ["type", "hint", "hint_string", "usage"].any(func(key): return own.get(key) != property[key]):
			mismatched.append("%s: %s, not %s" % [property.name, own, property])
	_check(mismatched.is_empty(), "the @export family describes members as in GDScript%s" % ("" if mismatched.is_empty() else ": %s" % [mismatched]))
	var rpc_defaults := { "rpc_mode": MultiplayerAPI.RPC_MODE_DISABLED, "transfer_mode": MultiplayerPeer.TRANSFER_MODE_RELIABLE, "call_local": false, "channel": 0 }
	var own_rpc: Dictionary = annotated.get_script().get_rpc_config()
	var reference_rpc: Dictionary = reference.get_script().get_rpc_config()
	var same_rpc := own_rpc.size() == reference_rpc.size() and reference_rpc.size() == 3
	for method in reference_rpc:
		for key in rpc_defaults:
			same_rpc = same_rpc and own_rpc.get(method, {}).get(key, rpc_defaults[key]) == reference_rpc[method].get(key, rpc_defaults[key])
	_check(same_rpc, "@rpc configures methods as in GDScript%s" % ("" if same_rpc else ": %s" % own_rpc))
	annotated.call("hit", 4)
	_check(annotated.hit_count() == 4, "the engine finds a method with @rpc by name")
	var icons := {}
	for entry in ProjectSettings.get_global_class_list():
		icons[entry["class"]] = entry["icon"]
	_check(icons.get(&"AnnotationCheck") == "res://language/icons/annotation.svg" and icons.get(&"AnnotationReference") == icons.get(&"AnnotationCheck"), "@icon is relative to the script's directory, as in GDScript")
	annotated.free()
	reference.free()


# @abstract (spec §4.1).
func _abstract() -> void:
	var strike := AbstractStrike.new()
	_check(strike.describe() == "strike 3", "a method of an abstract class calls the abstract method its subclass implements")
	var action_script: Script = load("res://language/abstract_action.pet")
	var cost_flags := 0
	for method in action_script.get_script_method_list():
		if method.name == "cost":
			cost_flags = method.flags
	_check(action_script.is_abstract() and not action_script.can_instantiate() and not strike.get_script().is_abstract() and cost_flags & METHOD_FLAG_VIRTUAL_REQUIRED, OWN + "the engine sees which classes and methods are abstract")
	var abstract_classes := {}
	for entry in ProjectSettings.get_global_class_list():
		abstract_classes[entry["class"]] = entry["is_abstract"]
	_check(abstract_classes.get(&"AbstractAction") == true and abstract_classes.get(&"AbstractStrike") == false, "the global class list marks abstract classes")


# Spec §10.1: GDScript checks the members and new() of this language's classes.
func _gdscript_static_view() -> void:
	var classes := ProjectSettings.get_global_class_list().filter(func(c): return c["class"] == &"TypedGreeter")
	_check(classes.size() == 1 and classes[0]["language"] == &"Petrichor", OWN + "class_name registers a global class")
	_check(_compiles("""
var g: TypedGreeter = TypedGreeter.new()
var s: String = g.greet()
var m: String = g.message
g.message = "x"
var r = await g.echo_later(1, 1)
g.free()"""), "a typed use of the class compiles, and awaits an async method, whose result the engine sees untyped")
	_check(not _compiles("var i: int = TypedGreeter.new().greet()"), "a method's return type is checked")
	_check_errors(["Parse Error: Cannot assign a value of type String to variable \"i\" with specified type int."], "GDScript reports the return type")
	_check(not _compiles("TypedGreeter.new().message = 1"), "a property's type is checked")
	_check_errors(["Parse Error: Cannot assign a value of type \"int\" as \"String\".", "Parse Error: Value of type \"int\" cannot be assigned to a variable of type \"String\"."], "GDScript reports the property's type")
	# GDScript treats an unknown method on any object type as an unsafe access
	# (a warning), not an error (modules/gdscript/gdscript_analyzer.cpp:3750-3757).
	_check(_compiles("TypedGreeter.new().nope()") == _compiles("Node.new().nope()"), "an unknown method is treated as on a native class")
	_check(not _compiles("TypedGreeter.new().echo_later(1)"), "a method's argument count is checked")
	_check_errors(["Parse Error: Too few arguments for \"echo_later()\" call. Expected at least 2 but received 1."], "GDScript reports the argument count")
	_check(not _compiles("TypedGreeter.new(1)"), "new() checks its arguments")
	_check_errors(["Parse Error: Too many arguments for \"new()\" call. Expected at most 0 but received 1."], "GDScript reports the arguments of new()")
	_check(_compiles("RestCheck.new(1, \"x\").free()"), "new() takes the arguments of an _init with a rest parameter")
	_check(not _compiles("var s: Array[String] = TypedGreeter.new().scores()"), "a method's typed array result is checked")
	_check_errors(["Parse Error: Cannot assign a value of type Array[int] to variable \"s\" with specified type Array[String]."], "GDScript reports the typed array result")
	_check(not _compiles("var n: Node2D = TypedGreeter.new()"), "new() has the type of the class")
	_check_errors(["Parse Error: Cannot assign a value of type res://language/typed_greeter.pet to variable \"n\" with specified type Node2D."], OWN + "GDScript reports the type of new()")
	# With redundant_await raised to an error in this project, awaiting a call
	# typed String fails.
	_check(not _compiles("var r = await TypedGreeter.new().greet()"), "awaiting a typed result is a redundant await")
	_check_errors(["Parse Error: \"await\" keyword is unnecessary because the expression isn't a coroutine nor a signal. (Warning treated as error.)"], "GDScript reports the redundant await")


# Architecture §6.6: the uses of a value that GDScript holds as an int or a
# float, after which a migration writes its slot float.
func _number_uses(x) -> Array:
	var sum := 0.5
	sum += x
	var difference := 0.5
	difference -= x
	var product := 0.5
	product *= x
	var quotient := 0.5
	quotient /= x
	var typed: float = x
	return [
		x + 0.5, 0.5 + x, x - 0.5, 0.5 - x, x * 0.5, 0.5 * x, x / 0.5, 0.5 / x, x ** 0.5, 0.5 ** x,
		sum, difference, product, quotient,
		x == 3, x != 3, x < 4, x > 2, x <= 3, x >= 3, x == 3.0, x < 3.5, 3 == x, 2.5 < x,
		_float_of(x), sin(x), Vector2(x, 0), typed, _returned(x),
		float(x),
	]


func _float_of(value: float) -> float:
	return value


func _returned(value) -> float:
	return value


func _compiles(body: String) -> bool:
	var script := GDScript.new()
	script.source_code = "extends Node\n\nfunc f() -> void:\n\t" + body.strip_edges().replace("\n", "\n\t") + "\n"
	return script.reload() == OK


# Spec §4.3: a scene stores an exported struct or enum with payloads as the
# Dictionary that encodes it (§10.1), which the entry check decodes.
func _struct_exports() -> void:
	var base: ExportCheck = load("res://language/export_base.tscn").instantiate()
	var derived: ExportCheck = load("res://language/export_derived.tscn").instantiate()
	_check(base.hit == {"damage": 5, "crit": true} and base.order == {"$variant": "MOVE", "target": Vector3(1, 2, 3)} and base.described() == "5 true (1.0, 2.0, 3.0)", "a scene sets an exported struct and enum with payloads, which GDScript reads encoded")
	_check(derived.hit == {"damage": 7, "crit": false} and derived.described() == "7 false (1.0, 2.0, 3.0)", "a scene inheriting another replaces the whole value, and a field it leaves out takes its default")
	add_child(derived)
	_check(derived.later == {"$variant": "WAIT"}, "an export that must be assigned, which the base scene assigns")
	derived.free()
	base.free()
	_check_errors([], "the scenes' values decode without errors")
	var reverts: Resource = load("res://language/export_revert.pet").new()
	var reverted := {}
	for name in ["hit", "strong", "order", "idle", "maybe", "result", "nothing", "rolled"]:
		reverted[name] = reverts.property_get_revert(name) if reverts.property_can_revert(name) else "none"
	_check(reverted == {"hit": {"damage": 3, "crit": false, "tags": [], "mark": 1}, "strong": {"damage": 9, "crit": false, "tags": [], "mark": null}, "order": {"$variant": "MOVE", "target": Vector3(1, 2, 3), "speed": 2.0}, "idle": {"$variant": "WAIT"}, "maybe": {"damage": 3, "crit": true, "tags": [], "mark": 1}, "result": {"$variant": "Ok", "value": 2}, "nothing": {"$variant": "Ok"}, "rolled": "none"}, "an export reverts to its initial value encoded, and to none that code computes: %s" % [reverted])
	var go: Dictionary = reverts.get_script().get_script_method_list().filter(func(m): return m.name == "go")[0]
	_check(go.default_args == [{"$variant": "WAIT"}], "a default argument of an enum with payloads is listed encoded: %s" % [go.default_args])


# Spec §8.4: program errors name a script's types as compile errors do, by
# its file's class_name, or else by its path, which tells apart files of the
# same name, followed by the names inside the file.
func _error_names() -> void:
	const LEFT := "res://language/same_name/left/unit.pet"
	var left: RefCounted = load(LEFT).new()
	var right: RefCounted = load("res://language/same_name/right/unit.pet").new()
	left.callv("take_leaf", [RefCounted.new()])
	left.callv("take_hit", [1])
	left.callv("take_maybe", ["x"])
	left.callv("take_hits", [[1]])
	left.callv("take_mode", [7])
	left.callv("take_watched", [RefCounted.new()])
	var structs := StructCheck.new()
	structs.callv("take_twig", [1])
	structs.free()
	_check_errors([
		"unit.pet:17: Argument \"leaf\" of take_leaf(): expected %s.Leaf, found RefCounted." % LEFT,
		"unit.pet:21: Argument \"hit\" of take_hit(): expected %s.Hit, found int." % LEFT,
		"unit.pet:25: Argument \"hit\" of take_maybe(): expected %s.Hit?, found String." % LEFT,
		"unit.pet:29: Argument \"hits\" of take_hits(): expected Array[%s.Hit], found Array." % LEFT,
		"unit.pet:33: Argument \"mode\" of take_mode(): expected %s.Mode, found 7, which is none of its values." % LEFT,
		"unit.pet:37: Argument \"watched\" of take_watched(): expected %s.Watched, found RefCounted." % LEFT,
		"struct_check.pet:277: Argument \"twig\" of take_twig(): expected StructCheck.Inner.Twig, found int.",
	], OWN + "program errors name an inner class, a struct, an enum and an interface by the class_name of their file, or else by its path, also in an Option and a container")
	left.call("take_hit", right.hits_out()[0])
	_check_errors(["unit.pet:21: Argument \"hit\" of take_hit(): expected %s.Hit, found res://language/same_name/right/unit.pet.Hit." % LEFT], OWN + "two structs of files of the same name in one program error are told apart by their paths")
	left.unwrap_hit()
	_check_errors(["unit.pet:47: unwrap() found Err(%s.Hit(damage = 3))." % LEFT], OWN + "a value in a program error names its struct as the error names types")
	# GDScript printing a container of this language shows no error, and keeps
	# the struct's own name.
	_check(str(left.hits_out()) == "[Hit(damage = 3)]", OWN + "a box prints its struct by its own name: %s" % [left.hits_out()])
	# Spec §5.3: a ConversionError's message is the entry check's error.
	var message: String = left.hit_error({"damage": "x"})
	left.callv("take_hit", [{"damage": "x"}])
	_check_errors(["unit.pet:21: Argument \"hit\" of take_hit(): %s." % message], OWN + "the message of try_from() is the entry check's error, word for word")
	_check(message == "%s.Hit.damage: expected int, found String" % LEFT, OWN + "the message of try_from() names a struct of a file without class_name by its path: %s" % message)
	left.callv("take_action", [Callable()])
	var grower := StructCheck.new()
	grower.callv("take_grower", [Callable()])
	grower.free()
	_check_errors([
		"unit.pet:58: Argument \"action\" of take_action(): expected func(%s.Leaf) -> %s.Hit, found a null Callable." % [LEFT, LEFT],
		"struct_check.pet:281: Argument \"grow\" of take_grower(): expected func(StructCheck.Inner.Twig) -> StructCheck.Inner.Twig, found a null Callable.",
	], OWN + "a program error names the types in a function type by the class_name of their file, or else by its path")


# A GDScript inner class, whose script has no path.
class InnerNode extends Node:
	pass
