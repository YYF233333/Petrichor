extends SceneTree

# Each row of src/library on values from here, through a program that Lean has
# admitted (tests/library/rows.py): what it gives, what it leaves in a
# container, and how often it holds an object. Quits with the number that is
# wrong.

var rows: RefCounted
var wrong := 0
var count := 0
var done := false

# Slots that are never empty: the lowering takes no load of one yet.
const NEVER_EMPTY := ["array.size", "array.writable", "packed.size", "dict.size", "dict.writable"]
const NOT_YET := "not yet"

func method(name: String, types: Array, more: String) -> String:
	var all := name.replace(".", "_")
	var other := RegEx.create_from_string("\\W+")
	for t: String in types:
		all += "__" + other.sub(t.replace("?", "_opt"), "_", true).trim_prefix("_").trim_suffix("_")
	return all + more

# [value], which is null for a row that gives nothing or what the engine has no
# value for, or the kind of the error.
func ask(name: String, types: Array, args: Array):
	count += 1
	var called := method(name, types, "")
	if name in ["array.at", "packed.at"] and args.size() == 3:
		called += "__set"
	if not rows.has_method(called):
		return NOT_YET if name in NEVER_EMPTY else "no method " + called
	var got = rows.callv(called, args)
	var report := PetExecTest.take_report()
	return report.get_slice(": ", 1).get_slice(" ", 0) if report else [got]

func expect(got, want, what: String) -> void:
	if typeof(got) != typeof(want) or var_to_str(got) != var_to_str(want):
		wrong += 1
		print("  %s: %s, not %s" % [what, var_to_str(got).left(200), var_to_str(want)])

# Whether a call takes the container, which the engine has typed for it: what it
# holds has to fit the language's type too, but for objects that are gone.
func enters(type: String, container, takes: bool) -> void:
	expect(rows.callv(method("value.copy", [type], ""), [container]) != null, takes, "%s takes %s" % [type, container])

func is_(name: String, types: Array, args: Array, want) -> void:
	var shown := str(args)
	var got = ask(name, types, args)
	if got is String and got == NOT_YET:
		return
	if want is Array and want.is_empty():
		want = [null]
	if typeof(got) != typeof(want) or var_to_str(got) != var_to_str(want):
		wrong += 1
		print("  %s%s%s: %s, not %s" % [name, types, shown, var_to_str(got), var_to_str(want)])

func after(name: String, types: Array, args: Array, want, left) -> void:
	if not rows.has_method(method(name, types, "")):
		return
	is_(name, types, args, want)
	if var_to_str(args[0]) != var_to_str(left):
		wrong += 1
		print("  %s%s leaves %s, not %s" % [name, types, args[0], left])

func typed(t: int, items: Array) -> Array:
	return Array(items, t, &"", null)

# Only an error in this script leaves the tests before they are done.
func _process(_delta: float) -> bool:
	if not done:
		quit(1)
	return true

func _initialize() -> void:
	rows = RefCounted.new()
	rows.set_script(PetExecTest.load_core_e("res://rows.e"))
	if rows.get_script() == null:
		quit(1)
		return
	var ints := func(xs): return typed(TYPE_INT, xs)
	# texts
	is_("text.length", [], ["äöü 日本"], [6])
	is_("text.eq", [], ["a", "a"], [true])
	is_("text.less", [], ["a", "B"], [false])
	is_("text.less", [], ["B", "a"], [true])
	is_("text.concat", [], ["a", "ß"], ["aß"])
	is_("text.name", [], ["a"], [&"a"])
	is_("text.path", [], ["a/b:c"], [^"a/b:c"])
	is_("text.of_name", [], [&"a"], ["a"])
	is_("text.of_path", [], [^"a/b:c"], ["a/b:c"])
	is_("text.char", [], [0x65e5], ["日"])
	is_("text.char", [], [0xD800], "CharCode")
	is_("text.char", [], [0x110000], "CharCode")
	is_("text.char", [], [-1], "CharCode")
	is_("text.ord", [], ["日"], [0x65e5])
	is_("text.ord", [], ["ab"], "OrdLength")
	is_("text.ord", [], [""], "OrdLength")
	is_("text.at", [], ["日本", 1], ["本"])
	is_("text.at", [], ["日本", -1], ["本"])
	is_("text.at", [], ["日本", 2], "IndexOutOfRange")
	is_("text.at", [], ["日本", -3], "IndexOutOfRange")
	is_("text.format", [], ["%d of %s", [1, "x"]], ["1 of x"])
	is_("text.format", [], ["%d", ["x"]], "FormatArgs")
	# values
	for t in [["int", 5], ["float", 2.5], ["bool", true], ["String", "äh"], ["Variant", "x"], ["Vector2", Vector2(1, 2)], ["int?", null], ["int?", 3], ["Array[int]", ints.call([1, 2])], ["PackedInt32Array", PackedInt32Array([1, 2])], ["Transform3D", Transform3D()], ["String?", "s"], ["Dictionary[String, int]", Dictionary({"a": 1}, TYPE_STRING, &"", null, TYPE_INT, &"", null)]]:
		is_("value.copy", [t[0]], [t[1]], [t[1]])
		if t[0] != "Transform3D": is_("value.eq", [t[0]], [t[1], t[1]], [true])
	is_("value.text", ["int"], [5], ["5"])
	is_("value.text", ["float"], [2.0], ["2.0"])
	is_("value.text", ["String"], ["a\"b"], ["a\"b"])
	is_("value.text", ["bool"], [true], ["true"])
	is_("value.text", ["int?"], [null], ["None"])
	is_("value.text", ["int?"], [3], ["Some(3)"])
	is_("value.text", ["String?"], ["x"], ["Some(\"x\")"])
	is_("value.text", ["Array[int]"], [ints.call([1, 2])], [str([1, 2])])
	is_("value.text", ["Array[String]"], [typed(TYPE_STRING, ["a", "b"])], [str(["a", "b"])])
	is_("value.text", ["Variant"], [["a", &"n", ^"p", 1.0, null, {"k": 2}]], [str(["a", &"n", ^"p", 1.0, null, {"k": 2}])])
	is_("value.text", ["Variant"], [null], [str(null)])
	is_("value.text", ["Dictionary[String, int]"], [Dictionary({"a": 1}, TYPE_STRING, &"", null, TYPE_INT, &"", null)], [str({"a": 1})])
	is_("value.text", ["PackedInt32Array"], [PackedInt32Array([1, 2])], [str(PackedInt32Array([1, 2]))])
	is_("value.text", ["PackedStringArray"], [PackedStringArray(["a", "b"])], [str(PackedStringArray(["a", "b"]))])
	is_("value.text", ["Vector2"], [Vector2(1, 2)], [str(Vector2(1, 2))])
	is_("value.text", ["StringName"], [&"n"], ["n"])
	var ring := []
	ring.append(ring)
	expect(ask("value.text", ["Variant"], [ring]), ["[...]"], "ring text")
	ring.clear()
	is_("value.text", ["Dictionary[String, int]"], [Dictionary({}, TYPE_STRING, &"", null, TYPE_INT, &"", null)], [str({})])
	is_("value.text", ["Array[Node?]"], [Array([null], TYPE_OBJECT, &"Node", null)], ["[None]"])
	var deep := []
	for i in 500: deep = [deep]
	var deep2 := []
	for i in 500: deep2 = [deep2]
	expect(ask("value.eq", ["Variant"], [deep, deep2]), "CyclicOrder", "deep")
	expect(ask("value.less", ["Array"], [deep, deep2]), "CyclicOrder", "deep less")
	expect(ask("value.at_most", ["Array"], [deep, deep2]), "CyclicOrder", "deep at_most")
	while deep: deep = deep[0]
	while deep2: deep2 = deep2[0]
	var a1 := []; a1.append(a1)
	var a2 := []; a2.append([a2])
	expect(ask("value.eq", ["Variant"], [a1, a2]), "CyclicOrder", "rings")
	expect(ask("value.less", ["Array"], [a1, a2]), "CyclicOrder", "rings less")
	expect(ask("value.at_most", ["Array"], [a1, a2]), "CyclicOrder", "rings at_most")
	expect(ask("value.hash", ["Variant"], [a1])[0] is int, true, "rings hash")
	a2[0].append(1)
	expect(ask("value.eq", ["Variant"], [a1, a2]), [false], "rings 2")
	a1.clear(); a2[0].clear()
	is_("value.eq", ["Variant"], [{"a": 1, "b": [2]}, {"b": [2], "a": 1}], [true])
	is_("value.eq", ["Variant"], [{"a": 1, "b": [2]}, {"b": [3], "a": 1}], [false])
	is_("value.eq", ["Variant"], [{"a": 1}, {&"a": 1}], [true])
	is_("value.eq", ["Variant"], [{"a": 1}, {"a": 1.0}], [false])
	is_("value.eq", ["Variant"], [{NAN: 1}, {NAN: 1}], [true])
	is_("value.eq", ["Variant"], [{"a": NAN}, {"a": NAN}], [false])
	is_("value.eq", ["Variant"], [{{"x": 1, "y": 2}: 1, {"y": 2, "x": 1}: 2}, {{"x": 1, "y": 2}: 2, {"y": 2, "x": 1}: 1}], [true])
	is_("value.eq", ["Variant"], [{{"x": 1, "y": 2}: 1, {"y": 2, "x": 1}: 2}, {{"x": 1, "y": 2}: 2, {"y": 2, "x": 1}: 2}], [false])
	is_("value.hash", ["Variant"], [{"x": 1, "y": 2}], ask("value.hash", ["Variant"], [{"y": 2, "x": 1}]))
	is_("value.eq", ["Variant"], [1, 1.0], [false])
	is_("value.eq", ["float"], [NAN, NAN], [false])
	is_("value.eq", ["Variant"], ["a", &"a"], [true])
	is_("value.eq", ["Variant"], [[1, [2]], [1, [2]]], [true])
	is_("value.eq", ["Array[float]"], [typed(TYPE_FLOAT, [NAN]), typed(TYPE_FLOAT, [NAN])], [false])
	is_("value.eq", ["int?"], [null, 1], [false])
	is_("value.eq_to", ["int", "float"], [1, 1.0], [true])
	is_("value.eq_to", ["int", "float"], [9007199254740993, 9007199254740992.0], [false])
	is_("value.eq_to", ["String", "StringName"], ["a", &"a"], [true])
	is_("value.eq_to", ["int?", "int"], [1, 1], [true])
	is_("value.eq_to", ["int?", "Variant"], [1, 1], [true])
	is_("value.eq_to", ["int?", "Variant"], [null, null], [true])
	is_("value.eq_to", ["int?", "Variant"], [1, 1.0], [false])
	is_("value.eq_to", ["Array[Node?]", "Array"], [Array([null], TYPE_OBJECT, &"Node", null), [null]], [true])
	is_("value.eq", ["Variant"], [[1], [1.0]], [false])
	is_("value.less", ["int"], [1, 2], [true])
	is_("value.less", ["float"], [NAN, 1.0], [false])
	is_("value.less", ["int?"], [null, -5], [true])
	is_("value.less", ["int?"], [-5, null], [false])
	is_("value.less", ["Array[int]"], [ints.call([1, 2]), ints.call([1, 2, 0])], [true])
	is_("value.less", ["Array[float]"], [typed(TYPE_FLOAT, [NAN, 1.0]), typed(TYPE_FLOAT, [NAN, 2.0])], [false])
	is_("value.at_most", ["int"], [2, 2], [true])
	is_("value.at_most", ["float"], [NAN, NAN], [false])
	is_("value.hash", ["float"], [0.0], ask("value.hash", ["float"], [-0.0]))
	is_("value.hash", ["Variant"], ["a"], ask("value.hash", ["Variant"], [&"a"]))
	is_("variant.isNil", [], [null], [true])
	is_("variant.isNil", [], [0], [false])
	is_("variant.kind", [], [2.5], [TYPE_FLOAT])
	is_("variant.of", ["int"], [5], [5])
	is_("variant.as", ["int"], [5], [5])
	is_("variant.as", ["int"], [5.0], [null])
	is_("variant.as", ["String"], [&"a"], [null])
	is_("variant.as", ["Array[int]"], [ints.call([1])], [ints.call([1])])
	is_("variant.as", ["Array[int]"], [[1]], [null])
	is_("variant.construct", ["int"], [2.7], [2])
	is_("variant.construct", ["int"], [NAN], "FloatToInt")
	is_("variant.construct", ["int"], ["12"], [12])
	is_("variant.construct", ["Color"], [5], "ConstructFailed")
	is_("variant.construct", ["String"], [5], "ConstructFailed")
	is_("variant.construct", ["String"], [&"x"], ["x"])
	is_("variant.construct", ["float"], [null], "ConstructFailed")
	is_("value.encode", ["int?"], [null], [null])
	# arrays
	is_("array.new", ["int"], [], [ints.call([])])
	is_("array.size", ["int"], [ints.call([1, 2])], [2])
	is_("array.at", ["int"], [ints.call([1, 2]), 1], [2])
	is_("array.at", ["Variant"], [[1, "x"], 1], ["x"])
	after("array.at", ["int"], [ints.call([1, 2]), 1, 7], [], ints.call([1, 7]))
	after("array.at", ["String"], [typed(TYPE_STRING, ["a", "b"]), 0, "c"], [], typed(TYPE_STRING, ["c", "b"]))
	after("array.push", ["String"], [typed(TYPE_STRING, ["a"]), "b"], [], typed(TYPE_STRING, ["a", "b"]))
	after("array.insert", ["int"], [ints.call([1, 2]), 1, 9], [], ints.call([1, 9, 2]))
	after("array.insert", ["int"], [ints.call([1, 2]), 2, 9], [], ints.call([1, 2, 9]))
	after("array.remove", ["String"], [typed(TYPE_STRING, ["a", "b", "c"]), 1], ["b"], typed(TYPE_STRING, ["a", "c"]))
	after("array.swap_all", ["int"], [ints.call([1, 2]), ints.call([3])], [ints.call([1, 2])], ints.call([3]))
	is_("array.duplicate", ["int"], [ints.call([1, 2])], [ints.call([1, 2])])
	is_("array.admit", ["Variant"], [[], 2.5], [2.5])
	var frozen: Array = ints.call([1])
	is_("array.writable", ["int"], [frozen], [true])
	ask("array.freeze", ["int"], [frozen])
	is_("array.writable", ["int"], [frozen], [false])
	# packed
	after("packed.push", ["PackedByteArray"], [PackedByteArray([1]), 257], [false], PackedByteArray([1, 1]))
	after("packed.at", ["PackedStringArray"], [PackedStringArray(["a", "b"]), 1, "c"], [], PackedStringArray(["a", "c"]))
	after("packed.at", ["PackedInt32Array"], [PackedInt32Array([1, 2]), 0, 1 << 32], [], PackedInt32Array([0, 2]))
	is_("packed.at", ["PackedFloat32Array"], [PackedFloat32Array([0.5]), 0], [0.5])
	is_("packed.at", ["PackedVector2Array"], [PackedVector2Array([Vector2(2, 3)]), 0], [Vector2(2, 3)])
	is_("packed.at", ["PackedStringArray"], [PackedStringArray(["a"]), 0], ["a"])
	# At this boundary the compiler has already normalized negative indices.
	is_("packed.at", ["PackedStringArray"], [PackedStringArray(["a"]), -1], "IndexOutOfRange")
	is_("packed.at", ["PackedVector2Array"], [PackedVector2Array([Vector2()]), 1], "IndexOutOfRange")
	is_("packed.at", ["PackedInt32Array"], [PackedInt32Array([1]), 1, 7], "IndexOutOfRange")
	is_("packed.size", ["PackedVector2Array"], [PackedVector2Array([Vector2()])], [1])
	is_("packed.new", ["PackedColorArray"], [], [PackedColorArray()])
	after("packed.insert", ["PackedInt64Array"], [PackedInt64Array([1, 3]), 1, 2], [0], PackedInt64Array([1, 2, 3]))
	after("packed.remove", ["PackedInt64Array"], [PackedInt64Array([1, 3]), 0], [], PackedInt64Array([3]))
	after("packed.resize", ["PackedInt64Array"], [PackedInt64Array([1, 3]), 1], [0], PackedInt64Array([1]))
	is_("packed.copy", ["PackedInt64Array"], [PackedInt64Array([1, 3])], [PackedInt64Array([1, 3])])
	is_("packed.from_array", ["PackedVector2Array", "Variant"], [[Vector2i(1, 2)]], [PackedVector2Array([Vector2(1, 2)])])
	is_("packed.from_array", ["PackedStringArray", "Variant"], [[RefCounted.new()]], "ElementType")
	# dictionaries
	var d := func(x): return Dictionary(x, TYPE_STRING, &"", null, TYPE_INT, &"", null)
	is_("dict.new", ["String", "int"], [], [d.call({})])
	is_("dict.size", ["String", "int"], [d.call({"a": 1})], [1])
	is_("dict.value", ["String", "int"], [d.call({"a": 1}), "a"], [1])
	is_("dict.value", ["String", "int"], [d.call({"a": 1}), "b"], [null])
	is_("dict.key", ["String", "int"], [d.call({"a": 1}), "a"], ["a"])
	is_("dict.key", ["String", "int"], [d.call({"a": 1}), "b"], [null])
	after("dict.put", ["String", "int"], [d.call({"a": 1}), "a", 2], [1], d.call({"a": 2}))
	after("dict.put", ["String", "int"], [d.call({"a": 1}), "b", 2], [null], d.call({"a": 1, "b": 2}))
	after("dict.take", ["String", "int"], [d.call({"a": 1, "b": 2}), "a"], [], d.call({"b": 2}))
	after("dict.take", ["String", "int"], [d.call({"a": 1, "b": 2}), "c"], [], d.call({"a": 1, "b": 2}))
	is_("dict.keys", ["String", "int"], [d.call({"a": 1, "b": 2})], [typed(TYPE_STRING, ["a", "b"])])
	is_("dict.values", ["String", "int"], [d.call({"a": 1, "b": 2})], [ints.call([1, 2])])
	is_("dict.duplicate", ["String", "int"], [d.call({"a": 1})], [d.call({"a": 1})])
	after("dict.swap_all", ["String", "int"], [d.call({"a": 1}), d.call({"b": 2})], [d.call({"a": 1})], d.call({"b": 2}))
	var actor := RefCounted.new()
	var links := Dictionary({}, TYPE_OBJECT, &"", null, TYPE_OBJECT, &"", null)
	is_("dict.raw.set", [], [links, actor, actor], [])
	expect(links.get(actor) == actor, true, "an object key and value with no class restriction")
	is_("dict.raw.has", [], [{"a": 1}, &"a"], [true])
	after("dict.raw.set", [], [{"a": 1}, "b", 2], [], {"a": 1, "b": 2})
	after("dict.raw.erase", [], [{"a": 1}, "a"], [true], {})
	after("dict.raw.set", [], [d.call({}), "b", 2.0], [], d.call({"b": 2}))
	is_("dict.raw.set", [], [d.call({}), "b", "x"], "ElementType")
	after("dict.raw.insert", [], [d.call({"a": 1}), &"a", 2.0], [], d.call({"a": 1}))
	after("dict.raw.insert", [], [d.call({}), &"b", 2.0], [], d.call({"b": 2}))
	is_("dict.raw.insert", [], [d.call({"a": 1}), "a", 1.5], "ElementType")
	# copies
	var nested := [[1, 2], {"k": [3]}]
	var copy = ask("value.deep_copy", ["Variant"], [nested])[0]
	nested[0].append(9)
	if var_to_str(copy) != var_to_str([[1, 2], {"k": [3]}]): wrong += 1; print("  deep_copy shares")
	var ice = ask("value.freeze", ["Variant"], [nested])[0]
	if not (ice.is_read_only() and ice[0].is_read_only() and ice[1].is_read_only() and ice[1]["k"].is_read_only()) or nested.is_read_only(): wrong += 1; print("  freeze")
	var self_ring := []
	self_ring.append(self_ring)
	var ring_copy = ask("value.deep_copy", ["Variant"], [self_ring])[0]
	if not is_same(ring_copy, ring_copy[0]) or is_same(ring_copy, self_ring): wrong += 1; print("  ring")
	self_ring.clear()
	ring_copy.clear()
	counts()
	entry()
	expect(PetExecTest.finds_binding(0), false, "the handle 0")
	rows = null
	expect(PetExecTest.finds_binding(0), false, "the handle 0 after a binding has ended")
	print("%d asked, %d wrong" % [count, wrong])
	var calls = load("res://calls_test.gd").new()
	calls.run(self)
	wrong += calls.wrong + int(not calls.done)
	wrong += load("res://engine_test.gd").new().run()
	done = true
	quit(wrong)

func held(name: String, types: Array, make: Callable, more: int) -> void:
	# The object is held `more` times more once the row has run, and as often as
	# before when everything is gone.
	var o := RefCounted.new()
	var before := o.get_reference_count()
	var args: Array = make.call(o)
	var with := o.get_reference_count()
	var got = ask(name, types, args)
	got = null
	var now := o.get_reference_count()
	if now - with != more: wrong += 1; print("  %s%s: held %d times more, not %d" % [name, types, now - with, more])
	args.clear()
	args = []
	if o.get_reference_count() != before: wrong += 1; print("  %s%s: held %d times at the end, not %d" % [name, types, o.get_reference_count(), before])

func counts() -> void:
	var objects := func(xs): return Array(xs, TYPE_OBJECT, &"RefCounted", null)
	var other := RefCounted.new()
	var R := ["RefCounted"]
	for t in ["RefCounted", "RefCounted?", "Variant", "Array[RefCounted]"]:
		var value := func(o): return [o] if t.begins_with("R") or t == "Variant" else [objects.call([o])]
		held("value.copy", [t], value, 0)
		held("value.text", [t], value, 0)
	held("value.eq", R, func(o): return [o, o], 0)
	held("value.deep_copy", ["Variant"], func(o): return [[o, [o]]], 0)
	held("value.freeze", ["Variant"], func(o): return [{o: o}], 0)
	held("array.at", R, func(o): return [objects.call([o]), 0], 0)
	held("array.at", R, func(o): return [objects.call([o]), 0, other], -1)
	held("array.at", R, func(o): return [objects.call([other]), 0, o], 1)
	held("array.push", R, func(o): return [objects.call([]), o], 1)
	held("array.push", ["Variant"], func(o): return [[], o], 1)
	held("array.insert", R, func(o): return [objects.call([other]), 0, o], 1)
	held("array.remove", R, func(o): return [objects.call([o, other]), 0], -1)
	held("array.swap_all", R, func(o): return [objects.call([o]), objects.call([other])], -1)
	held("array.duplicate", R, func(o): return [objects.call([o])], 0)
	held("array.admit", ["Variant"], func(o): return [[], o], 0)
	var D := ["String", "RefCounted"]
	var d := func(x): return Dictionary(x, TYPE_STRING, &"", null, TYPE_OBJECT, &"RefCounted", null)
	held("dict.value", D, func(o): return [d.call({"a": o}), "a"], 0)
	held("dict.put", D, func(o): return [d.call({}), "a", o], 1)
	held("dict.put", D, func(o): return [d.call({"a": o}), "a", other], -1)
	held("dict.take", D, func(o): return [d.call({"a": o}), "a"], -1)
	held("dict.values", D, func(o): return [d.call({"a": o})], 0)
	held("dict.raw.set", [], func(o): return [{}, o, o], 2)
	held("dict.raw.get", [], func(o): return [{1: o}, 1], 0)
	held("dict.raw.erase", [], func(o): return [{1: o}, 1], -1)
	held("variant.of", R, func(o): return [o], 0)
	held("variant.of", ["RefCounted?"], func(o): return [o], 0)
	held("variant.as", R, func(o): return [o], 0)
	held("container.bare", ["Array[RefCounted]"], func(o): return [objects.call([o])], 0)
	held("array.raw", R, func(o): return [objects.call([o])], 0)
	held("text.format", [], func(o): return ["%s", [o]], 0)

func entry() -> void:
	var alive := Node.new()
	var gone := Node.new()
	var nodes: Array[Node] = [alive, gone]
	var table: Dictionary[Node, int] = {null: 1, alive: 2, gone: 3}
	gone.free()
	enters("Array[Node]", nodes, true)
	enters("Array[Array[Node]]", Array([nodes], TYPE_ARRAY, &"", null), true)
	enters("Dictionary[Node?, int]", table, true)
	var other: Dictionary[Node, int] = table.duplicate()
	expect(other.size(), 2, "the engine's own copy of a table with a key that is gone")
	is_("value.eq", ["Dictionary[Node?, int]"], [table, table], [true])
	is_("value.eq", ["Dictionary[Node?, int]"], [table, other], [false])
	var frozen: Dictionary = ask("value.freeze", ["Dictionary[Node?, int]"], [table])[0]
	expect(frozen.is_read_only(), true, "frozen table with a key that is gone is read-only")
	expect(frozen.size(), 3, "frozen table keeps a key that is gone")
	is_("value.eq", ["Dictionary[Node?, int]"], [frozen, table], [true])
	nodes.append(null)
	enters("Array[Node]", nodes, false)
	enters("Array[Node?]", nodes, true)
	enters("Array[Array[Node]]", Array([nodes], TYPE_ARRAY, &"", null), false)
	enters("Array[script.Rows.Mode]", Array([1, 2], TYPE_INT, &"", null), true)
	enters("Array[script.Rows.Mode]", Array([1, 3], TYPE_INT, &"", null), false)
	enters("Array[Node]", [alive], false)
	alive.free()
