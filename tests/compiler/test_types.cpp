#include "doctest.h"
#include "helpers.h"

using namespace petrichor;
using namespace petrichor::tests;

// Built-in value types and engine objects (spec §3.1, §3.3, §5, §10).

TEST_CASE("operators follow the engine's table (spec §5.1)") {
	CHECK(type_of("Vector2(1, 2) * 2.0") == "Vector2");
	CHECK(type_of("Vector2i(1, 2) * 2.0") == "Vector2");
	CHECK(type_of("2.0 * Vector3(1, 2, 3)") == "Vector3");
	CHECK(type_of("Vector3(1, 2, 3) / 30") == "Vector3");
	CHECK(type_of("-Vector3(1, 2, 3)") == "Vector3");
	CHECK(type_of("7 / 2") == "int");
	CHECK(contains(type_of("Vector2(1, 2) + Vector2i(1, 2)"), "Invalid operands Vector2 and Vector2i"));
}

// GDScript's unary + gives its operand, for the types whose operator table
// has it (core/variant/variant_op.cpp:468-478; 6b1d992).
TEST_CASE("unary + gives its operand, of the types the engine's table gives it to (spec §1.2, §5.1)") {
	CHECK(type_of("+1") == "int");
	CHECK(type_of("-+1.5") == "float");
	CHECK(type_of("+Vector3(1, 2, 3)") == "Vector3");
	CHECK(type_of("+Color.RED") == "Color");
	CHECK(contains(type_of("+\"a\""), "Cannot apply unary + to a value of type String."));
	CHECK(contains(type_of("+v", "var v: Variant = 1"), "Cannot use \"+\" on a Variant."));
	CHECK(errors_of("const N := +3\nconst M: int = -+N\nconst V := +Vector2(1, 2)\n").empty());
	// Arrow scripts/core/central_mind.gd:2726, netfox addons/netfox/network-time.gd:452,
	// resources_spreadsheet_view addons/resources_spreadsheet_view/text_editing_utils.gd:69.
	require_ok(compile(in_function("history_rotate(+1)\nvar clock_stretch_f := inverse_lerp(-ticktime, +ticktime, clock_diff)\nif offset == +1:\n\tprint(clock_stretch_f)",
			"func history_rotate(by: int) -> void:\n\tpass\n\nfunc f(ticktime: float, clock_diff: float, offset: int) -> void:")));
}

TEST_CASE("objects compare by identity, never when neither class extends the other (spec §5.2)") {
	const std::string setup = "var node := Node.new()\nvar node2d := Node2D.new()\nvar label := Label.new()\nvar maybe: Node? = None";
	CHECK(type_of("node == node2d and node2d != node and maybe == node and node2d != maybe and maybe == maybe", setup) == "bool");
	CHECK(contains(type_of("label == node2d", setup), "Label and Node2D are never the same object, since neither class extends the other."));
	// So are tasks (spec §5.2).
	CHECK(contains(type_of("t != u", "var t: Task[int]? = None\nvar u: Task[String]? = None"), "Task[int] and Task[String] are never the same task, since neither result type is the other."));
	const auto result = compile("interface Hit:\n\tfunc hit()\n\nfunc f(h: Hit, l: Label, m: Node?) -> bool:\n\treturn h == l and l != m\n");
	REQUIRE_MESSAGE(result.ok(), messages(result));
	const bytecode::Function &f = function_named(result.module, "f");
	const size_t first = find_instruction(f, bytecode::Op::SAME_OBJECT);
	CHECK(f.code[first + 1] == 0);
	size_t second = first + bytecode::instruction_length(f.code.data() + first);
	while (bytecode::Op(f.code[second]) != bytecode::Op::SAME_OBJECT) {
		second += bytecode::instruction_length(f.code.data() + second);
	}
	CHECK(f.code[second + 1] == 2); // m, on the right, is a T?.
}

TEST_CASE("a class names the constants and enums of its engine base by bare name (spec §4.1)") {
	CHECK(type_of("NOTIFICATION_PREDELETE == 1 and self.NOTIFICATION_PREDELETE == 1") == "bool");
	CHECK(contains(type_of("PROCESS_MODE_ALWAYS"), "Node.ProcessMode"));
	const auto typed = compile(in_function("var mode: ProcessMode = PROCESS_MODE_ALWAYS\nvar again := ProcessMode(0)\nprint(mode == again)\nvar NOTIFICATION_PREDELETE := \"a local first\"\nprint(NOTIFICATION_PREDELETE.length())"));
	REQUIRE_MESSAGE(typed.ok(), messages(typed));
	CHECK(!errors_of(in_function("print(PROCESS_MODE_ALWAYS)", "func f() -> void:", "RefCounted")).empty());
	// So it declares nothing by those names, or by those of its properties
	// and signals, or as script.
	const std::string taken = " of Node2D, which this class extends.";
	CHECK(errors_of("extends Node2D\nconst NOTIFICATION_PREDELETE = 2\n") == std::vector<std::string>{ "2:7: \"NOTIFICATION_PREDELETE\" is already a constant" + taken });
	CHECK(has_error("extends Node2D\nvar PROCESS_MODE_ALWAYS := 1\n", "is already a constant" + taken));
	CHECK(has_error("extends Node2D\nenum { PROCESS_MODE_INHERIT, owner }\n", "\"owner\" is already a property" + taken));
	CHECK(has_error("extends Node2D\nenum ProcessMode { A }\n", "is already an enum" + taken));
	CHECK(has_error("extends Node2D\npub var position := Vector2.ZERO\n", "is already a property" + taken));
	CHECK(has_error("extends Node2D\nstatic var ready := 1\n", "is already a signal" + taken));
	CHECK(errors_of("extends Node2D\nsignal ready\n") == std::vector<std::string>{ "2:8: \"ready\" is already a signal" + taken });
	CHECK(has_error("extends Node2D\nclass script:\n\tpass\n", "\"script\" is already a property" + taken));
	// Nor a function by a property's name (spec §4.1).
	CHECK(errors_of("extends Node2D\nfunc position() -> int:\n\treturn 1\n") == std::vector<std::string>{ "2:6: \"position\" is already a property" + taken });
	CHECK(has_error("extends RefCounted\nstatic func script() -> void:\n\tpass\n", "\"script\" is already a property of RefCounted"));
	CHECK(errors_of("extends RefCounted\nconst PROCESS_MODE_ALWAYS = 9\nvar position := 1\nsignal ready\n").empty());
	// In an inner class, GDScript takes the name of a class around it first.
	const std::string ambiguous = "extends RefCounted\nconst PROCESS_MODE_ALWAYS = 9\nclass Inner extends Node:\n\tfunc f() -> int:\n\t\treturn PROCESS_MODE_ALWAYS\n";
	INFO(messages(compile(ambiguous)));
	CHECK(has_error(ambiguous, "\"PROCESS_MODE_ALWAYS\" is both a name of Node"));
	CHECK(has_error("extends RefCounted\nenum ProcessMode { A }\nclass Inner extends Node:\n\tvar m: ProcessMode\n", "\"ProcessMode\" is both a name of Node"));
	CHECK(errors_of("extends RefCounted\nclass Inner extends Node:\n\tfunc f() -> bool:\n\t\treturn PROCESS_MODE_ALWAYS == ProcessMode(3)\n").empty());
	// So is a property or a signal, which self names.
	const std::string outer = "extends RefCounted\nconst PROCESS_MODE_ALWAYS = 9\nconst position := Vector2(7, 0)\nconst ready := 1\nclass Inner extends Node2D:\n\tfunc f() -> float:\n\t\t";
	CHECK(has_error(outer + "return position.x\n", "\"position\" is both a name of Node2D"));
	CHECK(has_error(outer + "print(ready)\n\t\treturn 0.0\n", "write self.ready or"));
	CHECK(errors_of(outer + "print(self.ready, self.PROCESS_MODE_ALWAYS)\n\t\treturn self.position.x\n").empty());
	// A method as a value too, where a class around has a constant, an enum,
	// an enum value or an inner class of its name, but not in a call.
	const std::string around = "extends RefCounted\nenum { queue_free }\nconst get_parent = 1\n\nclass Panel extends Node:\n\tfunc f() -> void:\n\t\t";
	CHECK(has_error(around + "var v := queue_free\n", "write self.queue_free or"));
	CHECK(has_error(around + "var v := get_parent\n", "write self.get_parent or"));
	CHECK(errors_of(around + "var v := self.queue_free\n\t\tqueue_free()\n\t\tprint(get_parent())\n").empty());
}

TEST_CASE("a member or a function is not named as an engine class or a built-in type (spec §4.1)") {
	CHECK(messages(compile("extends Node\nvar Node2D := 1\nconst Vector2 = 2\nsignal Timer\nenum { String }\n\nfunc int() -> void:\n\tpass\n")) ==
			joined({ "2:5: \"Node2D\" is the name of an engine class.", "3:7: \"Vector2\" is the name of a built-in type.", "4:8: \"Timer\" is the name of an engine class.", "5:8: \"String\" is the name of a built-in type.", "7:6: \"int\" is the name of a built-in type." }));
	CHECK(messages(compile(in_function("var Node2D := 1\nfor Color in [Vector2]:\n\tmatch Color:\n\t\tvar Timer:\n\t\t\tprint(Node2D, Timer)", "func f(Vector2: int) -> void:"))) ==
			joined({ "3:8: \"Vector2\" is the name of a built-in type.", "4:6: \"Node2D\" is the name of an engine class.", "5:6: \"Color\" is the name of a built-in type.", "7:8: \"Timer\" is the name of an engine class." }));
}

TEST_CASE("an inner class named as a global enum of the engine is that class, in types too (spec §4.1)") {
	const auto errors = [](const std::string &p_source) { return messages(compile_in("extends Node\n\n" + p_source, FakeProject())); };
	CHECK(errors("class Key:\n\tvar code := 1\n\nfunc make() -> Key:\n\treturn Key.new()\n\nfunc code(k: Key) -> int:\n\treturn k.code\n").empty());
	CHECK(contains(errors("class Key:\n\tpass\n\nfunc f() -> void:\n\tvar k: Key = KEY_ESCAPE\n"), "Cannot assign a value of type Key as res://test.pet.Key."));
	CHECK(errors("class Inner:\n\tfunc f() -> Key:\n\t\treturn KEY_ESCAPE\n").empty());
}

TEST_CASE("** is int for two ints and float otherwise (spec §5.1)") {
	CHECK(type_of("2 ** 3") == "int");
	CHECK(type_of("2 ** 0.5") == "float");
	CHECK(type_of("2.0 ** -1") == "float");
	CHECK(contains(type_of("Vector2() ** 2"), "Invalid operands Vector2 and int for \"**\""));
	CHECK(errors_of(in_function("var n := 2\nn **= 3\nn **= -n", "func f() -> void:", "Node3D")).empty());
}

TEST_CASE("x in c is c.has(x), or c.contains(x) of a string, x as they take it (spec §5.1)") {
	const std::string setup = "var ids: Array[int] = [1, 2]\nvar weights: Array[float] = [1.0]\nvar names: Dictionary[String, int] = {}\nvar bytes := PackedByteArray()\nvar loose: Array = []\nvar text := \"abc\"";
	CHECK(type_of("1 in weights and 2 not in ids and not 3 in ids", setup) == "bool");
	CHECK(type_of("\"a\" in names and &\"b\" in names and 3 in bytes and \"x\" in loose", setup) == "bool");
	CHECK(type_of("\"b\" in text and &\"b\" in &\"abc\" and Vector2.ONE in [Vector2.ZERO]", setup) == "bool");
	CHECK(contains(type_of("1.5 in ids", setup), "\"in\" looks for a value of type int in Array[int], not float. Convert explicitly with int(x)."));
	CHECK(contains(type_of("\"a\" in ids", setup), "\"in\" looks for a value of type int in Array[int], not String."));
	CHECK(contains(type_of("1 in names", setup), "of type String in Dictionary[String, int], not int."));
	CHECK(contains(type_of("1 in text", setup), "of type String in String, not int."));
	CHECK(contains(type_of("1 in 5"), "Invalid operands int and int for \"in\"."));
	// In GDScript, comparisons bind tighter (gdscript_parser.h:1440-1441).
	CHECK(contains(type_of("1 in ids == ids", setup), "Invalid operands int and bool for \"in\"."));
	// On an object, a member's name.
	CHECK(type_of("\"position\" in self and &\"hp\" not in self") == "bool");
	CHECK(contains(type_of("1 in self"), "\"in\" on an object looks for a member by name, a String or StringName, not int."));
	CHECK(contains(type_of("\"hp\" in get_parent()"), "The value may be None (Node?); unwrap it first."));
}

TEST_CASE("== follows the engine's table too (spec §5.2)") {
	CHECK(type_of("Vector2(1, 2) == Vector2(1, 2)") == "bool");
	CHECK(contains(type_of("Vector2() == Vector2i()"), "Invalid operands"));
	const std::string arrays = "var ints: Array[int] = [1]\nvar floats: Array[float] = [1.0]\nvar more: Array[int] = [2]";
	CHECK(type_of("ints == more", arrays) == "bool");
	CHECK(contains(type_of("ints == floats", arrays), "Array[int] and Array[float] are equal only when both are empty"));
	CHECK(contains(type_of("ints != floats", arrays), "are equal only when both are empty"));
}

// Spec §10.7: String converts to and from StringName and NodePath, which do
// not convert to each other.
TEST_CASE("&\"…\" is a StringName and ^\"…\" a NodePath, built as the string type they go to") {
	CHECK(type_of("&\"a\"") == "StringName");
	CHECK(type_of("^\"a/b\"") == "NodePath");
	CHECK(type_of("&\"a\" == \"a\"") == "bool");
	CHECK(errors_of(in_function("var s: String = &\"a\"\nvar n: StringName = \"a\"\nvar p: NodePath = \"a\"\nvar o: StringName? = &\"a\" if s.is_empty() else \"b\"")).empty());
	CHECK(has_error(in_function("var p: NodePath = &\"a\""), "Cannot assign a value of type StringName as NodePath."));
	CHECK(has_error(in_function("var n: StringName = ^\"a\""), "Cannot assign a value of type NodePath as StringName."));
}

TEST_CASE("utility functions bound with Variant are typed by their arguments (spec §10.3)") {
	CHECK(type_of("clamp(0.5, 0.0, 1.0)") == "float");
	CHECK(type_of("abs(-3)") == "int");
	CHECK(type_of("wrap(5, 0, 3)") == "int");
	CHECK(type_of("lerp(Vector3(), Vector3(1, 1, 1), 0.5)") == "Vector3");
	CHECK(type_of("lerp(0.0, 1.0, 1)") == "float"); // An int weight converts (spec §3.14).
	CHECK(contains(type_of("lerp(0.0, 1.0, \"a\")"), "must be a number"));
	CHECK(contains(type_of("min(1.5, 1)"), "Write the int argument as a float"));
	// The fix writes each int as a float. GDScript's min() gives the argument
	// it chooses, of its own type, so only a float result keeps its meaning.
	const std::string head = "extends Node\n\nfunc f(ratio: float, i: int) -> void:\n\t";
	CHECK(fixed(head + "var r: float = clamp(i, -1, ratio)\n") == head + "var r: float = clamp(float(i), -1.0, ratio)\n");
	CHECK(fixed(head + "print(min(ratio, 1))\n") == "no such fix");
	CHECK(fixed(head + "print(min(ratio, 1))\n", "Write 1.0") == head + "print(min(ratio, 1.0))\n");
	// snapped() with an int step gives an int, the value truncated where the step is 0.
	CHECK(fixed(head + "var s: float = snapped(ratio, 2)\n") == head + "var s: float = snapped(ratio, 2.0)\n");
	CHECK(fixed(head + "var s: float = snapped(ratio, 0)\n") == "no such fix");
	CHECK(fixed(head + "var s: float = snapped(ratio, i)\n") == "no such fix");
	CHECK(contains(type_of("lerp(Vector3(), 1.0, 0.5)"), "same type"));
	CHECK(contains(type_of("clamp(\"a\", \"b\", \"c\")"), "numbers or vectors"));
}

TEST_CASE("other utility functions take the engine's types") {
	CHECK(type_of("cos(1)") == "float");
	CHECK(type_of("deg_to_rad(90)") == "float");
	CHECK(type_of("randi()") == "int");
	CHECK(type_of("str(1, \"a\")") == "String");
	CHECK(has_error(in_function("var r := randf_range(\"a\", 1.0)"), "Cannot pass a value of type String as float"));
}

TEST_CASE("members, constants and constructors of built-in types") {
	CHECK(type_of("v.y", "var v := Vector3(1, 2, 3)") == "float");
	CHECK(type_of("t.origin", "var t := Transform3D()") == "Vector3");
	CHECK(type_of("Vector3.UP") == "Vector3");
	CHECK(type_of("Vector3(1, 2, 3).normalized()") == "Vector3");
	CHECK(type_of("Vector3().lerp(Vector3.ONE, 0.5)") == "Vector3");
	CHECK(contains(type_of("v.w", "var v := Vector3()"), "Vector3 has no member \"w\""));
	CHECK(contains(type_of("Vector3.NOPE"), "no constant"));
	// The values of their enums (spec §3.7), also in constants.
	CHECK(type_of("Vector3.AXIS_Z") == "Vector3.Axis");
	CHECK(type_of("v", "const v: int = Vector2i.AXIS_Y") == "int");
	CHECK(contains(type_of("Vector3(\"a\")"), "No constructor of Vector3 takes (String)"));
}

TEST_CASE("engine properties and objects") {
	CHECK(type_of("position") == "Vector3");
	CHECK(type_of("position.y") == "float");
	CHECK(type_of("RandomNumberGenerator.new()") == "RandomNumberGenerator");
	CHECK(type_of("rng.randf_range(0, 1)", "var rng := RandomNumberGenerator.new()") == "float");
	CHECK(type_of("rng.seed", "var rng := RandomNumberGenerator.new()") == "int");
	CHECK(contains(type_of("rng.nope", "var rng := RandomNumberGenerator.new()"), "has no property"));
	CHECK(contains(type_of("RandomNumberGenerator.new(1)"), "takes no arguments"));
	CHECK(contains(type_of("Vector3"), "is a type, not a value"));
}

TEST_CASE("assignment writes members of built-in values back to their place") {
	CHECK(errors_of(in_function("position.y += 1.0\nrotation.y = 2\nvar v := Vector3()\nv.x = 1", "func f() -> void:", "Node3D")).empty());
	CHECK(errors_of(in_function("var rng := RandomNumberGenerator.new()\nrng.seed = 3")).empty());
	CHECK(has_error(in_function("Vector3(1, 2, 3).y = 2", "func f() -> void:", "Node3D"), "member of a temporary"));
	CHECK(has_error(in_function("var rng := RandomNumberGenerator.new()\nrng.seed = 1.5"), "Convert explicitly with int(x)."));
	CHECK(has_error(in_function("position = 1", "func f() -> void:", "Node3D"), "Cannot assign a value of type int as Vector3"));
}

// Spec §5.1.
TEST_CASE("a String's characters are read by index but not assigned") {
	CHECK(errors_of(in_function("var s := \"cat\"\nvar c: String = s[-1]\ns = s.erase(0).insert(0, c)")).empty());
	CHECK(has_error(in_function("var s := \"cat\"\ns[-1] = \"\""), "A String's characters cannot be assigned. Remove one with s = s.erase(i)"));
}

// Spec §3.8: containers are shared, so a method changes them in place, also
// a temporary one.
TEST_CASE("a method that changes a container changes it in place") {
	CHECK(errors_of(in_function("var a := PackedInt32Array()\na.push_back(1)\nPackedInt32Array().push_back(1)\nArray().append(1)")).empty());
	CHECK(errors_of(in_function("var rows: Array[PackedInt32Array] = []\nrows[0].push_back(1)\nvar d: Dictionary[String, PackedInt32Array] = {}\nd[\"a\"].append(1)")).empty());
}

TEST_CASE("T? is a nullable object type (spec §3.3)") {
	CHECK(errors_of("extends Node\nvar target: Node3D?\n").empty());
	CHECK(errors_of(in_function("var p: Node?\np = get_parent()")).empty());
	CHECK(type_of("rng", "var rng: RandomNumberGenerator? = RandomNumberGenerator.new()") == "RandomNumberGenerator?");
	CHECK(has_error(in_function("var n: Node = get_parent()"), "Cannot assign a value of type Node? as Node"));
	// The fixes unwrap it, failing where GDScript fails on null, or let the
	// variable hold None, as GDScript's does.
	CHECK(fixed(in_function("var n: Node = get_parent()"), "Write get_parent().unwrap()") == in_function("var n: Node = get_parent().unwrap()"));
	CHECK(fixed(in_function("var n: Node = get_parent()"), "Write Node?") == in_function("var n: Node? = get_parent()"));
	const std::string take = "\nfunc take(n: Node) -> void:\n\tpass\n";
	CHECK(fixed(in_function("take(get_parent())") + take, "Write Node?") == in_function("take(get_parent())") + "\nfunc take(n: Node?) -> void:\n\tpass\n");
	CHECK(fixed(in_function("var p := get_parent()\np.queue_free()"), "Write p.unwrap()") == in_function("var p := get_parent()\np.unwrap().queue_free()"));
	CHECK(fixed(in_function("var p := get_parent()\np.name = &\"a\""), "Write p.unwrap()") == in_function("var p := get_parent()\np.unwrap().name = &\"a\""));
	// Also where what it reads lacks more, which stays to fix; not where it
	// would write a copy.
	CHECK(fixed(in_function("var p := get_parent()\np.reset()"), "Write p.unwrap()") == in_function("var p := get_parent()\np.unwrap().reset()") + "5:2: Node has no method \"reset()\".\n");
	CHECK(fixed(in_function("var v: Vector3? = Vector3.UP\nv.x = 2.0"), "Write v.unwrap()") == "no such fix");
}

TEST_CASE("T? of a value type is an Option (spec §3.4)") {
	CHECK(errors_of(in_function("var a: int? = 5\nvar b: int?\nb = a\nvar s: String? = \"x\"\nvar f: float? = 1")).empty());
	// GDScript looks for a null in an Array, which an unwrap would fail on.
	CHECK(fixed(in_function("var a: int? = 5\nprint(a in [1, 2])"), "Write a.unwrap()") == "no such fix");
	CHECK(type_of("a.unwrap()", "var a: int? = 5") == "int");
	CHECK(type_of("s.expect(\"a name\")", "var s: String? = \"x\"") == "String");
	CHECK(type_of("v.unwrap().y", "var v: Vector3? = Vector3.UP") == "float");
	CHECK(contains(type_of("a + 1", "var a: int? = 5"), "may be None (int?); unwrap it first"));
	// An error, after which what it gives unwrapped goes on.
	CHECK(has_error(in_function("var v: Vector3? = Vector3.UP\nprint(v.y)"), "may be None (Vector3?); check it before reading"));
	CHECK(type_of("v.y", "var v: Vector3? = Vector3.UP") == "float");
	CHECK(type_of("s.length()", "var s: String? = \"x\"") == "int");
	CHECK(fixed(in_function("var s: String? = \"x\"\nprint(s.length())"), "Write s.unwrap()") == in_function("var s: String? = \"x\"\nprint(s.unwrap().length())"));
	CHECK(fixed(in_function("var a: Array[int]? = []\nprint(a[0])"), "Write a.unwrap()") == in_function("var a: Array[int]? = []\nprint(a.unwrap()[0])"));
	CHECK(type_of("a.unwrap_or(0) + a.unwrap_or_else(func(): return 1)", "var a: int? = 5") == "int");
	CHECK(type_of("a.map(func(x): return x * 0.5)", "var a: int? = 5") == "float?");
	CHECK(type_of("a.filter(func(x): return x > 0).or(3)", "var a: int? = 5") == "int?");
	// None takes its type from what the function returns.
	CHECK(type_of("a.or_else(func(): return None)", "var a: int? = 5") == "int?");
	CHECK(type_of("a.ok_or(\"none\")", "var a: int? = 5") == "Result[int, String]");
	CHECK(type_of("a.map(func(x): return a)", "var a: int? = 5") == "int??");
	CHECK(has_error(in_function("var a: int? = 5\nvar b: int = a"), "Cannot assign a value of type int? as int"));
	// Only a T is converted on the way in, not the T inside.
	CHECK(has_error(in_function("var a: int? = 5\nvar f: float? = a"), "Cannot assign a value of type int? as float?"));
	CHECK(has_error("extends Node\n\nfunc f() -> void?:\n\tpass\n", "void cannot be optional"));
}

TEST_CASE("T?? keeps both levels, and each step peels one (spec §3.4)") {
	const std::string body = "var a: int?? = None\nvar b: int?? = 3\nvar c: int? = 2\nvar d: int?? = c\nvar n: Node?? = Some(None)\nvar r: int?? = Some(None)\nprint(a == b, a == c, b == 3, n.flatten() == None)\n"
							 "if r != None:\n\tvar x: int? = r\n\tif r != None:\n\t\tvar y: int = r\n\t\tr += 1\nmatch n:\n\tNone:\n\t\tpass\n\tvar e:\n\t\tvar m: Node? = e";
	const compiler::CompileResult result = compile(in_function(body));
	REQUIRE_MESSAGE(result.ok(), messages(result));
	CHECK(type_of("r.unwrap()", "var r: int?? = Some(None)") == "int?");
	CHECK(type_of("Some(3)") == "int?");
	CHECK(contains(type_of("Some(None)"), "Some(None) does not say which type it holds"));
	CHECK(contains(type_of("c.flatten()", "var c: int? = 2"), "int? has no method \"flatten()\", which makes a T?? into a T?."));
	CHECK(has_error(in_function("var r: int?? = 1\nvar v: Variant = r"), "A Variant cannot tell its None from Some(None); pass x.flatten()."));
	CHECK(fixed(in_function("var r: int?? = 1\nvar v: Variant = r")) == in_function("var r: int?? = 1\nvar v: Variant = r.flatten()"));
	CHECK(errors_of("extends Node\nvar r: int??\n\nfunc f(x: Node??) -> int??:\n\treturn r\n").empty());
}

TEST_CASE("null does not test a T?? or a Variant?, where GDScript's null stands for both levels (spec §3.4)") {
	const std::string head = "var d: Dictionary[String, Variant] = {}\nvar n: Node?? = None\n";
	CHECK(has_error(in_function(head + "print(d.get(\"hp\") == null)"), "In GDScript, null here stands for both levels of the Variant?. Test the outer level with x == None, or both with d.get(k, null) == null."));
	CHECK(has_error(in_function(head + "print(null != n)"), "both levels of the Node??. Test the outer level with x != None, or both with x.unwrap_or(null) != null."));
	CHECK(has_error(in_function(head + "match n:\n\tnull:\n\t\tpass"), "both levels of the Node??. Match the outer level with None, or both by matching x.unwrap_or(null)."));
	require_ok(compile(in_function(head + "print(d.get(\"hp\") == None, d.get(\"hp\", null) == null, n.unwrap_or(null) != null)")));
	// The fixes test both levels.
	CHECK(fixed(in_function(head + "print(d.get(\"hp\") == null)")) == in_function(head + "print(d.get(\"hp\", null) == null)"));
	CHECK(fixed(in_function(head + "print(null != n)")) == in_function(head + "print(null != n.unwrap_or(null))"));
	// Matching n.unwrap_or(null) changes what the other patterns match.
	const std::string branches = ":\n\tnull:\n\t\tpass\n\tvar e:\n\t\tprint(e)";
	CHECK(fixed(in_function(head + "match n" + branches)) == "no such fix");
	CHECK(fixed(in_function(head + "match n" + branches), "Write n.unwrap_or(null)") == in_function(head + "match n.unwrap_or(null)" + branches));
}

TEST_CASE("T?? and Variant? do not cross the engine, at any depth of encoding (spec §10.1)") {
	const std::string head = "class_name Shots\nextends Node\n\nstruct Hit:\n\tvar r: int??\nstruct Tree:\n\tvar kids: Array[Tree]\n\tvar v: Variant?\nenum Order { HOLD, MOVE(to: Vector3?) }\n\n";
	CHECK(has_error("extends Node\npub var r: int??\n", "The pub \"r\" has type int??, but the engine cannot tell its None from Some(None)."));
	CHECK(has_error("extends Node\npub const R: int?? = None\n", "The pub \"R\" has type int??"));
	CHECK(has_error("extends Node\npub var v: Variant?\n", "The pub \"v\" has type Variant?, but the engine cannot tell its None from null."));
	CHECK(has_error("extends Node\nsignal hit(r: Node??)\n", "The parameter \"r\" of the signal \"hit\" has type Node??"));
	CHECK(has_error("extends Node\n\nasync func f() -> int??:\n\treturn None\n", "\"f()\" returns int??"));
	CHECK(has_error("extends Node\n\nfunc _get(property: StringName) -> Variant?:\n\treturn None\n", "\"_get()\" returns Variant?"));
	CHECK(has_error(head + "pub func f() -> Hit?:\n\treturn None\n", "\"f()\" returns Shots.Hit?, but the engine cannot tell the None of the int?? inside from Some(None)."));
	CHECK(has_error(head + "signal grew(t: Tree)\n", "has type Shots.Tree, but the engine cannot tell the None of the Variant? inside from null."));
	CHECK(has_error(head + "func f(h: Hit) -> void:\n\tvar v: Variant = h\n", "Cannot assign a value of type Shots.Hit as Variant. A Variant cannot tell the None of the int?? inside from Some(None)."));
	CHECK(has_error(head + "func f(r: Result[Variant?, String]) -> void:\n\tprint(r)\n", "the None of the Variant? inside from null"));
	CHECK(has_error(head + "func f(a: Array[int??]) -> void:\n\tprint(Array(a))\n", "Array(x) encodes Array[int??], but the engine cannot tell the None of the int?? inside from Some(None)."));
	CHECK(has_error(head + "func f() -> void:\n\tvar g := async func() -> Variant?:\n\t\treturn None\n", "The lambda returns Variant?, but the engine cannot tell its None from null."));
	CHECK(has_error(head + "func f(r: int??) -> void:\n\tvar g := func(x: int??) -> void:\n\t\tpass\n\tvar h := g.bind(r)\n", "bind() keeps a value of type int??, but the engine cannot tell its None from Some(None)."));
	// A function value's Callable is called as a pub function is.
	CHECK(has_error(head + "func f() -> void:\n\tvar c: Callable = func() -> int??: return Some(None)\n", "Cannot assign a value of type func() -> int?? as Callable. The engine cannot tell the None of its result from Some(None)."));
	CHECK(has_error(head + "func f() -> void:\n\tvar v: Variant = func(a: int, h: Hit): pass\n", "Cannot assign a value of type func(int, Shots.Hit) as Variant. The engine cannot tell the None of the int?? inside its parameter 2 from Some(None)."));
	CHECK(has_error(head + "func f() -> void:\n\tchild_entered_tree.connect(func(n: Variant?): pass)\n", "the None of its parameter 1 from null"));
	CHECK(errors_of(head + "func f() -> void:\n\tvar c: Callable = func(x: int?) -> int?: return x\n").empty());
	// Encoding copies the containers of a struct; others pass in boxes.
	CHECK(has_error(head + "struct Hits:\n\tvar all: Array[Hit]\n\nfunc f(h: Hits) -> void:\n\tprint(h)\n", "the None of the int?? inside"));
	CHECK(errors_of(head + "struct Branch:\n\tvar kids: Array[Branch]\n\tvar n: int?\n\npub var hits: Array[int??]\nsignal moved(o: Order, a: Array[Variant?])\n\nfunc f(b: Branch, o: Order) -> void:\n\tvar v: Variant = o\n\tprint(b, Array(b.kids))\n\nasync func g() -> Array[Hit]:\n\treturn []\n").empty());
}

// Spec §3.11: the engine keeps what bind() binds as Variants, which the call
// converts to the parameters they land on; a T?? or Variant? there cannot
// tell the None inside from the outer one, whatever the value's own type.
TEST_CASE("a value that bind() keeps may not land on a T?? or Variant? parameter (spec §3.11)") {
	const std::string head = "extends Node\n\nfunc f(n: int?, v: Variant) -> void:\n";
	// The caller passes the tag, so the value lands on x, where an int? None
	// would become None instead of Some(None) (§3.14).
	CHECK(has_error(head + "\tvar take := func(_tag: int, x: int?? = None) -> void:\n\t\tpass\n\tvar g := take.bind(n)\n", "bind() keeps a value of type int?, which goes into int?? when the result is called with 1 argument(s), but the engine cannot tell its None from Some(None)."));
	CHECK(has_error(head + "\tvar take := func(_tag: int, x: Variant? = None) -> void:\n\t\tpass\n\tvar g := take.bind(v)\n", "bind() keeps a value of type Variant, which goes into Variant? when the result is called with 1 argument(s), but the engine cannot tell its None from null."));
	// One count of the caller's arguments that lands it there is enough.
	CHECK(has_error(head + "\tvar take := func(a: int, b: int?? = None, c: int? = None) -> void:\n\t\tpass\n\tvar g := take.bind(n)\n", "bind() keeps a value of type int?, which goes into int?? when the result is called with 1 argument(s)"));
	// A method value, and a value with no Option, as where the position is fixed.
	CHECK(has_error("extends Node\n\nfunc take(_tag: int, x: int?? = None) -> void:\n\tpass\n\n\nfunc f() -> void:\n\tvar g := take.bind(5)\n", "bind() keeps a value of type int, which goes into int?? when the result is called with 1 argument(s)"));
	CHECK(has_error("extends Node\n\nfunc take(x: int??) -> void:\n\tpass\n\n\nfunc f(n: int?) -> void:\n\tvar g := take.bind(n)\n", "bind() keeps a value of type int??, but the engine cannot tell its None from Some(None)."));
	// Elsewhere the Variant carries it.
	CHECK(errors_of(head + "\tvar take := func(a: int, c: int? = None, d: Variant = null) -> void:\n\t\tpass\n\tvar g := take.bind(n)\n\tvar h := take.bind(v)\n").empty());
}

TEST_CASE("Array[T] is the engine's typed array, with methods typed by T (spec §3.8)") {
	const char *ints = "var a: Array[int] = [1, 2]";
	CHECK(errors_of(in_function("var a: Array[int] = []\na.append(1)\nvar f: Array[float] = [1, 2.5]\nvar u: Array = []")).empty());
	CHECK(type_of("a[0]", ints) == "int");
	CHECK(type_of("a[-1] + a.front() + a.back() + a.size()", ints) == "int");
	CHECK(type_of("a.pop_front()", ints) == "int?");
	CHECK(type_of("a.pop_back().unwrap()", ints) == "int");
	CHECK(type_of("a.duplicate()", ints) == "Array[int]");
	CHECK(type_of("a.duplicate_deep()", ints) == "Array[int]");
	CHECK(type_of("n[0]", "var n: Array[Node] = []") == "Node");
	CHECK(type_of("n.pop_back()", "var n: Array[Node] = []") == "Node?");
	CHECK(type_of("n[0]", "var n: Array[Node?] = []") == "Node?");
	// Node?? tells an empty array from a None element (spec §3.8).
	CHECK(type_of("n.pop_back()", "var n: Array[Node?] = []") == "Node??");
	CHECK(type_of("a.pop_front()", "var a: Array[int?] = []") == "int??");
	// pop_at() gives T: an index out of bounds is a program error, as for a[i].
	CHECK(type_of("a.pop_at(0)", ints) == "int");
	CHECK(type_of("n.pop_at(0)", "var n: Array[Node?] = []") == "Node?");
	CHECK(has_error(in_function(std::string(ints) + "\na.append(\"x\")"), "Cannot pass a value of type String as int"));
	CHECK(has_error(in_function(std::string(ints) + "\nvar f: Array[float] = a"), "Cannot assign a value of type Array[int] as Array[float]"));
	CHECK(has_error(in_function("var a: Array[int] = [1, 2.5]"), "Cannot put a value of type float in Array[int]"));
	CHECK(has_error(in_function("var a = []"), "An empty array needs a declared type"));
	CHECK(contains(type_of("a[\"x\"]", ints), "An index must be int, found String"));
	CHECK(has_error(in_function(std::string(ints) + "\nprint(a[1.0])"), "An index must be int, found float"));
	CHECK(type_of("u[0]", "var u: Array = []") == "Variant");
	// A value of a fixed size, by the engine's indexing type, though not iterated
	// (core/variant/variant_setget.cpp:847-858; ed1daf0).
	CHECK(type_of("v[0] + c[3]", "var v := Vector3()\nvar c := Color()") == "float");
	CHECK(type_of("v[i]", "var v := Vector2i()\nvar i := 1") == "int");
	CHECK(type_of("b[2]", "var b := Basis()") == "Vector3");
	CHECK(type_of("t[2]", "var t := Transform2D()") == "Vector2");
	CHECK(contains(type_of("v[\"x\"]", "var v := Vector3()"), "An index must be int, found String"));
	CHECK(contains(type_of("r[0]", "var r := Rect2()"), "Rect2 cannot be indexed"));
	// Spec §5.1: as the engine and GDScript type it, alike arrays add up typed.
	CHECK(type_of("a + a", ints) == "Array[int]");
	CHECK(type_of("a + f", std::string(ints) + "\nvar f: Array[float] = []") == "Array");
	// Kept boxed, and typed one level deep (spec §3.8).
	CHECK(type_of("a[0]", "var a: Array[int?] = [1, None]") == "int?");
	CHECK(type_of("a[0][1] + a.front().size()", "var a: Array[Array[int]] = [[1, 2]]\na.resize(3)") == "int");
	CHECK(errors_of("extends Node\n@export pub var e: Array[int]?\n\nfunc f(a: Array[int], b: int?, c: Array?, d: Array[Node]?) -> Array[int]?:\n\treturn None if d == None else [1]\n").empty());
	CHECK(has_error("extends Node\n\npub struct Hit:\n\tvar damage: int\n\n@export pub var hits: Array[Hit]?\n", "Containers whose elements exist only in this language, such as Array[.Hit]?, cannot be exported"));
}

// Spec §3.8: what the engine cannot order, or fill in, is an error for every
// element type alike.
TEST_CASE("ordering needs < on the elements, and resize() a default value") {
	CHECK(errors_of(in_function("var a: Array[int] = [2, 1]\na.sort()\nvar i := a.bsearch(1)\nvar s: Array[String] = []\ns.sort()\nvar u: Array = []\nu.sort()")).empty());
	CHECK(has_error(in_function("var n: Array[Node] = []\nn.sort()"), "\"sort()\" orders the elements by <, which Node does not have; use sort_custom()"));
	CHECK(has_error(in_function("var n: Array[Node] = []\nvar m = n.max()"), "\"max()\" orders the elements by <"));
	CHECK(has_error(in_function("var d: Dictionary[Node, int] = {}\nd.sort()"), "\"sort()\" orders the keys by <, which Node does not have"));
	CHECK(has_error(in_function("var n: Array[Node] = []\nn.resize(3)"), "declare the array as Array[Node?]"));
	CHECK(errors_of(in_function("var n: Array[Node?] = []\nn.resize(3)\nvar a: Array[int] = []\na.resize(3)")).empty());
}

TEST_CASE("elements are assigned in place, parts of a value written back") {
	const char *ints = "var a: Array[int] = [1, 2]";
	CHECK(errors_of(in_function(std::string(ints) + "\na[0] = 2\na[1] += 3\nvar p := PackedInt32Array()\np[0] = 4\nPackedInt32Array()[0] = 2\nvar u: Array = [1]\nu[0] = \"x\"")).empty());
	CHECK(errors_of(in_function("var v: Array[Vector2] = [Vector2()]\nv[0].x = 1\nvar q := PackedVector3Array()\nq[0].y = 2")).empty());
	CHECK(errors_of(in_function("var v := Vector3()\nv[1] = 2\nvar b := Basis()\nb[0][2] += 1.5")).empty());
	CHECK(has_error(in_function(std::string(ints) + "\na[0] = \"x\""), "Cannot assign a value of type String as int"));
	CHECK(has_error(in_function("Vector3()[0] = 2"), "Cannot assign to an element of a temporary value."));
	CHECK(has_error(in_function("var u: Array = [1]\nu[0] += 1"), "Cannot use \"+\" on a Variant."));
}

TEST_CASE("Dictionary[K, V] is the engine's typed dictionary (spec §3.8)") {
	const char *scores = "var d: Dictionary[String, int] = {\"a\": 1, \"b\": 2}";
	CHECK(errors_of(in_function(std::string(scores) + "\nd[\"c\"] = 3\nd[\"a\"] += 1\nvar e: Dictionary[String, int] = {}\nvar f: Dictionary[StringName, float] = {a = 1, b = 2.5}")).empty());
	CHECK(type_of("d[\"a\"]", scores) == "int");
	CHECK(type_of("d.get(\"a\")", scores) == "int?");
	CHECK(type_of("d.get(\"a\", 0)", scores) == "int");
	CHECK(type_of("d.keys()", scores) == "Array[String]");
	CHECK(type_of("d.values()", scores) == "Array[int]");
	CHECK(type_of("d.find_key(1)", scores) == "String?");
	CHECK(type_of("d.get_or_add(\"z\", 0)", scores) == "int");
	CHECK(type_of("d.duplicate()", scores) == "Dictionary[String, int]");
	CHECK(type_of("d.has(\"a\") and d.erase(\"a\")", scores) == "bool");
	CHECK(type_of("n[k]", "var n: Dictionary[Node, Vector2] = {}\nvar k := Node.new()") == "Vector2");
	CHECK(has_error(in_function(std::string(scores) + "\nprint(d[1])"), "The keys of Dictionary[String, int] are String, not int."));
	CHECK(has_error(in_function(std::string(scores) + "\nd[\"a\"] = 1.5"), "Cannot assign a value of type float as int"));
	CHECK(has_error(in_function(std::string(scores) + "\nd.merge({1: 2})"), "The keys of Dictionary[String, int] are String, not int."));
	CHECK(has_error(in_function("var d: Dictionary[String, int] = {\"a\": \"b\"}"), "Cannot put a value of type String in Dictionary[String, int]"));
	CHECK(has_error(in_function("var d = {}"), "An empty dictionary needs a declared type"));
	CHECK(has_error(in_function("var d: Dictionary[String, int] = {a = 1, \"b\": 2}"), "not both"));
	CHECK(has_error(in_function("var d: Dictionary[String] = {}"), "Dictionary takes a key type and a value type."));
	CHECK(type_of("d[\"a\"]", "var d: Dictionary[String, int?] = {\"a\": None}") == "int?");
	CHECK(type_of("d[\"a\"].size()", "var d: Dictionary[String, Array[Node]] = {}") == "int");
	CHECK(type_of("u[\"a\"]", "var u: Dictionary = {}") == "Variant");
	CHECK(errors_of(in_function("var u: Dictionary = {\"b\": 2}\nu[\"c\"] = Vector2()")).empty());
}

TEST_CASE("packed arrays are indexed by their element type") {
	CHECK(type_of("\"a,b\".split(\",\")[1]") == "String");
	CHECK(type_of("p[0]", "var p := PackedVector3Array()") == "Vector3");
}

// Spec §5.7.
TEST_CASE("for over an array, and over a Dictionary's keys") {
	CHECK(errors_of(in_function("var d: Dictionary[String, int] = {}\nvar total := 0\nfor k in d:\n\ttotal += d[k] + k.length()")).empty());
	CHECK(has_error(in_function("var d: Dictionary[String, int] = {}\nfor k: int in d:\n\tpass"), "The elements are String"));
	CHECK(errors_of(in_function("var a: Array[int] = [1, 2]\nvar total := 0\nfor x in a:\n\ttotal += x")).empty());
	CHECK(errors_of(in_function("var a: Array[Node3D] = []\nfor n: Node in a:\n\tn.queue_free()")).empty());
	// A class of the elements' class, or their type without `?`, which each
	// iteration checks; not as T?, and not from Variant.
	CHECK(errors_of(in_function("var a: Array[Node] = []\nfor n: Node3D in a:\n\tpass\nvar b: Array[Node?] = []\nfor n: Node in b:\n\tpass")).empty());
	CHECK(has_error(in_function("var a: Array[Node] = []\nfor n: Node3D? in a:\n\tpass"), "The elements are Node, which the loop variable of type Node3D? cannot hold."));
	CHECK(has_error(in_function("var a: Array = []\nfor n: Node in a:\n\tpass"), "The elements are Variant, which the loop variable of type Node cannot hold."));
	CHECK(errors_of(in_function("for s in \"a,b\".split(\",\"):\n\tprint(s)")).empty());
	CHECK(has_error(in_function("var u: Array = []\nfor x in u:\n\tvar n: int = x"), "Cannot assign a value of type Variant as int."));
	CHECK(fixed(in_function("var a: Array[int]? = []\nfor x in a:\n\tprint(x)"), "Write a.unwrap()") == in_function("var a: Array[int]? = []\nfor x in a.unwrap():\n\tprint(x)"));
}

// Spec §10.2, §10.3: the engine's RequiredResult and RequiredParam metadata,
// and the audit in binding_metadata.txt.
TEST_CASE("the binding metadata says which objects are never None") {
	CHECK(type_of("get_parent()") == "Node?");
	CHECK(type_of("get_tree()") == "SceneTree"); // Audited: null only when misused.
	CHECK(type_of("get_child(0)") == "Node");
	const std::string area = "extends Area3D\n\nfunc _ready():\n\tbody_shape_entered.connect(hit)\n\n";
	CHECK(errors_of(area + "func hit(rid: RID, body: Node3D?, shape: int, local: int):\n\tpass\n").empty());
	CHECK(has_error(area + "func hit(rid: RID, body: Node3D, shape: int, local: int):\n\tpass\n", "passes Node3D? as argument 2"));
	CHECK(type_of("create_tween()") == "Tween"); // RequiredResult.
	CHECK(type_of("get_tree().root") == "Window"); // Its getter is a RequiredResult.
	CHECK(type_of("get_tree().get_root()") == "Window");
	CHECK(has_error(in_function("add_child(get_parent())"), "Cannot pass a value of type Node? as Node")); // RequiredParam.
	CHECK(errors_of(in_function("set_owner(get_parent())")).empty());
}

// Spec §10.3: scene/main/node.cpp:2031-2042.
TEST_CASE("an engine array filtered by a literal class name holds that class") {
	CHECK(type_of("find_children(\"*\", \"MeshInstance3D\")") == "Array[MeshInstance3D]");
	// player.gd of the FPS starter kit.
	CHECK(errors_of(in_function("for child in find_children(\"*\", \"MeshInstance3D\"):\n\tchild.layers = 2")).empty());
	CHECK(type_of("find_children(\"*\")") == "Array[Node]");
	CHECK(type_of("find_children(\"*\", \"\")") == "Array[Node]");
	CHECK(type_of("find_children(\"*\", kind)", "var kind := \"MeshInstance3D\"") == "Array[Node]");
	CHECK(contains(type_of("find_children(\"*\", \"MeshInstanc3D\")"), "find_children() filters by the class \"MeshInstanc3D\", which does not exist."));
	CHECK(contains(type_of("find_children(\"*\", \"Resource\")"), "find_children() returns objects of Node, and Resource is not one."));

	// The engine's array is Array[Node]; a new Array[MeshInstance3D] takes its elements.
	const auto result = compile(in_function("var meshes := find_children(\"*\", \"MeshInstance3D\")"));
	REQUIRE_MESSAGE(result.ok(), messages(result));
	bool assigned = false;
	for (const auto &call : result.module.builtin_methods) {
		assigned = assigned || (call.base == petrichor::bytecode::ValueType::Array && call.method == "assign");
	}
	CHECK(assigned);
	bool typed = false;
	for (const auto &type : result.module.types) {
		typed = typed || (type.kind == petrichor::bytecode::TypeKind::Array && result.module.types[type.element].object.name == "MeshInstance3D");
	}
	CHECK(typed);
}

TEST_CASE("a class of this language filters by its class_name") {
	FakeProject project;
	project.add_script("res://bar.pet", "extends Node3D\nclass_name Bar\n\npub func fill():\n\tpass\n", "Bar");
	project.global_classes["Legacy"] = "res://legacy.gd";
	const auto errors = [&](const std::string &p_body) {
		return messages(compile_in("extends Node\n\nfunc f():\n\t" + p_body + "\n", project));
	};
	CHECK(errors("for bar in find_children(\"*\", \"Bar\"):\n\t\tbar.fill()").empty());
	CHECK(errors("var nodes: Array[Node] = find_children(\"*\", \"Legacy\")").empty());
}

TEST_CASE("integer constants of engine classes") {
	CHECK(type_of("Input.MOUSE_MODE_CAPTURED") == "Input.MouseMode");
	CHECK(type_of("Tween.EASE_OUT_IN") == "Tween.EaseType");
	CHECK(errors_of(in_function("Input.mouse_mode = Input.MOUSE_MODE_CAPTURED")).empty());
	CHECK(contains(type_of("Tween.NOPE"), "Tween has no constant \"NOPE\""));
}

TEST_CASE("global constants of the engine") {
	CHECK(type_of("MOUSE_BUTTON_LEFT + TYPE_INT") == "int");
	CHECK(errors_of(in_function("const LIMIT := INT64_MIN\nvar ok := OK == ERR_BUSY")).empty());
	CHECK(type_of("KEY_ESCAPE", "var KEY_ESCAPE := \"x\"") == "String");
	CHECK(contains(type_of("KEY_NOPE"), "Identifier \"KEY_NOPE\" is not declared"));
}

TEST_CASE("engine singletons are reached by their class name") {
	CHECK(type_of("Input.is_action_pressed(\"jump\")") == "bool");
	CHECK(type_of("Input") == "Input");
	CHECK(errors_of(in_function("var loader := ResourceLoader\nvar r = loader.load(\"res://a.tres\")")).empty());
}

TEST_CASE("duplicate() of a resource is of the receiver's type (spec §7.6)") {
	CHECK(type_of("t.duplicate()", "var t := Texture2D.new()") == "Texture2D");
	CHECK(type_of("t.duplicate_deep()", "var t := Texture2D.new()") == "Texture2D");
	const compiler::CompileResult own = compile_in("extends Resource\n\nvar hp := 1\n\nfunc copied_hp() -> int:\n\treturn duplicate(true).hp\n", FakeProject());
	CHECK_MESSAGE(own.ok(), messages(own));
}

// Spec §3.11, §4.7.
TEST_CASE("method values, signals and connect") {
	const std::string handler = "extends Node\n\nfunc handle(p: AudioStreamPlayer):\n\tpass\n\nfunc on_child(n: Node):\n\tpass\n\nfunc f():\n\tvar p := AudioStreamPlayer.new()\n\t";
	CHECK(errors_of(handler + "p.finished.connect(handle.bind(p))\n").empty());
	CHECK(errors_of(handler + "child_entered_tree.connect(on_child)\n").empty());
	CHECK(errors_of(handler + "var c: Callable = handle\n\tvar s: Signal = p.finished\n").empty());
	// A method of the engine, of self or of another object.
	CHECK(errors_of(handler + "p.finished.connect(queue_free)\n\tp.finished.connect(p.queue_free)\n").empty());
	CHECK(type_of("get_child_count") == "func(bool = ...) -> int");
	CHECK(type_of("call_deferred") == "Callable");
	CHECK(has_error(handler + "p.finished.connect(handle)\n", "Signal() passes 0 argument(s), but func(AudioStreamPlayer) takes 1."));
	CHECK(has_error(handler + "child_entered_tree.connect(handle)\n", "Signal(Node) passes Node as argument 1, which func(AudioStreamPlayer) does not take."));
	CHECK(has_error(handler + "p.finished.connect(handle.bind(p, p))\n", "bind() binds 2 argument(s), but func(AudioStreamPlayer) takes 1."));
	CHECK(has_error(handler + "p.finished.connect(handle.bind(1))\n", "Cannot pass a value of type int as AudioStreamPlayer"));
	// The engine finds a connection by its method, whatever is bound to it, as
	// godot-2d-builder disconnects a bound one (Systems/EntityPlacer.gd:247, 282-283).
	CHECK(errors_of(handler + "p.finished.connect(handle.bind(p))\n\tif p.finished.is_connected(handle):\n\t\tp.finished.disconnect(handle)\n").empty());
	CHECK(errors_of(handler + "p.finished.emit()\n").empty());
	CHECK(has_error(handler + "p.finished.emit(1)\n", "takes 0 argument(s), 1 given"));
	CHECK(type_of("p.finished", "var p := AudioStreamPlayer.new()") == "Signal()");
}

// Spec §4.7.
TEST_CASE("signals the class declares") {
	const std::string head = "extends Node\nsignal hit(amount: int, by: Node)\nsignal done\n\nfunc on_hit(a: int, n: Node):\n\tpass\n\nfunc f():\n\t";
	CHECK(errors_of(head + "hit.emit(3, self_node())\n\tdone.emit()\n\thit.connect(on_hit)\n\nfunc self_node() -> Node:\n\treturn Node.new()\n").empty());
	CHECK(has_error(head + "hit.emit(\"x\", Node.new())\n", "Cannot pass a value of type String as int"));
	CHECK(has_error(head + "hit.emit(3)\n", "takes 2 argument(s), 1 given"));
	CHECK(has_error(head + "done.connect(on_hit)\n", "Signal() passes 0 argument(s), but func(int, Node) takes 2."));
	CHECK(has_error("extends Node\nsignal bad(x)\n", "needs a type"));
	CHECK(has_error("extends Node\nvar hit := 1\nsignal hit\n", "already declared"));
}

TEST_CASE("as converts objects to T? (spec §5.3)") {
	const char *setup = "var n: Node = Node3D.new()";
	CHECK(type_of("n as Node3D", setup) == "Node3D?");
	CHECK(type_of("(n as Node3D).unwrap().position", setup) == "Vector3");
	CHECK(has_error(in_function(std::string(setup) + "\nprint((n as Node3D).position)"), "may be None (Node3D?)"));
	// Already a Node: nothing can fail.
	CHECK(type_of("Node3D.new() as Node") == "Node");
	CHECK(type_of("get_parent() as Node") == "Node?");
	CHECK(contains(type_of("n as RandomNumberGenerator", setup), "Node and RandomNumberGenerator are unrelated classes; as would always give None."));
	CHECK(contains(type_of("n as int", setup), "as only converts objects; convert to int with int(x)"));
	// Of a value, both conversions are offered (spec §5.3).
	const std::string variant = "var v: Variant = 5";
	CHECK(fixed_all(in_function(variant + "\nprint(v as int)"), compiler::FixKind::Construct) == in_function(variant + "\nprint(int(v))"));
	CHECK(fixed_in(in_function(variant + "\nprint(v as int)"), FakeProject(), "Write int.try_from(v)") == "res://test.pet:\n" + in_function(variant + "\nprint(int.try_from(v))"));
	CHECK(contains(type_of("5 as Node"), "as only converts objects, not int"));
	// A literal takes the container type of a place that expects it, as
	// GDScript types it by the cast: deck_builder_tutorial's
	// scenes/map/map_generator.gd:135.
	const std::string rooms = "var rooms: Array[Node] = []\nvar names: Dictionary[String, int]\n";
	CHECK(fixed_all(in_function(rooms + "rooms = [] as Array[Node]\nnames = {} as Dictionary[String, int]"), compiler::FixKind::LiteralCast) == in_function(rooms + "rooms = []\nnames = {}"));
	CHECK(fixed(in_function("var rooms = [] as Array[Node]"), "Write []") == "no such fix");
}

// Spec §10.2: what the engine passes in is T; a parameter may accept more (§4.6).
TEST_CASE("an override may take T? where the engine passes T") {
	CHECK(errors_of("extends Node\n\nfunc _input(event):\n\tpass\n").empty());
	CHECK(errors_of("extends Node\n\nfunc _input(event: InputEvent):\n\tpass\n").empty());
	CHECK(errors_of("extends Node\n\nfunc _input(event: InputEvent?):\n\tpass\n").empty());
	CHECK(errors_of("extends Node\n\nfunc _input(event: Resource):\n\tpass\n").empty());
	CHECK(has_error("extends Node\n\nfunc _input(event: Node):\n\tpass\n", "declares this parameter as InputEvent"));
}

TEST_CASE("a local of a type without a default needs an initial value (spec §4.3)") {
	CHECK(has_error(in_function("var n: Node3D"), "needs an initial value"));
	CHECK(has_error(in_function("var g: func(int) -> int"), "\"g\" of type func(int) -> int needs an initial value."));
	CHECK(errors_of(in_function("var v: Vector3\nvar s: StringName")).empty());
}
