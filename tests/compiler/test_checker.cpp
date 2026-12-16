#include "doctest.h"
#include "fake_engine.h"
#include "helpers.h"

#include <cstdint>
#include <cstdlib>
#include <iostream>

using namespace petrichor;
using namespace petrichor::tests;

TEST_CASE("a class annotation is reported once, and the header after it still reads") {
	CHECK(joined(errors_of("@tool\n@tool\nclass_name X\nextends Node\n")) == "2:2: The class already has @tool.\n");
	CHECK(joined(errors_of("@icon(\"res://a#b.svg\") class_name X extends Node\n")) == "");
	// GDScript takes a string literal, and only once (modules/gdscript/gdscript_parser.cpp:4422-4440, 4465-4473).
	CHECK(joined(errors_of("@icon(\"\")\nextends Node\n")) == "1:7: @icon takes the path to the icon.\n");
	CHECK(contains(joined(errors_of("const ICON := \"a.svg\"\n@icon(ICON)\nextends Node\n")), "belongs to the class header"));
	CHECK(contains(joined(errors_of("@icon(\"a.svg\")\n@icon(\"b.svg\")\nextends Node\n")), "The class already has @icon."));
	CHECK(joined(errors_of("@static_unload\nextends Node\n")) == "");
	CHECK(joined(errors_of("extends Node\n@export pub var x := 1\n")) == "");
}

// modules/gdscript/gdscript_parser.cpp:798-806, 1182-1190, 2177-2182.
TEST_CASE("a string on a line of its own is a comment") {
	CHECK(errors_of("\"What the class is for.\"\nclass_name X\nextends Node\n'Its state.'\nvar x := 1\nr\"a\\b\"\n\nfunc f() -> int:\n\t\"What f gives.\"\n\treturn x\n").empty());
	CHECK(contains(joined(errors_of("extends Node\n\"a\" var x := 1\n")), "Expected a line break after a comment string."));
}

// Spec §2.2: the keywords this language adds are keywords only where their syntax begins.
TEST_CASE("pub, struct, interface, implements, async and None are names elsewhere") {
	CHECK(errors_of("extends Node\nenum TranslationSource { None, Guess }\npub var pub := 1\nvar interface := TranslationSource.None\n\n\n"
					"pub func struct(implements: int) -> int:\n\tvar async := implements + pub\n\treturn async\n")
					.empty());
	// A bare None is always the empty Option, so nothing its bare name reaches is named None.
	CHECK(has_error("extends Node\nvar None := 1\n", "None cannot be a variable name: a bare None is always the empty Option."));
	CHECK(has_error("extends Node\n\n\nfunc None():\n\tpass\n", "None cannot be a function name"));
	CHECK(has_error("extends Node\nenum { None, Guess }\n", "None cannot be the name of a value"));
	CHECK(has_error("extends Node\n\n\nstruct Hit:\n\tvar None := 0\n", "None cannot be a field name"));
	// No class could implement an interface member named None.
	CHECK(has_error("extends Node\n\n\ninterface Named:\n\tfunc None() -> void\n", "None cannot be a method name"));
}

// modules/gdscript/gdscript_parser.cpp:187, 5238-5298.
TEST_CASE("@rpc configures how other peers call a method, which they find by name") {
	const compiler::CompileResult result = compile("extends Node\n@rpc(\"any_peer\", \"call_local\", \"unreliable\", 1)\npub func hit(amount: int):\n\tpass\n\n@rpc\npub func sync_state():\n\tpass\n");
	REQUIRE_MESSAGE(result.ok(), messages(result));
	const bytecode::Function &hit = function_named(result.module, "hit");
	CHECK((hit.rpc.mode == 1 && hit.rpc.call_local && hit.rpc.transfer_mode == 0 && hit.rpc.channel == 1));
	const bytecode::Function &sync = function_named(result.module, "sync_state");
	CHECK((sync.rpc.mode == 2 && !sync.rpc.call_local && sync.rpc.transfer_mode == 2 && sync.rpc.channel == 0));
	const compiler::CompileResult plain = compile("extends Node\nfunc f():\n\tpass\n");
	CHECK(function_named(plain.module, "f").rpc.mode == 0);

	const auto rpc_errors = [](const std::string &p_annotation) { return joined(errors_of("extends Node\n" + p_annotation + "\nfunc f():\n\tpass\n")); };
	CHECK(contains(rpc_errors("@rpc(\"server\")"), "@rpc takes \"call_local\" or \"call_remote\""));
	CHECK(contains(rpc_errors("@rpc(\"any_peer\", \"authority\")"), "@rpc takes one of \"any_peer\" and \"authority\"."));
	CHECK(contains(rpc_errors("@rpc(\"any_peer\", \"call_local\", \"reliable\", \"x\")"), "the channel, an int"));
	CHECK(contains(rpc_errors("@rpc\n@rpc"), "A function takes @rpc once."));
	CHECK(contains(joined(errors_of("extends Node\n@rpc\nvar x := 1\n")), "@rpc applies to functions."));
	CHECK(contains(rpc_errors("@export"), "@export applies to variables."));
}

// The compiler has no warnings yet; which names suppress one is for the lints
// to say (spec §13.2). GDScript lets them annotate members and statements, and
// open and close regions (modules/gdscript/gdscript_parser.cpp:182-184).
TEST_CASE("@warning_ignore takes the names of warnings") {
	CHECK(errors_of("extends Node\n@warning_ignore_start(\"unused_variable\")\n@warning_ignore(\"unused_parameter\")\nfunc f(x: int):\n\t@warning_ignore(\"integer_division\")\n\tvar y := x / 2\n\t@warning_ignore_start(\"narrowing_conversion\")\n\tprint(y)\n\t@warning_ignore_restore(\"narrowing_conversion\")\n@warning_ignore_restore(\"unused_variable\")\n@warning_ignore(\"x\")\nvar z := 1\n").empty());
	CHECK(contains(joined(errors_of(in_function("@warning_ignore\nprint(1)"))), "@warning_ignore takes the names of warnings."));
	CHECK(contains(joined(errors_of(in_function("@warning_ignore(1)\nprint(1)"))), "takes the names of warnings, as strings"));
	CHECK(contains(joined(errors_of(in_function("@export pub var y := 1"))), "A statement takes only @warning_ignore."));
}

// Spec §3.14, implicit conversions.
TEST_CASE("float to int and an Array to a packed array need an explicit conversion") {
	CHECK(has_error(in_function("var hp: int = 10\nhp = 2.5"), "Convert explicitly with int(x)."));
	CHECK(errors_of(in_function("var hp: int = int(2.5)")).empty());
	// Offered, but not fixed with the others: a float there more often means a
	// float variable.
	CHECK(fixed(in_function("var hp: int = 10\nhp = 2.5"), "Write int(2.5)") == in_function("var hp: int = 10\nhp = int(2.5)"));
	CHECK(fixed_all(in_function("var hp: int = 10\nhp = 2.5"), compiler::FixKind::IntConversion) == in_function("var hp: int = 10\nhp = 2.5"));
	// A compound assignment would truncate the result, not the right side, so
	// neither the message nor the fixes suggest int(amount).
	const compiler::CompileResult compound = compile(in_function("var health: int = 10\nvar amount := 0.5\nhealth -= amount"));
	REQUIRE(compound.errors.size() == 1);
	CHECK(compound.errors[0].message == "Cannot assign a value of type float as int.");
	CHECK(compound.errors[0].fixes.empty());
	CHECK(errors_of(in_function("var x: float = 1")).empty());
	// The other explicit conversions are the engine's constructors.
	CHECK(errors_of(in_function("var b := bool(2)\nvar i: int = int(\"5\") + int()\nvar f := float(\"1.5\")\nvar s := String(&\"a\")")).empty());
	CHECK(has_error(in_function("var s := String(5)"), "No constructor of String takes (int)."));
	// An Array where a packed array goes is converted by its constructor, as GDScript converts it.
	const std::string packed = "func f(a: Array, b: Array[Vector2]) -> PackedStringArray:";
	CHECK(errors_of(in_function("var p: PackedVector2Array = PackedVector2Array(b)\nreturn PackedStringArray(a)", packed)).empty());
	CHECK(fixed_all(in_function("var p: PackedVector2Array = b\nreturn a", packed), compiler::FixKind::PackedArray) == in_function("var p: PackedVector2Array = PackedVector2Array(b)\nreturn PackedStringArray(a)", packed));
}

// Spec §3.13: a literal there takes the packed array's type, and each element its element type.
TEST_CASE("an array literal where a packed array goes is that packed array") {
	const std::string head = "func names(a: PackedStringArray) -> PackedStringArray:\n\treturn [\"x\"]\n\nfunc f() -> void:";
	CHECK(errors_of(in_function("var a: PackedStringArray = []\nvar b: PackedStringArray = [\"a\"]\nvar w: PackedFloat32Array = [1, 2.5]\nnames([\"y\", \"z\"])", head)).empty());
	CHECK(has_error(in_function("var b: PackedStringArray = [\"a\", 1]"), "Cannot put a value of type int in PackedStringArray."));
}

// A literal argument of a constructor goes where every constructor of as many
// arguments takes the same type, or else into a Variant, as 22 errors of
// corpus v2's games wrote PackedByteArray([]).
TEST_CASE("a container literal given to a built-in constructor takes the type it goes to (spec §3.13)") {
	CHECK(errors_of(in_function("var b := PackedByteArray([])\nvar d := Dictionary({})\nvar v := PackedVector2Array([Vector2.ONE])")).empty());
}

// As DOGWALK's object pool types its items (source/audio/sfx/world/object_pool.gd:22):
// the script that a typed Array's elements have is a Variant.
TEST_CASE("a built-in constructor that takes a Variant compiles to code the verifier accepts") {
	require_ok(compile("extends Node\n\n\nfunc f() -> Array:\n\treturn Array([], TYPE_INT, &\"\", null)\n"));
}

// As Godot-Inventory types its slots by the enum of a class that stays
// GDScript (scripts/equipment/EquipmentModel.gd:10-12).
TEST_CASE("a value goes to a written type that failed without errors the type would have settled") {
	FakeProject project;
	project.foreign["res://item_base.gd"] = compiler::ForeignClass{};
	project.foreign["res://item_base.gd"].native = "Resource";
	project.global_classes["ItemBase"] = "res://item_base.gd";
	const compiler::CompileResult result = compile_in("extends Node\n\nvar items: Dictionary[ItemBase.SlotType, int] = {}\n\nfunc f(slots: Array[ItemBase.SlotType] = []) -> void:\n\tvar held: Array[ItemBase.SlotType] = []\n", project);
	REQUIRE(result.errors.size() == 3);
	for (const compiler::Diagnostic &error : result.errors) {
		CHECK_MESSAGE(!contains(error.message, "needs a declared type"), error.message);
	}
}

TEST_CASE("the integer vectors and Rect2i widen to their float counterparts, and nothing narrows") {
	CHECK(errors_of(in_function("var p: Vector2 = Vector2i(1, 2)\nvar q: Vector3 = Vector3i.ONE\nvar r: Rect2 = Rect2i()\nvar s: Vector4 = Vector4i()")).empty());
	CHECK(has_error(in_function("var p: Vector2i = Vector2(1, 2)"), "Cannot assign a value of type Vector2 as Vector2i."));
	CHECK(has_error(in_function("var p: Vector2 = Vector3i()"), "Cannot assign a value of type Vector3i as Vector2."));
}

TEST_CASE("% requires int operands") {
	CHECK(has_error(in_function("var x := 5.0 % 2.0"), "fmod"));
}

TEST_CASE("comparisons") {
	CHECK(errors_of(in_function("var a := 1 == 1.0")).empty());
	CHECK(has_error(in_function("var hp := 3\nvar b := hp == \"3\""), "Cannot compare int with String"));
	CHECK(type_of("x < 1.0", "var x := randf()") == "bool");
	// Bools by all four, as Godot 4.8's operator table has them
	// (core/variant/variant_op.cpp:731, 747, 763, 779; 6b1d992), where 4.7.2's
	// lacks <= and >= (:731, 762; ed1daf0).
	CHECK(type_of("\"a\" < \"b\" and \"a\" >= \"b\" and true > false and true <= false and false >= true") == "bool");
}

// Spec §5.4, narrowing: conditions must be bool, and the fix writes out
// GDScript's truth test by the type.
TEST_CASE("a condition must be bool") {
	CHECK(has_error(in_function("var s := \"\"\nwhile s:\n\tpass"), "A condition must be bool, found String. Test it explicitly, for example x != \"\"."));
	CHECK(has_error(in_function("var b := not 1"), "\"not\" requires bool, found int. Test it explicitly, for example x == 0."));
	CHECK(has_error(in_function("var b := 1 and true"), "\"and\" requires bool operands, found int and bool. Test it explicitly, for example x != 0."));

	// `if x:` with x of a type, as its fix writes it, and the errors left.
	const auto rewritten = [](const std::string &p_type, const std::string &p_condition) {
		const std::string head = "extends Node\n\nfunc f(x: " + p_type + ") -> void:\n\tif ";
		const std::string tail = ":\n\t\tpass\n";
		const std::string text = fixed(head + p_condition + tail);
		const size_t end = text.find(tail);
		return text.rfind(head, 0) == 0 && end != std::string::npos ? text.substr(head.size(), end - head.size()) + text.substr(end + tail.size()) : text;
	};
	CHECK(rewritten("int", "x") == "x != 0");
	CHECK(rewritten("float", "not x") == "x == 0");
	CHECK(rewritten("String", "not x") == "x == \"\"");
	CHECK(rewritten("Node?", "x") == "x != None");
	CHECK(rewritten("Node", "x") == "is_instance_valid(x)");
	CHECK(rewritten("Node", "not x") == "not is_instance_valid(x)");
	CHECK(rewritten("Array[int]", "x") == "not x.is_empty()");
	CHECK(rewritten("StringName", "not x") == "x.is_empty()");
	CHECK(rewritten("Vector2", "x") == "x != Vector2()");
	CHECK(rewritten("Callable", "not x") == "x.is_null()");
	CHECK(rewritten("int?", "x") == "x.unwrap_or(0) != 0");
	CHECK(rewritten("String?", "not x") == "x.unwrap_or(\"\") == \"\"");
	CHECK(rewritten("bool?", "x") == "x == true");
	CHECK(rewritten("bool?", "not x") == "x != true");
	// A Variant's exact test, bool(type_convert(v, TYPE_BOOL)), is no idiom.
	CHECK(rewritten("Variant", "x") == "no such fix");
	CHECK(joined(errors_of(in_function("if x:\n\tpass", "func f(x: Variant) -> void:"))) == "4:5: A condition must be bool, found Variant.\n");
	CHECK(rewritten("int", "not (x - 1)") == "(x - 1) == 0");
	CHECK(rewritten("int", "x - 1 if true else x") == "(x - 1 if true else x) != 0");
	// An operand of and and or, before what a T? there would report.
	CHECK(rewritten("int?", "x and true") == "x.unwrap_or(0) != 0 and true");
	CHECK(rewritten("Label?", "x and x.text != \"\"") == "x != None and x.text != \"\"");
	CHECK(rewritten("String", "x or x.length()") == "x != \"\" or x.length() != 0");
}

// Architecture §2.1: fixing all applies one automatic kind in the file, as
// the checker went on after each error, whose rewrites leave no new error.
TEST_CASE("fixing all of a kind applies each of its fixes in the file, one that overlaps another in a round after") {
	using compiler::FixKind;
	const std::string head = "extends Node\n\nsignal hit(amount: int)\n\n\nasync func load_level() -> void:\n\tpass\n\n\nfunc reset(n: int) -> void:\n\tpass\n\n\nfunc f(count: int, name: String, label: Label?, items: Array[int], target: Node3D, i: int, ratio: float) -> void:\n";
	const auto all = [&](FixKind p_kind, const std::string &p_body, bool p_indented = false) {
		const std::string text = fixed_all(head + (p_indented ? p_body : indented(p_body)), p_kind);
		return text.rfind(head, 0) == 0 ? text.substr(head.size()) : text;
	};
	CHECK(all(FixKind::TruthTest, "if count and not name:\n\tpass\nwhile items:\n\titems.clear()\nif label and label.text:\n\tprint(label.text)") ==
			indented("if count != 0 and name == \"\":\n\tpass\nwhile not items.is_empty():\n\titems.clear()\nif label != None and label.text != \"\":\n\tprint(label.text)"));
	CHECK(all(FixKind::FloatArguments, "var r: float = clamp(i, -1, ratio)\nvar m: float = max(ratio, 1)\nprint(min(ratio, 1))") == indented("var r: float = clamp(float(i), -1.0, ratio)\nvar m: float = max(ratio, 1.0)\nprint(min(ratio, 1))"));
	CHECK(all(FixKind::BothLevels, "var d: Dictionary[String, Variant] = {}\nvar n: Node?? = None\nif d.get(\"hp\") == null or n == null:\n\tvar v: Variant = n") ==
			indented("var d: Dictionary[String, Variant] = {}\nvar n: Node?? = None\nif d.get(\"hp\", null) == null or n.unwrap_or(null) == null:\n\tvar v: Variant = n.flatten()"));
	CHECK(all(FixKind::InstanceValid, "if target == null:\n\treturn\nvar alive := (target != null)") == indented("if not is_instance_valid(target):\n\treturn\nvar alive := (is_instance_valid(target))"));
	CHECK(all(FixKind::Detach, "load_level()\nfor k in 3:\n\tload_level()") == indented("load_level().detach()\nfor k in 3:\n\tload_level().detach()"));
	CHECK(all(FixKind::MemberItself, "emit_signal(\"hit\", 1)\ncall_deferred(\"reset\", 2)\nconnect(\"hit\", reset)") == indented("hit.emit(1)\nreset.call_deferred(2)\nhit.connect(reset)"));
	CHECK(fixed_all("extends Node\n\nenum Mode { WALK, RUN }\nstruct Hit:\n\tvar damage := 1\n\n@export var mode := Mode.WALK\n\n\npub func hit() -> Hit:\n\treturn Hit(damage = 1)\n", FixKind::Pub) ==
			"extends Node\n\npub enum Mode { WALK, RUN }\npub struct Hit:\n\tvar damage := 1\n\n@export var mode := Mode.WALK\n\n\npub func hit() -> Hit:\n\treturn Hit(damage = 1)\n");
	// The test of the condition comes first; the one inside it, in the next
	// round. So does the Callable inside the call connecting it.
	CHECK(all(FixKind::TruthTest, "if count if i else ratio:\n\tpass") == indented("if (count if i != 0 else ratio) != 0:\n\tpass"));
	CHECK(all(FixKind::MemberItself, "connect(\"hit\", Callable(self, \"reset\"))\nemit_signal(\"hit\", 1)") == indented("hit.connect(self.reset)\nhit.emit(1)"));
}

// Architecture §6.6: GDScript sets a property that an Object lacks by name.
// On an Object?, the fix unwraps it too, as the migration writes it.
TEST_CASE("a property written on an Object? is set by name, unwrapped") {
	const std::string signature = "func f(o: Object?) -> void:";
	CHECK(fixed(in_function("o.foo = 1", signature), "Set foo by name") == in_function("o.unwrap().set(\"foo\", 1)", signature));
}

// Spec §4.6, signatures.
TEST_CASE("overrides take their types from the engine") {
	CHECK(errors_of("extends Node\n\nfunc _process(delta):\n\tvar d: float = delta\n").empty());
	CHECK(has_error("extends Node\n\nfunc _process(delta):\n\tvar d: int = delta\n", "Convert explicitly"));
	CHECK(has_error("extends Node\n\nfunc _process(delta: int):\n\tpass\n", "declares this parameter as float"));
	CHECK(has_error("extends Node\n\nfunc _process():\n\tpass\n", "1 parameter"));
	CHECK(has_error("extends Node\n\nfunc get_child_count() -> int:\n\treturn 0\n", "cannot be overridden"));
}

TEST_CASE("a function without a return type returns void") {
	CHECK(has_error("extends Node\n\nfunc f():\n\treturn 1\n", "returns void"));
	CHECK(has_error("extends Node\n\nfunc f(x):\n\tpass\n", "needs a type"));
}

TEST_CASE("every path of a function with a result returns") {
	CHECK(has_error("extends Node\n\nfunc f(x: int) -> int:\n\tif x > 0:\n\t\treturn 1\n", "Not all paths"));
	CHECK(errors_of("extends Node\n\nfunc f(x: int) -> int:\n\tif x > 0:\n\t\treturn 1\n\telse:\n\t\treturn 2\n").empty());
	CHECK(has_error("extends Node\n\nfunc f() -> int:\n\treturn\n", "must return a value"));
}

TEST_CASE("names") {
	CHECK(has_error(in_function("x = 1"), "\"x\" is not declared"));
	CHECK(has_error(in_function("var x"), "needs a type or an initial value"));
	CHECK(has_error(in_function("var x := 1\nvar x := 2"), "already declared"));
	CHECK(has_error(in_function("var x := 1\nif x > 0:\n\tvar x := 2"), "already declared in an enclosing block"));
	CHECK(has_error(in_function("var i := 1\nfor i in 3:\n\tpass"), "already declared in an enclosing block"));
	CHECK(has_error(in_function("if n > 0:\n\tvar n := 2", "func f(n: int) -> void:"), "already a parameter"));
	CHECK(errors_of(in_function("if true:\n\tvar x := 1\nelse:\n\tvar x := 2\nvar x := 3")).empty());
	CHECK(has_error(in_function("break"), "only valid in a loop"));
	CHECK(has_error(in_function("nope()"), "not found"));
	CHECK(has_error("extends Missing\n", "Unknown base class"));
}

// Spec §5.7.
TEST_CASE("for loops") {
	CHECK(errors_of(in_function("var total := 0\nfor i in 3:\n\ttotal += i\n\tif i == 1:\n\t\tbreak")).empty());
	CHECK(errors_of(in_function("for i: int in 3:\n\tpass")).empty());
	CHECK(has_error(in_function("for i: float in 3:\n\tpass"), "The elements are int, which the loop variable of type float cannot hold."));
	CHECK(has_error(in_function("for i in 3:\n\tpass\nvar j := i"), "\"i\" is not declared"));
	CHECK(has_error(in_function("for x in 2.5:\n\tpass"), "iterate over range(...) instead"));
	CHECK(has_error(in_function("for x in Vector2(2, 3):\n\tpass"), "iterate over range(...) instead"));
	CHECK(has_error(in_function("for x in true:\n\tpass"), "Cannot iterate over bool."));
	// GDScript's range(), of ints only, whose step is not 0.
	CHECK(errors_of(in_function("for i: int in range(1, 9, 2):\n\tpass\nvar all: Array[int] = range(3)")).empty());
	CHECK(has_error(in_function("for i in range(2.5):\n\tpass"), "Cannot pass a value of type float as int"));
	CHECK(has_error(in_function("for i in range(0, 9, 0):\n\tpass"), "The step of range() is 0."));
	CHECK(has_error(in_function("var r := range()"), "takes 1 to 3 argument(s), 0 given"));
}

// Spec §2.6.
TEST_CASE("GDScript's own functions") {
	CHECK(type_of("len(s) + len(a) + len(d) + len(p) + ord(s)", "var s := \"a\"\nvar a: Array[Node] = []\nvar d := {}\nvar p := PackedVector2Array()") == "int");
	CHECK(type_of("char(65)") == "String");
	CHECK(type_of("get_stack()") == "Array[Dictionary]");
	CHECK(has_error(in_function("var n := len(3)"), "len() takes a String, a StringName, an Array, a Dictionary or a packed array, not int."));
	CHECK(has_error(in_function("var c := Color8(1, 2, 3)"), "use Color.from_rgba8() instead"));
	// The replacement needs the engine's ClassDB.
	CHECK(fixed(in_function("var b := type_exists(\"Node\")")) == in_function("var b := ClassDB.class_exists(\"Node\")"));
	CHECK(fixed(in_function("var ClassDB := 1\nvar b := type_exists(\"Node\")"), "Write ClassDB.class_exists") == "no such fix");
	// Color.from_rgba8() is a constant expression, which a constant and a
	// pattern are (spec §4.5, §5.6); ClassDB.class_exists() is not.
	const std::string keyed = "func f(d: Dictionary[Color, int]) -> void:";
	CHECK(fixed(in_function("match d:\n\t{Color8(1, 2, 3): var n}:\n\t\tprint(n)", keyed)) == in_function("match d:\n\t{Color.from_rgba8(1, 2, 3): var n}:\n\t\tprint(n)", keyed));
	CHECK(fixed(in_function("match c:\n\tColor8(1, 2, 3):\n\t\tpass", "func f(c: Color) -> void:")) == in_function("match c:\n\tColor.from_rgba8(1, 2, 3):\n\t\tpass", "func f(c: Color) -> void:"));
	CHECK(fixed("const GRASS := Color8(34, 139, 34)\n") == "const GRASS := Color.from_rgba8(34, 139, 34)\n");
	CHECK(fixed("const HAS_3D := type_exists(\"Node3D\")\n") == "no such fix");
	CHECK(fixed(in_function("match b:\n\ttype_exists(\"Node3D\"):\n\t\tpass", "func f(b: bool) -> void:")) == "no such fix");
	// Where the compiler must know the value, the fix leaves that error (§4.5).
	CHECK(fixed("const D := {Color8(1, 2, 3): 1}\n") == "const D := {Color.from_rgba8(1, 2, 3): 1}\n1:13: The keys of a dictionary in a constant must be known at compile time.\n");
	CHECK(fixed("enum { A = Color8(1, 2, 3).r8 }\n") == "enum { A = Color.from_rgba8(1, 2, 3).r8 }\n1:12: The values of an enum must be known at compile time.\n");
	// A direct call of the name is not the method of the class; its fix writes the receiver.
	const std::string own = "func lerp(from: float, weight: float) -> float:\n\treturn from * weight\n\nfunc f() -> void:";
	CHECK(fixed(in_function("var x := lerp(1.0, 0.5)", own), "Write self.lerp") == in_function("var x := self.lerp(1.0, 0.5)", own));
	CHECK(has_error(in_function("var x := lerp(1.0, 0.5)", own), "Function \"lerp()\" takes 3 argument(s). A direct call of lerp() calls the utility function; call the method as self.lerp()."));
	const std::string mover = "class_name Mover\nextends Node\n\nstatic func convert(n: int) -> int:\n\treturn n\n\nstatic func f() -> void:\n\tprint(convert(1))\n";
	CHECK(contains(messages(compile_in(mover, FakeProject())), "use type_convert() instead. A direct call of convert() calls the utility function; call the method as Mover.convert()."));
	// As `v is T`, which narrows.
	CHECK(errors_of(in_function("var n: Node = Node.new()\nif is_instance_of(n, Node3D):\n\tvar m: Node3D = n")).empty());
	CHECK(type_of("is_instance_of(v, TYPE_INT)", "var v: Variant = 1") == "bool");
	// Of a Script value, a bool that does not narrow.
	CHECK(type_of("is_instance_of(n, s) and is_instance_of(v, s) and is_instance_of(n, g)", "var n: Node = Node.new()\nvar v: Variant = n\nvar s: Script = GDScript.new()\nvar g := GDScript.new()") == "bool");
	CHECK(has_error(in_function("var n: Node = Node.new()\nvar s: Script = GDScript.new()\nif is_instance_of(n, s):\n\tvar m: Node3D = n"), "Cannot assign a value of type Node as Node3D"));
	CHECK(has_error(in_function("var s: Script? = null\nvar b := is_instance_of(self, s)"), "The value may be None (Script?); unwrap it first."));
	CHECK(has_error(in_function("var t: Variant = 3\nvar b := is_instance_of(self, t)"), "is_instance_of() takes a class name, a TYPE_* constant or a Script, not Variant; test it with is Script first."));
	CHECK(has_error(in_function("var t := 3\nvar b := is_instance_of(self, t)"), "is_instance_of() takes a class name, a TYPE_* constant or a Script, not int."));
	CHECK(has_error(in_function("var b := is_instance_of(3, GDScript.new())"), "is_instance_of() tests objects against a Script, not int."));
}

namespace {

// The fake engine, counting the lookups a check makes in it: work that grows
// as the check's, the same on every machine. Past `limit` the check would run
// for long, so the run stops.
class CountingEngine : public FakeEngine {
	bool count() const {
		if (++asked > limit) {
			FAIL_CHECK("The check made more than " << limit << " lookups.");
			std::cout << std::flush;
			std::_Exit(EXIT_FAILURE);
		}
		return true;
	}

public:
	mutable size_t asked = 0;
	size_t limit = SIZE_MAX;

	bool class_exists(const std::string &p_class) const override { return count() && FakeEngine::class_exists(p_class); }
	bool is_singleton(const std::string &p_class) const override { return count() && FakeEngine::is_singleton(p_class); }
	std::optional<EngineMethod> find_method(const std::string &p_class, const std::string &p_method) const override { return count() ? FakeEngine::find_method(p_class, p_method) : std::nullopt; }
	std::optional<EngineProperty> find_property(const std::string &p_class, const std::string &p_property) const override { return count() ? FakeEngine::find_property(p_class, p_property) : std::nullopt; }
	std::optional<EngineMethod> find_signal(const std::string &p_class, const std::string &p_signal) const override { return count() ? FakeEngine::find_signal(p_class, p_signal) : std::nullopt; }
	std::optional<int64_t> find_constant(const std::string &p_class, const std::string &p_constant) const override { return count() ? FakeEngine::find_constant(p_class, p_constant) : std::nullopt; }
};

// The initializer of a local in a class with the header `p_head`: `p_inner`
// with `p_open` before it and `p_close` after it `p_depth` times.
std::string nested(const std::string &p_head, const std::string &p_open, const std::string &p_inner, const std::string &p_close, int p_depth) {
	std::string value = p_inner;
	for (int i = 0; i < p_depth; i++) {
		value = p_open + value + p_close;
	}
	return p_head + "\n\nfunc f() -> void:\n\tvar x := " + value + "\n\tprint(x)\n";
}

// Checks that a source with an error, nested 30 levels deep, makes about
// three times the lookups of one nested 10 levels deep.
void check_linear(const std::string &p_head, const std::string &p_open, const std::string &p_inner, const std::string &p_close) {
	compiler::CompileOptions options;
	options.path = "res://test.pet";
	CountingEngine shallow;
	REQUIRE_MESSAGE(!compiler::compile(nested(p_head, p_open, p_inner, p_close, 10), shallow, options).ok(), nested(p_head, p_open, p_inner, p_close, 10));
	CountingEngine deep;
	deep.limit = 4 * shallow.asked;
	INFO(nested(p_head, p_open, p_inner, p_close, 30));
	CHECK(!compiler::compile(nested(p_head, p_open, p_inner, p_close, 30), deep, options).ok());
}

} // namespace

// After an error, the checker tries other readings of a call, which check
// its parts again: there a try at each level doubled the work. An editor
// checks as code is written.
TEST_CASE("an error inside nested calls of utility functions is checked in time that grows with their depth (spec §2.6)") {
	check_linear("extends Node", "abs(", "missing", ")");
	check_linear("class_name Probe\nextends Node", "abs(", "missing", ")");
	check_linear("extends Node", "str(", "missing", ")");
	check_linear("extends Node", "Vector2(", "missing", ")");
}

TEST_CASE("an error in a chain of calls on T? values is checked in time that grows with its length (spec §3.4)") {
	check_linear("extends Node", "", "get_parent()", ".get_parent()");
	check_linear("extends Node", "", "owner", ".owner");
	check_linear("class_name Probe\nextends Node\n\nfunc me() -> Probe?:\n\treturn None", "", "me()", ".me()");
}

// Corpus v3 writes `not` or `!` after another operator in 56 places, 51 of
// them after `==`.
TEST_CASE("not after another operator negates what follows up to and, or or a conditional, as in GDScript (spec §1.2)") {
	// sourceofmana sources/gui/Login.gd:252, Castlevania-Remnants-of-Darkness
	// SampleProject/Scripts/Stage_elements/door.gd:48, terrain-autotiler
	// addons/terrain_autotiler/core/updater/search_pattern_assigner.gd:431,
	// galaxian2 game/tests/contract_frame.gd:95, landscapelab
	// addons/building_graph_editor/BuildingGraphSystem/BuildingGraphEditor.gd:106.
	const std::string signature = "func f(pressed: bool, started: bool, flip_h: bool, flipped_to_left: bool, patterns: Array, completed: bool, failed: bool, success: bool, kind: String, is_input: bool) -> void:";
	require_ok(compile(in_function("print([pressed != not started, flip_h == !flipped_to_left, \"possible = %s\" % not patterns.is_empty()])\n"
								   "print(completed == success and failed == not success, (kind != \"\") == is_input and (kind != \"\") == not is_input)",
			signature)));
	// The test that the fix writes for `not x` stays the operand.
	CHECK(fixed(in_function("var n: Node? = None\nvar b := true == not n")) == in_function("var n: Node? = None\nvar b := true == (n == None)"));
	CHECK(fixed(in_function("var s := \"\"\nvar b := false != !s")) == in_function("var s := \"\"\nvar b := false != (s == \"\")"));
}

// The countdown of the documentation of _iter_init (doc/classes/Object.xml:217-240; ed1daf0).
static const char *const COUNTDOWN = "extends RefCounted\n\nvar from := 3\n\n"
									 "func _iter_init(iter):\n\titer[0] = from\n\treturn from > 0\n\n"
									 "func _iter_next(iter):\n\tvar n := int(iter[0]) - 1\n\titer[0] = n\n\treturn n > 0\n\n"
									 "func _iter_get(iter) -> int:\n\treturn int(iter)\n\n";

// Spec §5.7.
TEST_CASE("for over an object whose class defines _iter_init, _iter_next and _iter_get") {
	FakeProject project;
	project.add_script("res://countdown.pet", COUNTDOWN, "Countdown");
	const auto errors = [&](const std::string &p_source) { return messages(compile_in(p_source, project)); };
	CHECK(errors(in_function("for n in Countdown.new():\n\tvar m: int = n")) == "");
	CHECK(contains(errors(in_function("for n in Countdown.new():\n\tvar s: String = n")), "Cannot assign a value of type int as String."));
	CHECK(contains(errors("extends Node\n\nfunc _iter_get(iter) -> int:\n\treturn 0\n\nfunc f() -> void:\n\tfor n in self:\n\t\tpass\n"), "whose class lacks _iter_init() and _iter_next()."));
	CHECK(has_error(in_function("for x in Node.new():\n\tpass"), "Cannot iterate over Node, whose class lacks _iter_init(), _iter_next() and _iter_get()."));
	CHECK(has_error(in_function("var n: Node? = None\nfor x in n:\n\tpass"), "The value may be None (Node?); check it before iterating over it."));
	CHECK(fixed(in_function("var n: Node? = None\nfor x in n:\n\tpass")) == "no such fix"); // A Node is not iterated either.
	CHECK(has_error("extends RefCounted\n\nfunc _iter_init(iter) -> int:\n\treturn 0\n", "The overridden method returns bool."));
}

// Spec §8.3.
TEST_CASE("assert takes a bool condition and a String message, and does not narrow") {
	CHECK(joined(errors_of(in_function("var n := randi()\nassert(n >= 0)\nassert(n >= 0, \"negative: \" + str(n))\nassert(n >= 0, \"negative\",)\nassert(\n\tn >= 0,\n\t\"negative\"\n)"))) == "");
	CHECK(has_error(in_function("var save_data: Resource? = None\nassert(save_data, \"no save\")"), "A condition must be bool, found Resource?. Test it explicitly, for example x != None."));
	CHECK(has_error(in_function("assert(true, 3)"), "The message of an assert must be a String, found int. Convert it with str(x)."));
	CHECK(has_error(in_function("assert true"), "Expected \"(\", found \"true\"."));
	CHECK(has_error(in_function("var r: Resource? = None\nassert(r != None)\nvar s: Resource = r"), "Cannot assign a value of type Resource? as Resource."));
	CHECK(has_error("signal done(ok: bool)\nasync func f() -> void:\n\tassert(await done)\n", "await cannot appear in an assert: it would vanish with the assertion in release builds."));
	CHECK(has_error("signal done(ok: bool)\nasync func f() -> void:\n\tassert(true, str(await done))\n", "await cannot appear in an assert"));
}

// Spec §5.1.
TEST_CASE("% of a String formats a value of any type, which enters the engine as anywhere else") {
	CHECK(type_of("\"%d\" % 3") == "String");
	CHECK(type_of("&\"%s\" % Vector2()") == "String");
	CHECK(joined(errors_of(in_function("var maybe: int? = None\nvar text := \"%s %s\" % [maybe, Node.new()]\ntext %= maybe\ntext = \"%s\" % maybe\ntext %= [1, \"a\"]\ntext = \"%s\" % \"a\""))) == "");
	CHECK(has_error(in_function("var hits: Array[Vector2?] = []\nvar text := \"%s\" % hits"), "Cannot format a value of type Array[Vector2?]. Its elements exist only in this language; convert it explicitly with Array(x)"));
}

TEST_CASE("! is not, and ; separates statements, as in GDScript") {
	CHECK(errors_of(in_function("var a := !true; var b := not a")).empty());
	CHECK(has_error(in_function("var b := !1"), "requires bool"));
	// A block on the line of its colon takes the statements up to the end of the
	// line (modules/gdscript/gdscript_parser.cpp:1966-2010; ed1daf0).
	CHECK(joined(errors_of(in_function("if randi() > 0: var x := 1; print(x)\nelse: var x := 2; x += 1\nvar x := 3"))) == "");
	CHECK(joined(errors_of("extends Node\n\nfunc f() -> int: print(1); return 0\n")) == "");
}

// Each as a script of corpus v1 writes it.
TEST_CASE("the parser takes GDScript's names match and when, accessors and lambdas over lines, and casts before operators") {
	// godot-tiny-mmo guild_menu.gd; gdUnit4 GdUnitSignalCollector.gd and GdUnitCsiMessageWriter.gd.
	CHECK(errors_of("extends Node\nvar when: Label?\nfunc match(m: Array) -> int:\n\tvar start := m.size()\n\tfor match in m:\n\t\tstart += 1\n\tmatch start:\n\t\t0 when when != None:\n\t\t\tpass\n\treturn start\n").empty());
	// phantom-camera phantom_camera_2d.gd; Pixelorama AudioLayer.gd.
	CHECK(errors_of("extends Node\n@export var priority: int = 0:\n\tset = set_priority,\n\tget = get_priority\nvar position_x := 0.0:\n\tget():\n\t\treturn position_x\nfunc set_priority(value: int) -> void:\n\tpriority = value\nfunc get_priority() -> int:\n\treturn priority\n").empty());
	// godot-open-rts Match.gd: it parses, and needs a type as any member does.
	CHECK(errors_of("extends Node\nvar map:\n\tset = _set_map\nfunc _set_map(value: Node) -> void:\n\tpass\n") == std::vector<std::string>{ "2:5: \"map\" needs a type or an initial value." });
	// gdUnit4 CmdCommandHandler.gd: `(x as int) == y`, which spec §5.3 then refuses.
	CHECK(errors_of(in_function("var arg := {\"usage\": 0}\nif arg[\"usage\"] as int == PROPERTY_USAGE_NIL_IS_VARIANT:\n\tpass")) == std::vector<std::string>{ "5:5: as only converts objects; convert to int with int(x) or int.try_from(x)." });
	CHECK(type_of("Node.new() as Node2D == null") == "bool");
	// godot-open-rpg ui_combat.gd; godot-demo-projects 2d/tween/main.gd.
	CHECK(errors_of(in_function("var add := (func named(a: int,\n\t\tb: int) -> void:\n\tprint(a + b))\nadd.call(1, 2)")).empty());
	CHECK(errors_of("extends Node\nfunc run(f: Callable, a: float, b: float) -> void:\n\tpass\nfunc go() -> void:\n\trun(\n\t\t\tfunc(v: float) -> void:\n\t\t\t\tprint(v), 0.0, 1.0\n\t\t)\n").empty());
	// gdUnit4 GdUnitConsoleTestReporterTest.gd.
	CHECK(errors_of("@warning_ignore(\"unused_variable\")\nclass_name Reporter\nextends Node\n").empty());
}

// Spec §5.5.
TEST_CASE("conditional expressions") {
	CHECK(type_of("-1 if randi() % 2 == 0 else 1") == "int");
	CHECK(type_of("1 if true else 2.5") == "float");
	CHECK(type_of("Node3D.new() if true else Node.new()") == "Node");
	CHECK(type_of("Node3D.new() if true else Timer.new()") == "Node");
	CHECK(contains(type_of("\"a\" if true else 1"), "which have no common type; declare the type."));
	CHECK(has_error(in_function("var x := 1 if 0 else 2"), "A condition must be bool"));
	// None and a T give T?, unless one fits the other.
	CHECK(type_of("None if true else 1") == "int?");
	CHECK(type_of("Node.new() if true else None") == "Node?");
	CHECK(type_of("None if true else maybe", "var maybe: int? = 2") == "int?");
	CHECK(type_of("None if true else v", "var v: Variant = 2") == "Variant");
	CHECK(type_of("None if true else [1]") == "Array[int]?");
	// With a type to go to, both branches go to it.
	CHECK(errors_of(in_function("var v: Variant = 1 if randf() > 0.5 else \"a\"")).empty());
	require_ok(compile(in_function("var x := None if randf() > 0.5 else 1")));
}

TEST_CASE("a call that fails still reports the errors of its arguments") {
	const std::string undeclared = "Identifier \"nope\" is not declared in the current scope.";
	for (const std::string call : { "Node.new(nope)", "Node.instantiate(nope)", "Vector3().missing(nope)", "_process(nope)", "missing(nope)", "Ok(nope)", "Task.any(nope, 1)" }) {
		const std::string reported = joined(errors_of(in_function("var x = " + call)));
		INFO(call);
		INFO(reported);
		CHECK(contains(reported, undeclared));
		CHECK(reported.find(undeclared) == reported.rfind(undeclared)); // Once.
		CHECK(reported.find('\n') + 1 < reported.size()); // A second error, the call's.
	}
}

// Spec §4.6.
TEST_CASE("default values of parameters") {
	const std::string source = "extends Node\n\nfunc add(a: int, b: int = 2, c: float = 0.5) -> float:\n\treturn a + b + c\n\nfunc f() -> void:\n\t";
	CHECK(errors_of(source + "var x := add(1)\n\tvar y := add(1, 2, 3)\n").empty());
	CHECK(has_error(source + "var x := add()\n", "takes 1 to 3 argument(s), 0 given"));
	CHECK(has_error("extends Node\n\nfunc g(a: int = 1, b: int):\n\tpass\n", "needs one too"));
	CHECK(has_error("extends Node\n\nfunc g(a: int = \"x\"):\n\tpass\n", "Cannot use a value of type String as int"));
	// Each sees self and the parameters before it, as in GDScript.
	CHECK(errors_of("extends Node\n\nvar hp := 1\n\nfunc g(a: int, b: int = a + hp, c: int = randi() + b) -> void:\n\tpass\n").empty());
	CHECK(has_error("extends Node\n\nfunc g(a: int = b, b: int = 1) -> void:\n\tpass\n", "Identifier \"b\" is not declared"));
	CHECK(has_error("extends Node\n\nvar hp := 1\n\nstatic func g(a: int = hp) -> void:\n\tpass\n", "\"hp\" belongs to an instance, which the static function \"g()\" does not have."));
}

// Spec §4.8.
TEST_CASE("static functions have no instance") {
	const std::string head = "extends Node\nvar hp := 1\n\nfunc instance_only():\n\tpass\n\nstatic func twice(x: int) -> int:\n\treturn x * 2\n\n";
	CHECK(errors_of(head + "func f() -> void:\n\tvar y := twice(3)\n").empty());
	CHECK(errors_of(head + "static func g() -> int:\n\treturn twice(2)\n").empty());
	CHECK(has_error(head + "static func g() -> int:\n\treturn hp\n", "\"hp\" belongs to an instance, which the static function \"g()\" does not have."));
	CHECK(has_error(head + "static func g():\n\tinstance_only()\n", "\"instance_only()\" belongs to an instance"));
	CHECK(has_error(head + "static func g():\n\tqueue_free()\n", "\"queue_free()\" belongs to an instance"));
	CHECK(has_error(head + "static func g() -> int:\n\treturn self.twice(2)\n", "\"self\" belongs to an instance"));
	CHECK(has_error("extends Node\n\nstatic func _ready():\n\tpass\n", "cannot be static"));
	// Nor any self, also where what it names needs none (spec §4.8), as in
	// GDScript: one error, which says what to write.
	const std::string named = "class_name Mover\n" + head + "const LIMIT := 3\n\nstatic func g() -> int:\n\t";
	const std::pair<const char *, const char *> uses[] = {
		{ "return self.LIMIT", "write LIMIT or Mover.LIMIT." },
		{ "var f := self.twice\n\treturn f.call(1)", "write twice or Mover.twice." },
		{ "return self.twice(2)", "write twice() or Mover.twice()." },
		{ "var f := func() -> int:\n\t\treturn self.LIMIT\n\treturn f.call()", "write LIMIT or Mover.LIMIT." },
	};
	for (const auto &[use, written] : uses) {
		const std::vector<std::string> found = errors_of(named + use + "\n");
		CHECK_MESSAGE((found.size() == 1 && contains(found[0], written)), joined(found));
	}
	CHECK(has_error("extends Node\n\nstruct Pace:\n\tvar v: int\n\n\tstatic func make() -> int:\n\t\treturn self.v\n", "has no self"));
}

TEST_CASE("engine calls") {
	CHECK(errors_of(in_function("set_process(false)\nvar n: int = get_child_count(true)")).empty());
	CHECK(has_error(in_function("set_process(1)"), "Cannot pass a value of type int as bool"));
	CHECK(has_error(in_function("set_owner(1)"), "Cannot pass a value of type int as Node?"));
	CHECK(has_error(in_function("_ready()"), "virtual engine method"));
}

TEST_CASE("objects the engine returns are nullable until audited (spec §10.2)") {
	CHECK(errors_of(in_function("var p = get_parent()\nset_owner(p)")).empty());
	CHECK(has_error(in_function("var p = get_parent()\nprint(p.name)"), "may be None (Node?)"));
	CHECK(has_error(in_function("var p = get_parent()\np.queue_free()"), "may be None (Node?)"));
	// Also from a utility function or a method of a built-in type.
	CHECK(type_of("instance_from_id(1)") == "Object?");
	CHECK(type_of("c.get_object()", "var c := Callable()") == "Object?");
	CHECK(type_of("s.get_object()", "var s := Signal()") == "Object?");
}

TEST_CASE("the smallest int can be written in decimal") {
	CHECK(errors_of(in_function("var x := -9223372036854775808")).empty());
	CHECK(has_error(in_function("var x := 9223372036854775808"), "too large for int"));
	CHECK(errors_of(in_function("var x := 9223372036854775809")) == std::vector<std::string>{ "4:11: Integer literal is too large for int." });
}

// Spec §2.1.
TEST_CASE("the class header comes before the members") {
	CHECK(has_error("class_name A\nclass_name B\nextends Node\n", "already has a name"));
	CHECK(has_error("extends Node\nvar a := 1\nclass_name A\n", "class header"));
	CHECK(has_error("extends Node\n\nfunc f():\n\tpass\n\nextends Node2D\n", "class header"));
}

// Spec §6.2: Node and Resource scripts take parameters through new(...) too.
TEST_CASE("_init") {
	CHECK(errors_of("extends Node\nvar ready_count := 0\n\nfunc _init():\n\tready_count = 1\n").empty());
	CHECK(errors_of("extends Node\nvar target: Node\n\nfunc _init(a: Node, b: int = 1):\n\ttarget = a\n").empty());
	CHECK(errors_of("extends Resource\nvar size := 0\n\nfunc _init(a: int = 4):\n\tsize = a\n").empty());
	CHECK(has_error("extends Node\n\nfunc _init() -> int:\n\treturn 1\n", "returns nothing"));
}

TEST_CASE("member initializers run in declaration order (spec §6.1)") {
	CHECK(errors_of("extends Node\nvar a := 1\nvar b := a + 1\n").empty());
	CHECK(errors_of("extends Node\nvar a: float = -1\n").empty());
	CHECK(has_error("extends Node\nvar b := a\nvar a := 1\n", "\"a\" is not initialized yet"));
	CHECK(has_error("extends Node\nvar a: int = a\n", "\"a\" is not initialized yet"));
	CHECK(errors_of("extends Node\n\nvar rng = RandomNumberGenerator.new()\nvar r := rng.randf_range(0, 1)\n").empty());
}
