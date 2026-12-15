#include "compiler/constant.h"
#include "doctest.h"
#include "helpers.h"

using namespace petrichor;
using namespace petrichor::tests;
using bytecode::ValueType;

// Constants (spec §4.5): the compiler computes scalars, the engine the rest
// when the class loads, and what loading could fail on is reported here.

namespace {

using Errors = std::vector<std::string>;

const bytecode::Constant &named(const bytecode::Module &p_module, const std::string &p_name) {
	for (const bytecode::NamedConstant &constant : p_module.named_constants) {
		if (constant.name == p_name) {
			return p_module.constants[constant.constant];
		}
	}
	FAIL("no constant " << p_name);
	static const bytecode::Constant none;
	return none;
}

bytecode::Module constants_of(const std::string &p_source) {
	const compiler::CompileResult result = compile(p_source);
	REQUIRE_MESSAGE(result.ok(), messages(result));
	return result.module;
}

} // namespace

TEST_CASE("the compiler computes constants of scalars") {
	const bytecode::Module module = constants_of(R"(extends Node
const DAY_MS = 24 * 60 * 60 * 1000
const MASK = 1 << 3 | 1
const RATE = 1.0 / 60.0 * 30.0
const PREFIX = "game/"
const KEY = PREFIX + "speed"
const TWICE = HALF * 2
const HALF = 3
const MODULO = posmod(-7, 3)
const SMALL = -9223372036854775807 - 1
const WRAPPED = SMALL - 1
const WRAP_WIDE = wrapi(0, SMALL, 9223372036854775807) + wrapi(1, 0, 9223372036854775807)
const CHOSEN = 1 if DAY_MS > 0 else 2
const LIMITS = [10, 20, 30]
const SECOND = LIMITS[1] + LIMITS[-1]
const LEFT = 2 ** 3 ** 2
const SIGNED = -2 ** 2 + 2 ** -1 + (-1) ** -3
const EXACT = 3 ** 39
const WRAPS = 2 ** 64
const LADDER = 1 | 2 ^ 3 & 4 << 1 + 2 * 3
const DOWN = 2 * 3 + 1 << 4 & 255 ^ 7 | 8
const LEFTWARD = 100 - 10 - 1 + 64 / 4 / 2 + (1 << 2 << 3)
const LOGIC = true or false and false
const TESTS = not 1 == 2 and 1 | 2 == 3
const NAME = "né\U01F327"
const LETTERS = NAME[1] + NAME[-1]
)");
	CHECK(named(module, "DAY_MS").i == 86400000);
	CHECK(named(module, "MASK").i == 9);
	CHECK(named(module, "RATE").f == 1.0 / 60.0 * 30.0);
	CHECK(named(module, "KEY").s == "game/speed");
	CHECK(named(module, "TWICE").i == 6);
	CHECK(named(module, "MODULO").i == 2);
	CHECK(named(module, "WRAPPED").i == INT64_MAX);
	CHECK(named(module, "WRAP_WIDE").i == 1);
	CHECK(named(module, "CHOSEN").i == 1);
	CHECK(named(module, "SECOND").i == 50);
	// ** is left-associative and binds tighter than the signs, as in GDScript;
	// of ints exact, wrapping as * does (spec §5.1).
	CHECK(named(module, "LEFT").i == 64);
	CHECK(named(module, "SIGNED").i == -4 + 0 - 1);
	CHECK(named(module, "EXACT").i == 4052555153018976267);
	CHECK(named(module, "WRAPS").i == 0);
	// The binary operators by how tightly they bind, each left-associative, as
	// in GDScript (gdscript_parser.h:1435-1451; ed1daf0).
	CHECK(named(module, "LADDER").i == 3);
	CHECK(named(module, "DOWN").i == 127);
	CHECK(named(module, "LEFTWARD").i == 89 + 8 + 32);
	CHECK(named(module, "LOGIC").b);
	CHECK(named(module, "TESTS").b);
	// A String by code point, as the engine indexes it (core/variant/variant_setget.cpp:763-784; ed1daf0).
	CHECK(named(module, "LETTERS").s == "\xC3\xA9\xF0\x9F\x8C\xA7");
	CHECK(storage(module, named(module, "LIMITS").type) == ValueType::Array);
}

TEST_CASE("the engine computes what has engine types when the class loads") {
	const bytecode::Module module = constants_of(R"(extends Node
const EXTENTS := Vector3.ONE / 2.0
const TINT = Color.WHITE * Color(1, 1, 1, 0.5)
const ANGLE = deg_to_rad(30)
const SLOPE = tan(ANGLE)
const CORNERS: Array[Vector2i] = [Vector2i.ONE, -Vector2i.ONE]
const STATIC = Color("#82010b")
const SPLIT = Vector2i(4, 2).x / 2
const ROOT = 2.0 ** 0.5
)");
	for (const char *name : { "EXTENTS", "TINT", "ANGLE", "SLOPE", "CORNERS", "STATIC", "SPLIT", "ROOT" }) {
		CHECK_MESSAGE(named(module, name).computed, name);
	}
	CHECK(has_error("const SPLIT = 4 / Vector2i(4, 2).x\n", "The divisor of an int must be known at compile time."));
}

TEST_CASE("what loading could fail on is a compile error, where it is") {
	CHECK(errors_of("const N = 10 / 0\n") == Errors{ "1:14: Division by zero." });
	CHECK(errors_of("const N = 10 % (5 - 5)\n") == Errors{ "1:14: Modulo by zero." });
	CHECK(errors_of("const N = posmod(Vector2i(4, 2).x, 0)\n") == Errors{ "1:11: Modulo by zero." });
	CHECK(errors_of("const N = 1 << -1\n") == Errors{ "1:13: A shift takes operands that are not negative." });
	CHECK(errors_of("const N = 1 << 64\n") == Errors{ "1:13: A shift by 64 or more bits is undefined." });
	CHECK(errors_of("const N = 0 ** -1\n") == Errors{ "1:13: 0 ** -1 divides by zero." });
	CHECK(errors_of("const N = Vector2i(4, 2).x ** 2\n") == Errors{ "1:28: Both sides of ** of two ints must be known at compile time." });
	CHECK(errors_of("const N = int(1e300)\n") == Errors{ "1:11: Cannot convert 1.0000000000000001e+300 to int: out of range." });
	CHECK(errors_of("const L = [1, 2]\nconst E = L[5]\n") == Errors{ "2:11: Index 5 is out of bounds (size 2)." });
	CHECK(errors_of("const S = \"n\\u00e9\"\nconst E = S[-3]\n") == Errors{ "2:11: Index -3 is out of bounds (size 2)." });
	CHECK(errors_of("const D = {\"a\": 1, \"a\": 2}\n") == Errors{ "1:20: The key \"a\" is already in this dictionary." });
	// A String and a StringName of one text are one key, as in the engine.
	CHECK(errors_of("const D: Dictionary = {jump = 1}\nconst V = D[\"jump\"]\nconst E: Dictionary = {\"run\": 2}\nconst W = E[&\"run\"]\n").empty());
	CHECK(errors_of("const V = Vector2i(4, 4) / Vector2i(1, 0)\n") == Errors{ "1:26: The divisor of an integer vector must be known at compile time and not zero." });
	// The engine cuts the int to 32 bits.
	CHECK(errors_of("const V = Vector2i(4, 4) % 4294967296\n") == Errors{ "1:26: The divisor of an integer vector must be known at compile time and not zero." });
	CHECK(errors_of("const C = Color(\"dark green\")\n") == Errors{ "1:11: A color name is looked up when the class loads, so constants write the constant instead: Color.DARK_GREEN." });
	CHECK(errors_of("const Q = Quaternion(Vector3.UP, 1.0)\n") == Errors{ "1:11: This constructor of Quaternion checks its arguments in debug builds, so constant expressions cannot use it." });
	CHECK(errors_of("const S = \"%d\" % [3]\n") == Errors{ "1:16: Formatting with % is not supported in constant expressions." });
	CHECK(errors_of("const K = 100 / roundi(sin(0.5))\n") == Errors{ "1:17: The float that roundi() rounds to an int must be known at compile time. sin() is computed by the engine when the class loads." });
	CHECK(errors_of("const K = floori(1e300)\n") == Errors{ "1:11: Cannot convert 1.0000000000000001e+300 to int: out of range." });
}

TEST_CASE("an initializer that is not a constant expression is reported at what is not") {
	CHECK(errors_of("const R = randi() + 1\n") == Errors{ "1:11: \"randi()\" is not a constant expression: of calls, only constructors of built-in types, Color.from_rgba8() and math functions are." });
	CHECK_MESSAGE(errors_of("var hp = 3\nconst H = hp * 2\n") == Errors{ "2:11: \"hp\" is a variable, not a constant." }, joined(errors_of("var hp = 3\nconst H = hp * 2\n")));
	CHECK(errors_of("const A = B\nconst B = A\n") == Errors{ "2:11: The constant \"A\" depends on its own value." });
	// A constant read through a call keeps the call (spec §1.2).
	FakeProject project;
	project.global_classes["Maker"] = "res://test.pet";
	const std::string call = "\"make()\" is not a constant expression: of calls, only constructors of built-in types, Color.from_rgba8() and math functions are.\n";
	CHECK(messages(compile_in("class_name Maker\nextends RefCounted\nconst N = 3\nconst X = make().N\nconst Y = make().N + 1\nstatic func make() -> Maker:\n\treturn Maker.new()\n", project)) == "4:11: " + call + "5:11: " + call);
}

// The one method call that a constant expression takes, a constructor of
// Color: GDScript code has Color8() there, which migrates to it (spec §2.6,
// §4.5).
TEST_CASE("a constant takes Color.from_rgba8(), which the engine computes when the class loads, and no other method") {
	const bytecode::Module module = constants_of("const GRASS = Color.from_rgba8(34, 139, 34)\nconst SHADE = Color.WHITE.from_rgba8(0, 0, 0, 128)\n");
	CHECK(named(module, "GRASS").computed);
	CHECK(named(module, "SHADE").computed);
	CHECK(errors_of("const D = {Color.from_rgba8(1, 2, 3): 1}\n") == Errors{ "1:12: The keys of a dictionary in a constant must be known at compile time." });
	CHECK(errors_of("const C = Color.from_hsv(0.5, 1.0, 1.0)\n") == Errors{ "1:11: \"from_hsv()\" is not a constant expression: of calls, only constructors of built-in types, Color.from_rgba8() and math functions are." });
}

TEST_CASE("a constant of T? is used as Some of its value") {
	const compiler::CompileResult result = compile(R"(extends Node
const LIMIT: int? = 3
const RATE: float? = 2
const NOTHING: int? = None
const FALLBACK: Node? = None
const ORIGIN: Vector2? = Vector2.ZERO
func f() -> float:
	var total := LIMIT.unwrap() + RATE.unwrap()
	if NOTHING == None and FALLBACK == None and ORIGIN != None and LIMIT == 3:
		total += 1
	return total
)");
	REQUIRE_MESSAGE(result.ok(), messages(result));
	CHECK(named(result.module, "LIMIT").i == 3);
	CHECK(named(result.module, "RATE").f == 2.0);
	find_instruction(function_named(result.module, "f"), bytecode::Op::SOME);
	CHECK(errors_of("const N = None\n") == Errors{ "1:7: \"N\" needs a type: None does not say which T? it is." });
}

TEST_CASE("a constant typed Variant, or an element of an untyped container, is a Variant of its value") {
	// compile() verifies what it compiles.
	CHECK(errors_of("const C: Variant = 1\nconst A: Array = [1, \"a\"]\nconst D: Dictionary = {\"jump\": 1}\nvar c = C\nvar a = A[1]\n\nfunc f() -> void:\n\tvar d = D[\"jump\"]\n").empty());
}

TEST_CASE("constants are read-only") {
	CHECK(errors_of(in_function("MAX = 3", "func f() -> void:") + "const MAX = 1\n") == Errors{ "4:2: Cannot assign to the constant \"MAX\"." });
	CHECK(has_error("const L: Array[int] = [1]\nfunc f() -> void:\n\tL.append(2)\n", "\"L\" is a constant, whose containers are read-only."));
	CHECK(has_error("const L: Array[int] = [1]\nfunc f() -> void:\n\tL[0] = 2\n", "\"L\" is a constant, whose containers are read-only."));
	CHECK(has_error("func f() -> void:\n\tconst X = 3\n\tX = 4\n", "Cannot assign to the constant \"X\"."));
	CHECK(compile("const L: Array[int] = [1]\nfunc f() -> int:\n\treturn L.size() + L[0]\n").ok());
}

TEST_CASE("a constant is used by its name, through self and in static functions") {
	const compiler::CompileResult result = compile(R"(extends Node
const SPEED = 10
const SPEEDS = [1.0, 2.0]
static func limit() -> int:
	return SPEED * 2
func f() -> float:
	const LOCAL = SPEED + 1
	return self.SPEED + LOCAL + SPEEDS[0]
)");
	REQUIRE_MESSAGE(result.ok(), messages(result));
	const bytecode::TypeDesc &speeds = result.module.types[named(result.module, "SPEEDS").type];
	CHECK(speeds.kind == bytecode::TypeKind::Array);
	CHECK(storage(result.module, speeds.element) == ValueType::Float);
}

TEST_CASE("annotations take constants the compiler knows") {
	const compiler::CompileResult result = compile(R"(extends Node
const MAX = 100
const STEP = MAX / 50
const LABEL = "Insert an expression..."
@export_range(0, MAX, STEP) pub var amount: int
@export_multiline(LABEL) pub var text: String
)");
	REQUIRE_MESSAGE(result.ok(), messages(result));
	CHECK(member_named(result.module, "amount").hint_string == "0.0,100.0,2.0");
	CHECK(member_named(result.module, "text").hint_string == "Insert an expression...");
}

TEST_CASE("enum values and annotations cannot take what the engine's functions give, computed when the class loads") {
	CHECK(errors_of("enum { A = maxi(1, 2) }\n") == Errors{ "1:12: The values of an enum must be known at compile time. maxi() is computed by the engine when the class loads." });
	CHECK(errors_of("const LIMIT = absi(-100)\n@export_range(0, LIMIT) pub var a: int\n") == Errors{ "2:18: An annotation argument must be known at compile time. absi() is computed by the engine when the class loads." });
}

TEST_CASE("bitwise operators and their assignments take ints at run time") {
	CHECK(has_error(in_function("var flags := 1\nflags |= 1.5"), "Invalid operands int and float for \"|\"."));
	CHECK(has_error(in_function("var on := true\nprint(~on)"), "\"~\" requires int, found bool."));
}

TEST_CASE("constants of other classes, pub to all and the rest to subclasses") {
	FakeProject project;
	project.add_script("res://player.pet", "class_name Player extends Node\npub const MAX = 5\nconst SECRET = 1\n", "Player");
	CHECK(compile_in("extends Node\nconst DOUBLE = Player.MAX * 2\nfunc f(p: Player) -> int:\n\treturn DOUBLE + p.MAX\n", project).ok());
	const compiler::CompileResult hidden = compile_in("extends Node\nconst S = Player.SECRET\n", project);
	CHECK(contains(messages(hidden), "The constant \"SECRET\" of Player is not pub."));
	CHECK(compile_in("extends Player\nconst S = SECRET + Player.SECRET\n", project).ok());
}
