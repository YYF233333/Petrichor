#include "bytecode/opcodes.h"
#include "doctest.h"
#include "helpers.h"

using namespace petrichor;
using namespace petrichor::tests;
using bytecode::Op;

// A cache file is read in the game without being compiled again
// (architecture §2.4), so whatever its bytes say must not let the virtual
// machine reach memory outside its frames and instances.

namespace {

const char *SOURCE = R"(extends Node
var count := 0
var label := "x"

func pick(s: String, a: int, flag: bool) -> int:
	if flag:
		return a + a
	return get_child_count(flag)

func touch():
	var fresh: int
	var unset: bool
	var text := label
	count += fresh + 1
	pick(text, count, unset)
	pick(text, count, true)
)";

bytecode::Module compiled() {
	compiler::CompileResult result = compile(SOURCE);
	REQUIRE_MESSAGE(result.ok(), joined(errors_of(SOURCE)));
	return result.module;
}

std::string problem(const bytecode::Module &p_module) {
	std::string error;
	return bytecode::verify(p_module, error) ? std::string() : error;
}

bool rejected(const bytecode::Module &p_module, const std::string &p_part) {
	const std::string error = problem(p_module);
	INFO(error);
	return !error.empty() && contains(error, p_part);
}

} // namespace

TEST_CASE("instructions must be whole and jumps must land on them") {
	bytecode::Module module = compiled();
	bytecode::Function &pick = function_named(module, "pick");
	SUBCASE("unknown instruction") {
		pick.code[0] = uint32_t(Op::COUNT) + 7;
		CHECK(rejected(module, "unknown instruction"));
	}
	SUBCASE("jump into an instruction") {
		const size_t branch = find_instruction(pick, Op::JUMP_IF_FALSE);
		pick.code[branch + 2] += 1;
		CHECK(rejected(module, "not an instruction"));
	}
	SUBCASE("jump past the end") {
		const size_t branch = find_instruction(pick, Op::JUMP_IF_FALSE);
		pick.code[branch + 2] = uint32_t(pick.code.size());
		CHECK(rejected(module, "not an instruction"));
	}
	SUBCASE("cut off") {
		pick.code.pop_back();
		CHECK(!problem(module).empty());
	}
	SUBCASE("running past the end") {
		bytecode::Function &touch = function_named(module, "touch");
		touch.code.pop_back(); // The closing RETURN_VOID.
		CHECK(rejected(module, "past its end"));
	}
	SUBCASE("a call whose argument count runs past the code") {
		bytecode::Function &touch = function_named(module, "touch");
		touch.code[find_instruction(touch, Op::CALL) + 4] = 0x40000000;
		CHECK(rejected(module, "cut off"));
	}
}

TEST_CASE("operands must name slots of the instruction's type") {
	bytecode::Module module = compiled();
	bytecode::Function &pick = function_named(module, "pick");
	const uint32_t string_slot = pick.params[0].offset;
	SUBCASE("int arithmetic on a String") {
		pick.code[find_instruction(pick, Op::ADD_INT) + 2] = string_slot;
		CHECK(rejected(module, "is not a slot of type int"));
	}
	SUBCASE("outside the frame") {
		pick.code[find_instruction(pick, Op::ADD_INT) + 1] = pick.frame_size;
		CHECK(rejected(module, "is not a slot of type int"));
	}
	SUBCASE("inside another slot") {
		pick.code[find_instruction(pick, Op::ADD_INT) + 1] = pick.params[1].offset + 4;
		CHECK(rejected(module, "is not a slot of type int"));
	}
	SUBCASE("a branch on a non-bool") {
		pick.code[find_instruction(pick, Op::JUMP_IF_FALSE) + 1] = pick.params[1].offset;
		CHECK(rejected(module, "is not a slot of type bool"));
	}
	SUBCASE("a member of another type") {
		bytecode::Function &touch = function_named(module, "touch");
		touch.code[find_instruction(touch, Op::LOAD_MEMBER_8) + 2] = module.members[1].offset;
		CHECK(rejected(module, "member"));
	}
	SUBCASE("a call argument of another type") {
		bytecode::Function &touch = function_named(module, "touch");
		const size_t call = find_instruction(touch, Op::CALL);
		touch.code[call + 5] = value_type_index(module, bytecode::ValueType::Int); // The String argument.
		CHECK(rejected(module, "parameter's type"));
	}
	SUBCASE("a result slot of another type") {
		bytecode::Function &touch = function_named(module, "touch");
		const size_t call = find_instruction(touch, Op::CALL);
		touch.code[call + 2] = touch.code[call + 6]; // The String argument's slot.
		CHECK(rejected(module, "is not a slot of type int"));
	}
	SUBCASE("an argument the engine would read as another type") {
		module.engine_calls[pick.code[find_instruction(pick, Op::CALL_ENGINE) + 1]].params[0] = bytecode::ValueType::Int;
		CHECK(rejected(module, "does not have the parameter's type"));
	}
}

TEST_CASE("constants must have the type their instruction stores") {
	bytecode::Module module = compiled();
	bytecode::Function &touch = function_named(module, "touch");
	SUBCASE("a bool other than 0 and 1") {
		touch.code[find_instruction(touch, Op::CONST_BOOL) + 2] = 2;
		CHECK(rejected(module, "a bool other than 0 and 1"));
	}
	SUBCASE("an int instruction with a float constant") {
		module.constants[touch.code[find_instruction(touch, Op::CONST_INT) + 2]].type = value_type_index(module, bytecode::ValueType::Float);
		CHECK(rejected(module, "the constant does not have the slot's type"));
	}
	SUBCASE("an int instruction with a constant the engine computes, which it does not write") {
		module.constants[touch.code[find_instruction(touch, Op::CONST_INT) + 2]].computed = 1;
		CHECK(rejected(module, "or is computed"));
	}
	SUBCASE("a preset written over a String") {
		REQUIRE(!touch.presets.empty());
		for (const bytecode::Slot &slot : touch.slots) {
			if (storage(module, slot.type) == bytecode::ValueType::String) {
				touch.presets[0].offset = slot.offset;
			}
		}
		CHECK(rejected(module, "a preset value of what is not an int, a float or a bool slot"));
	}
}

TEST_CASE("a static function does not use the instance") {
	bytecode::Module module = compiled();
	SUBCASE("members") {
		function_named(module, "touch").is_static = true;
		CHECK(rejected(module, "a static function uses the instance"));
	}
	SUBCASE("self as the base of an engine call") {
		function_named(module, "pick").is_static = true;
		CHECK(rejected(module, "a static function uses the instance"));
	}
}

TEST_CASE("a constructor of a value that owns something does not write over its arguments") {
	compiler::CompileResult result = compile("extends Node\n\nfunc v(x: PackedInt32Array) -> PackedInt32Array:\n\treturn PackedInt32Array(x)\n");
	REQUIRE_MESSAGE(result.ok(), messages(result));
	bytecode::Function &v = function_named(result.module, "v");
	const size_t construct = find_instruction(v, Op::CONSTRUCT);
	v.code[construct + 2] = v.code[construct + 6]; // dst is the first argument's slot.
	CHECK(rejected(result.module, "a constructor writes over one of its arguments"));
}

TEST_CASE("arrays and Strings are indexed and iterated, in their elements' types") {
	// The engine's getter writes a packed array's element, or a String's
	// character, in its own layout.
	compiler::CompileResult result = compile("extends Node\n\nfunc g(s: String, a: Array[int]) -> int:\n\treturn a[0]\n\nfunc h(s: String, p: PackedVector3Array) -> int:\n\tfor v in p:\n\t\tpass\n\treturn 0\n");
	REQUIRE_MESSAGE(result.ok(), messages(result));
	bytecode::Function &g = function_named(result.module, "g");
	bytecode::Function &h = function_named(result.module, "h");
	const size_t index = find_instruction(g, Op::GET_INDEX);
	const size_t iterate = find_instruction(h, Op::ITERATE);
	SUBCASE("iterating over a Vector3") {
		h.code[iterate + 1] = value_type_index(result.module, bytecode::ValueType::Vector3);
		CHECK(rejected(result.module, "iterating over a value that has no elements"));
	}
	SUBCASE("a String's character read into an int") {
		g.code[index + 1] = value_type_index(result.module, bytecode::ValueType::String);
		g.code[index + 4] = g.params[0].offset; // The String as the container.
		CHECK(rejected(result.module, "an element read as another type"));
	}
	SUBCASE("a Vector3 element read into a String") {
		h.code[iterate + 2] = value_type_index(result.module, bytecode::ValueType::String);
		h.code[iterate + 3] = h.params[0].offset;
		CHECK(rejected(result.module, "an element read as another type"));
	}
}

TEST_CASE("an Array is read only once written, as a frame's starts dead") {
	compiler::CompileResult result = compile("extends Node\n\nfunc g() -> int:\n\tvar a: Array[int] = []\n\tvar n := a.size()\n\tvar b: Array[int] = []\n\treturn n + b.size()\n");
	REQUIRE_MESSAGE(result.ok(), messages(result));
	bytecode::Function &g = function_named(result.module, "g");
	const auto b = std::find_if(g.slots.begin(), g.slots.end(), [](const bytecode::Slot &p_slot) { return p_slot.name == "b"; });
	REQUIRE(b != g.slots.end());
	g.code[find_instruction(g, Op::CALL_BUILTIN) + 3] = b->offset; // a.size() of b, before b is written
	CHECK(rejected(result.module, "reads \"b\""));
}

TEST_CASE("a place is a member or a static variable of the operand's type, where a place may be") {
	compiler::CompileResult result = compile("extends Node\nvar items: Array[int] = [1]\nvar label := \"x\"\nstatic var shared: Array[int] = [2]\n\nfunc read(i: int) -> int:\n\tvar n := items[i]\n\tn += shared[i]\n\treturn n\n\nstatic func plain(i: int) -> int:\n\tvar n := shared[i]\n\treturn n\n");
	REQUIRE_MESSAGE(result.ok(), messages(result));
	bytecode::Module &module = result.module;
	bytecode::Function &read = function_named(module, "read");
	const size_t index = find_instruction(read, Op::GET_INDEX);
	const uint32_t member = read.code[index + 4];
	REQUIRE(bytecode::place_space(member) == bytecode::Space::Self);
	CHECK(problem(module).empty());
	SUBCASE("where only a slot goes") {
		read.code[index + 5] = member; // The index.
		CHECK(rejected(module, "is not a slot of type int"));
	}
	SUBCASE("outside the instance") {
		read.code[index + 4] = bytecode::place(bytecode::Space::Self, module.instance_size);
		CHECK(rejected(module, "is not a member of type Array"));
	}
	SUBCASE("a member of another type") {
		read.code[index + 4] = bytecode::place(bytecode::Space::Self, module.members[1].offset);
		CHECK(rejected(module, "is not a member of type Array"));
	}
	SUBCASE("outside the static variables") {
		read.code[index + 4] = bytecode::place(bytecode::Space::Static, module.statics_size);
		CHECK(rejected(module, "is not a static variable"));
	}
	SUBCASE("self in a static function") {
		bytecode::Function &plain = function_named(module, "plain");
		plain.code[find_instruction(plain, Op::GET_INDEX) + 4] = member;
		CHECK(rejected(module, "a static function uses the instance"));
	}
}

TEST_CASE("a place of another object's member names a member of its type, of an object of a class of this language in a slot") {
	FakeProject project;
	project.global_classes["Probe"] = "res://test.pet";
	compiler::CompileResult result = compile_in("class_name Probe\nextends Node\nstruct Spot:\n\tvar pos := Vector2.ZERO\n\tvar count := 0\nvar items: Array[int] = []\nvar spot := Spot()\n\nfunc poke(p: Probe, i: int, n: Node) -> void:\n\tp.items[i] = 1\n\tp.spot.pos.x += 1.0\n", project);
	REQUIRE_MESSAGE(result.ok(), messages(result));
	bytecode::Module &module = result.module;
	bytecode::Function &poke = function_named(module, "poke");
	const size_t index = find_instruction(poke, Op::SET_INDEX);
	REQUIRE(bytecode::place_space(poke.code[index + 2]) == bytecode::Space::Other);
	bytecode::OtherMember &items = poke.other_members[bytecode::place_offset(poke.code[index + 2])];
	const bytecode::OtherMember &pos = poke.other_members[bytecode::place_offset(poke.code[find_instruction(poke, Op::GET_FIELD) + 3])];
	CHECK(problem(module).empty());
	SUBCASE("outside the table") {
		poke.code[index + 2] = bytecode::place(bytecode::Space::Other, uint32_t(poke.other_members.size()));
		CHECK(rejected(module, "outside the other member table"));
	}
	SUBCASE("of what is not an object") {
		items.object = poke.params[1].offset;
		CHECK(rejected(module, "is not a slot of an object of a class of this language"));
	}
	SUBCASE("of an object of an engine class") {
		items.object = poke.params[2].offset;
		CHECK(rejected(module, "is not a slot of an object of a class of this language"));
	}
	SUBCASE("outside the properties") {
		items.property = uint32_t(module.properties.size());
		CHECK(rejected(module, "outside the property table"));
	}
	SUBCASE("inside no field") {
		items.field = 4;
		CHECK(rejected(module, "is not a field of the member"));
	}
	SUBCASE("a member of another type") {
		items.property = pos.property;
		CHECK(rejected(module, "is not a member of type Array"));
	}
	SUBCASE("a field of another type") {
		items = pos;
		items.field = bytecode::field_offsets(module.types, module.properties[pos.property].type)[1];
		CHECK(rejected(module, "is not a member of type Array"));
	}
}

TEST_CASE("a call to a method of this language passes what the call table says") {
	FakeProject project;
	project.global_classes["Probe"] = "res://test.pet";
	compiler::CompileResult result = compile_in("class_name Probe\nextends Node\n\npub func id(a: int, b: String = \"x\") -> int:\n\treturn a\n\nfunc poke(p: Probe, s: String) -> int:\n\treturn p.id(1, s)\n", project);
	REQUIRE_MESSAGE(result.ok(), messages(result));
	bytecode::Module &module = result.module;
	bytecode::Function &poke = function_named(module, "poke");
	const size_t call = find_instruction(poke, Op::CALL_METHOD);
	CHECK(problem(module).empty());
	SUBCASE("an argument of another type") {
		poke.code[call + 7] = value_type_index(module, bytecode::ValueType::Int); // The String argument.
		CHECK(rejected(module, "parameter's type"));
	}
	SUBCASE("fewer arguments than the parameters without defaults") {
		poke.code[call + 4] = 0;
		poke.code.erase(poke.code.begin() + call + 5, poke.code.begin() + call + 9);
		CHECK(rejected(module, "wrong number of arguments"));
	}
	SUBCASE("a result slot of another type") {
		poke.code[call + 2] = poke.code[call + 8]; // The String argument's slot.
		CHECK(rejected(module, "is not a slot of type int"));
	}
	SUBCASE("no receiver") {
		poke.code[call + 3] = bytecode::NO_SLOT;
		CHECK(rejected(module, "is not a slot of type Object"));
	}
	SUBCASE("a call table entry with more defaults than parameters") {
		module.method_calls[poke.code[call + 1]].defaults = 3;
		CHECK(rejected(module, "more default values than parameters"));
	}
}

TEST_CASE("tables and layouts must be consistent") {
	bytecode::Module module = compiled();
	bytecode::Function &pick = function_named(module, "pick");
	SUBCASE("engine call index") {
		pick.code[find_instruction(pick, Op::CALL_ENGINE) + 1] = uint32_t(module.engine_calls.size());
		CHECK(rejected(module, "outside the engine call table"));
	}
	SUBCASE("function index") {
		bytecode::Function &touch = function_named(module, "touch");
		touch.code[find_instruction(touch, Op::CALL) + 1] = uint32_t(module.functions.size());
		CHECK(rejected(module, "outside the function table"));
	}
	SUBCASE("overlapping slots") {
		pick.slots[1].offset = pick.slots[0].offset;
		pick.params[1].offset = pick.slots[0].offset;
		CHECK(rejected(module, "overlap"));
	}
	SUBCASE("a slot outside its frame") {
		pick.frame_size = pick.slots.back().offset;
		CHECK(rejected(module, "does not fit"));
	}
	SUBCASE("a member outside the instance") {
		module.members[1].offset = module.instance_size;
		CHECK(rejected(module, "does not fit"));
	}
	SUBCASE("a huge frame") {
		pick.frame_size = 0x7FFFFFFF;
		CHECK(rejected(module, "storage"));
	}
	SUBCASE("a parameter that is not its slot") {
		pick.params[0].type = value_type_index(module, bytecode::ValueType::Int);
		CHECK(rejected(module, "parameter 0"));
	}
	SUBCASE("an init function outside the module") {
		module.init_function = int32_t(module.functions.size());
		CHECK(rejected(module, "initializer function"));
	}
	SUBCASE("a ready function that takes parameters") {
		module.ready_function = function_index(module, "pick");
		CHECK(rejected(module, "initializer function takes or returns a value"));
	}
}

TEST_CASE("deserialize refuses a module that does not verify") {
	bytecode::Module module = compiled();
	bytecode::Function &pick = function_named(module, "pick");
	pick.code[find_instruction(pick, Op::ADD_INT) + 2] = pick.params[0].offset;
	const std::vector<uint8_t> data = bytecode::serialize(module);
	bytecode::Module copy;
	std::string error;
	CHECK(!bytecode::deserialize(data.data(), data.size(), copy, error));
	CHECK(contains(error, "invalid compiled script"));
}
