#include "doctest.h"
#include "helpers.h"

using namespace petrichor;
using namespace petrichor::tests;

namespace {
FakeProject inheritance_project() {
	FakeProject p;
	p.add_script("res://base.pet", R"(class_name Base
extends Node
pub var count: int = 4
var hidden: int = 7
pub signal tick(value: int)
pub func choose(value: Node3D, extra: int = 1) -> Node:
	return value
func secret() -> int:
	return hidden
pub func local() -> int:
	return secret()
func _process(delta):
	pass
)",
			"Base");
	p.add_script("res://middle.pet", R"(class_name Middle
extends Base
pub var more: String = "middle"
pub func choose(value: Node, extra = 2, last: int = 3) -> Node3D:
	return (value as Node3D).unwrap()
)",
			"Middle");
	p.add_script("res://sibling.pet", "class_name Sibling\nextends Base\n", "Sibling");
	return p;
}
} //namespace

TEST_CASE("inheritance keeps member prefixes and inherited signatures") {
	auto p = inheritance_project();
	const auto r = compile_in(R"(class_name Leaf
extends "middle.pet"
var own: int = hidden
pub func choose(value, extra = 4, last = 5):
	return super.choose(value, extra, last)
func _init():
	super()
pub func read() -> int:
	return secret() + count + own
)",
			p);
	INFO(messages(r));
	REQUIRE(r.ok());
	CHECK(r.module.base_script == "res://middle.pet");
	CHECK(r.module.base_class == "Node");
	CHECK(r.module.inherited_members == 3);
	REQUIRE(r.module.members.size() == 4);
	CHECK(r.module.members[1].name == "hidden");
	bool inherited = false, override = false;
	for (const auto &fn : r.module.functions) {
		if (fn.name == "secret") {
			inherited = fn.is_inherited && fn.code.empty() && !fn.is_override;
		}
		if (fn.name == "choose") {
			override = !fn.is_inherited && fn.params.size() == 3 && r.module.types[fn.params[0].type].object.name == "Node" && r.module.types[fn.result.type].object.name == "Node3D";
		}
	}
	CHECK(inherited);
	CHECK(override);
	std::string error;
	auto bytes = bytecode::serialize(r.module);
	bytecode::Module decoded;
	CHECK(bytecode::deserialize(bytes.data(), bytes.size(), decoded, error));
	CHECK(decoded.base_script == r.module.base_script);
}

TEST_CASE("inheritance rejects incompatible overrides and member collisions") {
	auto p = inheritance_project();
	const auto errors = [&](const std::string &body) { return messages(compile_in("extends Base\n" + body, p)); };
	CHECK(contains(errors("pub func secret() -> int:\n\treturn 1\n"), "An override must preserve its base method's visibility."));
	// The fix adds pub to the base in its file.
	const std::string based = fixed_in("extends Base\npub func secret() -> int:\n\treturn 1\n", p);
	CHECK(contains(based, "res://base.pet:\nclass_name Base\n"));
	CHECK(contains(based, "\npub func secret() -> int:\n\treturn hidden\n"));
	CHECK(based.substr(based.find("res://test.pet:\n")) == "res://test.pet:\nextends Base\npub func secret() -> int:\n\treturn 1\n");
	CHECK(contains(errors("pub func choose(value: Node3D, extra: int) -> Node:\n\treturn value\n"), "argument count"));
	CHECK(contains(errors("var hidden: int = 2\n"), "already declared"));
	CHECK(contains(errors("signal count()\n"), "already declared"));
	CHECK(contains(errors("func tick():\n\tpass\n"), "already declared"));
	CHECK(contains(errors("pub async func choose(value: Node3D, extra: int = 1) -> Node:\n\treturn value\n"), "static and async"));
	p.add_script("res://numeric.pet", "class_name Numeric\nfunc n(value: int) -> float:\n\treturn 1.0\n", "Numeric");
	CHECK(messages(compile_in("extends Numeric\nfunc n(value: float) -> int:\n\treturn 1\n", p)) == "2:6: The override's return type is neither its base return type nor narrower.\n2:8: The override's parameter type is neither its base parameter type nor wider.\n");
}

// Spec §4.2: an override's result may be narrower and its parameters wider,
// also by Option layers, which a call through the base converts as §3.14
// does; a type that is neither is not called widening or narrowing.
TEST_CASE("an override narrows its result and widens its parameters by Option layers") {
	FakeProject p;
	p.add_script("res://layered.pet", "class_name Layered\nextends RefCounted\n\npub struct Hit:\n\tvar n := 1\n\n\nfunc count() -> int??:\n\treturn None\n\n\nfunc deep() -> int???:\n\treturn None\n\n\nfunc hit() -> Hit??:\n\treturn None\n\n\nfunc maker() -> (func() -> int)??:\n\treturn None\n\n\nfunc given(v: int?) -> void:\n\tpass\n\n\nfunc plain() -> int?:\n\treturn None\n\n\nfunc taken(v: int??) -> void:\n\tpass\n", "Layered");
	const auto errors = [&](const std::string &p_body) { return messages(compile_in("extends Layered\n\n\n" + p_body, p)); };
	CHECK(errors("func count() -> int?:\n\treturn None\n\n\nfunc deep() -> int?:\n\treturn None\n\n\nfunc hit() -> Layered.Hit?:\n\treturn None\n\n\nfunc maker() -> (func() -> int)?:\n\treturn None\n\n\nfunc given(v: int??) -> void:\n\tpass\n") == "");
	CHECK(errors("func plain() -> int??:\n\treturn None\n") == "4:6: The override widens its base return type.\n");
	CHECK(errors("func plain() -> String?:\n\treturn None\n") == "4:6: The override's return type is neither its base return type nor narrower.\n");
	CHECK(errors("func taken(v: int?) -> void:\n\tpass\n") == "4:12: The override narrows its base parameter type.\n");
	CHECK(errors("func given(v: String?) -> void:\n\tpass\n") == "4:12: The override's parameter type is neither its base parameter type nor wider.\n");
}

// Spec §4.2, §10.5: other files call it, and the engine finds it by name.
TEST_CASE("an override of a pub method is pub without writing it") {
	auto p = inheritance_project();
	const std::string quiet = "extends Middle\nfunc choose(value: Node, extra = 2, last: int = 3) -> Node3D:\n\treturn Node3D.new()\n";
	p.add_script("res://quiet.pet", "class_name Quiet\n" + quiet, "Quiet");
	const compiler::CompileResult own = compile_in(quiet, p);
	REQUIRE_MESSAGE(own.ok(), messages(own));
	CHECK(function_named(own.module, "choose").is_pub);
	const compiler::CompileResult caller = compile_in("extends Node\nfunc f(q: Quiet) -> Node3D:\n\treturn q.choose(self)\n", p);
	CHECK_MESSAGE(caller.ok(), messages(caller));
}

// Spec §4.2: each file sees the override in the file before it as pub, though
// none of them writes it.
TEST_CASE("an override of an override of a pub method, in files of their own, is pub without writing it") {
	FakeProject p;
	p.add_script("res://top.pet", "class_name Top\nextends Node\npub func f() -> int:\n\treturn 1\n", "Top");
	p.add_script("res://mid.pet", "class_name Mid\nextends Top\nfunc f() -> int:\n\treturn 2\n", "Mid");
	const std::string leaf = "extends Mid\nfunc f() -> int:\n\treturn 3\n";
	p.add_script("res://leaf.pet", "class_name Leaf\n" + leaf, "Leaf");
	const compiler::CompileResult own = compile_in(leaf, p);
	REQUIRE_MESSAGE(own.ok(), messages(own));
	CHECK(function_named(own.module, "f").is_pub);
	const compiler::CompileResult caller = compile_in("extends Node\nfunc g(leaf: Leaf) -> int:\n\treturn leaf.f()\n", p);
	CHECK_MESSAGE(caller.ok(), messages(caller));
	const compiler::CompileResult written = compile_in("extends Mid\npub func f() -> int:\n\treturn 3\n", p);
	CHECK_MESSAGE(written.ok(), messages(written));
}

// Spec §4.1, as GDScript checks it (modules/gdscript/gdscript_analyzer.cpp:234-253,
// 291-301; ed1daf0): only a function overrides.
TEST_CASE("a member does not take the name of a member of a base class, except a function") {
	FakeProject p;
	p.add_script("res://states.pet", "class_name States\nextends Node\nenum State { A, B }\nenum { IDLE }\nconst LIMIT := 1\nclass Part:\n\tpass\nfunc act() -> void:\n\tpass\n", "States");
	const auto taken = [&](const std::string &p_member) { return contains(messages(compile_in("extends States\n" + p_member + "\n", p)), "is already declared."); };
	CHECK(taken("func State(x: int) -> int:\n\treturn x"));
	CHECK(taken("var IDLE := 1"));
	CHECK(taken("static var Part := 1"));
	CHECK(taken("const act := 1"));
	CHECK(taken("signal State"));
	CHECK(taken("enum Part { X }"));
	CHECK(taken("class LIMIT:\n\tpass"));
	CHECK(compile_in("extends States\nfunc act() -> void:\n\tpass\n", p).ok());
	CHECK(contains(messages(compile_in("extends Node\nstatic var x := 1\nsignal x\n", p)), "\"x\" is already declared."));
}

TEST_CASE("inheritance subtyping and common ancestors retain script identity") {
	auto p = inheritance_project();
	const auto r = compile_in(R"(extends Node
func common(a: Middle, b: Sibling, yes: bool) -> Base:
	var joined = a if yes else b
	var n: Node = joined
	return joined
func count_of(a: Middle) -> int:
	return a.local() + a.count
)",
			p);
	INFO(messages(r));
	CHECK(r.ok());
	CHECK(contains(messages(compile_in("func no(a: Middle) -> int:\n\treturn a.secret()\n", p)), "not pub"));
	p.add_script("res://contract.pet", "class_name Contract\npub interface Hit:\n\tfunc hit(value: int)\n", "Contract");
	p.add_script("res://impl.pet", "class_name Impl\nextends Node implements Contract.Hit\npub func hit(value: int):\n\tpass\n", "Impl");
	p.add_script("res://child.pet", "class_name Child\nextends Impl\n", "Child");
	CHECK(compile_in("func yes(value: Child) -> Contract.Hit:\n\treturn value\n", p).ok());
}

TEST_CASE("inheritance rejects cycles foreign bases and missing super implementations") {
	auto p = inheritance_project();
	p.add_script("res://a.pet", "class_name A\nextends B\n", "A");
	p.add_script("res://b.pet", "class_name B\nextends A\n", "B");
	CHECK(contains(messages(compile_in("extends A\n", p)), "Inheritance cycle"));
	const std::string front = "class_name Front\nclass Z:\n\tpass\nclass X extends Back.Y:\n\tpass\n";
	p.add_script("res://test.pet", front, "Front");
	p.add_script("res://back.pet", "class_name Back\nclass Y extends Side.W:\n\tpass\n", "Back");
	p.add_script("res://side.pet", "class_name Side\nclass W extends Front.Z:\n\tpass\n", "Side");
	CHECK(contains(messages(compile_in(front, p)), "A class of res://back.pet extends one of this file through res://side.pet;"));
	p.global_classes["Foreign"] = "res://foreign.gd";
	CHECK(contains(messages(compile_in("extends Foreign\n", p)), "another language"));
	CHECK(contains(messages(compile_in("extends Node\nfunc _ready():\n\tsuper()\n", p)), "No base implementation"));
	CHECK(compile_in("extends Node\nfunc _init():\n\tsuper()\n", p).ok());
	CHECK(contains(messages(compile_in("extends Base\nstatic func bad():\n\tsuper.secret()\n", p)), "belongs to an instance"));
}

// A connection is checked against the class its scene attaches, which has
// its base's methods but not its subclasses' (spec §7.7).
TEST_CASE("inheritance scene connections belong to their attached class") {
	const auto connected = [](const std::string &p_in_base, const std::string &p_in_child) {
		FakeProject p;
		p.add_script("res://base.pet", "class_name Base\nextends Node\npub signal tick\npub func base_connected():\n\tpass\n", "Base");
		compiler::Scene base;
		base.path = "res://base.tscn";
		base.nodes = { { ".", "Node", "res://base.pet" } };
		base.connections = { { "tick", ".", ".", p_in_base } };
		compiler::Scene child;
		child.path = "res://child.tscn";
		child.nodes = { { ".", "Node", "res://test.pet" } };
		child.connections = { { "tick", ".", ".", p_in_child } };
		p.scenes = { base, child };
		return messages(check_scenes_in("extends Base\npub func child_connected():\n\tpass\n", p));
	};
	CHECK(connected("base_connected", "child_connected").empty());
	CHECK(connected("base_connected", "base_connected").empty());
	CHECK(contains(connected("child_connected", "child_connected"), "res://base.tscn: the signal \"tick\" of . is connected to child_connected(), which this class does not declare."));
}

// Spec §4.1, as GDScript checks it (modules/gdscript/gdscript_analyzer.cpp:1532-1556,
// 2008-2022, 3630-3644; modules/gdscript/gdscript_parser.cpp:715-754, 1773-1774, 4500-4524).
TEST_CASE("an abstract class declares methods its subclasses implement") {
	FakeProject p;
	p.add_script("res://action.pet", "@abstract\nclass_name Action\nextends Resource\n@export pub var label: String\n\n@abstract pub async func execute() -> int\n\n@abstract\nfunc cost() -> int\n\npub func describe() -> String:\n\treturn label + str(cost())\n", "Action");
	const auto action = compile_in(p.sources.at("res://action.pet"), FakeProject());
	REQUIRE_MESSAGE(action.ok(), messages(action));
	CHECK(action.module.is_abstract);
	CHECK((function_named(action.module, "cost").is_abstract && function_named(action.module, "cost").code.empty()));
	// @abstract on its own line was once taken for @rpc.
	CHECK(function_named(action.module, "cost").rpc.mode == 0);
	CHECK(!function_named(action.module, "describe").is_abstract);

	const auto child = compile_in("extends Action\npub async func execute() -> int:\n\treturn 1\n\nfunc cost() -> int:\n\treturn 2\n", p);
	REQUIRE_MESSAGE(child.ok(), messages(child));
	CHECK(!child.module.is_abstract);
	CHECK(compile_in("@abstract\nextends Action\nfunc cost() -> int:\n\treturn 2\n", p).ok());

	CHECK(contains(messages(compile_in("extends Action\nfunc cost() -> int:\n\treturn 2\n", p)), "must implement \"Action.execute()\", and the other abstract methods it inherits, or be marked @abstract."));
	CHECK(contains(messages(compile_in("extends Node\n@abstract func f()\n", p)), "is not abstract but declares the abstract \"f()\"; mark the class @abstract."));
	CHECK(contains(messages(compile_in("@abstract\nextends Node\n@abstract func f():\n\tpass\n", p)), "An abstract function has no body"));
	CHECK(contains(messages(compile_in("@abstract\nextends Node\n@abstract static func f()\n", p)), "A static function cannot be @abstract."));
	CHECK(contains(messages(compile_in("extends Node\n@abstract var x := 1\n", p)), "@abstract applies to classes and functions."));
	CHECK(contains(messages(compile_in("extends Node\nfunc f():\n\tvar a := Action.new()\n", p)), "Action is abstract and cannot be instantiated"));
	CHECK(contains(messages(compile_in("extends Action\npub async func execute() -> int:\n\treturn 1\n\nfunc cost() -> int:\n\treturn super()\n", p)), "\"cost()\" is abstract in the base class"));
	// Before a function it is the function's, even at the top of the file.
	CHECK(contains(messages(compile_in("@abstract func f()\n", p)), "is not abstract but declares the abstract"));
}
