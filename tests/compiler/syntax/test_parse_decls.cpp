#include "base/support.h"
#include "compiler/syntax/cst.h"
#include "compiler/syntax/parser.h"
#include "doctest.h"
#include "syntax/conventions.h"

#include <initializer_list>
#include <memory>
#include <string>
#include <vector>

using namespace petrichor;
using namespace petrichor::tests;
using syntax::NodeIndex;
using syntax::NodeKind;
namespace attr = syntax::attr;
namespace slot = syntax::slot;

// Declarations and statements: the parser's messages that the old tests pin
// (test_checker, test_inner_classes, test_rest, test_structs, test_static_vars,
// test_accessors, test_inheritance, test_classes; where a source has a syntax
// error the old compile() reported only those, so its expectation is the
// parser's), and the tree each declaration makes, as cst.h lays it out.

namespace {

using Errors = std::vector<std::string>;
using Kinds = std::vector<NodeKind>;

std::string joined(const Errors &p_lines) {
	std::string text;
	for (const std::string &line : p_lines) {
		text += line + "\n";
	}
	return text;
}

Errors errors_of(const std::string &p_text) {
	Tables tables;
	return diagnostic_lines(*parse_text(tables, p_text));
}

bool contains(const std::string &p_text, const std::string &p_part) {
	return p_text.find(p_part) != std::string::npos;
}

bool has_error(const std::string &p_text, const std::string &p_part) {
	return contains(joined(errors_of(p_text)), p_part);
}

// A function's body, as the old helpers write it (tests/compiler/helpers.cpp:393).
std::string in_function(const std::string &p_body) {
	std::string body;
	size_t start = 0;
	while (start <= p_body.size()) {
		const size_t end = p_body.find('\n', start);
		body += "\t" + p_body.substr(start, end == std::string::npos ? std::string::npos : end - start) + "\n";
		if (end == std::string::npos) {
			break;
		}
		start = end + 1;
	}
	return "extends Node\n\nfunc f() -> void:\n" + body;
}

struct Parsed {
	Tables tables;
	std::shared_ptr<const syntax::ParsedFile> file;

	explicit Parsed(const std::string &p_text) :
			file(parse_text(tables, p_text)) {
		check_syntax({ "res://test.pet", p_text });
	}

	const syntax::SyntaxTree &tree() const { return file->tree; }
	Kinds kinds(NodeIndex p_node) const {
		Kinds kinds;
		for (const NodeIndex child : tree().children(p_node)) {
			kinds.push_back(tree().kind(child));
		}
		return kinds;
	}
	NodeIndex child(NodeIndex p_node, NodeKind p_kind, uint32_t p_nth = 0) const {
		for (const NodeIndex child : tree().children(p_node)) {
			if (tree().kind(child) == p_kind && p_nth-- == 0) {
				return child;
			}
		}
		return syntax::NO_NODE;
	}
	NodeIndex item(NodeKind p_kind, uint32_t p_nth = 0) const { return child(tree().root(), p_kind, p_nth); }
	NodeIndex slot(NodeIndex p_node, uint8_t p_slot) const { return tree().slot(p_node, p_slot); }
	bool has(NodeIndex p_node, uint8_t p_slot) const { return tree().has(p_node, p_slot); }
	uint8_t attrs(NodeIndex p_node) const { return tree().attrs(p_node); }
	bool slot_mask_is(NodeIndex p_node, std::initializer_list<uint8_t> p_slots) const {
		uint8_t mask = 0;
		for (const uint8_t each : p_slots) {
			mask |= uint8_t(1u << each);
		}
		return tree().slot_mask(p_node) == mask;
	}
	std::string text(NodeIndex p_node) const {
		const base::Span span = tree().span(file->tokens, p_node);
		return std::string(file->text().text().substr(span.begin, span.size()));
	}
};

} // namespace

// test_checker.cpp:12-21.
TEST_CASE("a class annotation is reported once, and the header after it still reads") {
	CHECK(joined(errors_of("@tool\n@tool\nclass_name X\nextends Node\n")) == "2:2: @tool is written twice.\n");
	CHECK(joined(errors_of("@icon(\"res://a#b.svg\") class_name X extends Node\n")) == "");
	// GDScript takes a string literal, and only once (modules/gdscript/gdscript_parser.cpp:4422-4440, 4465-4473).
	CHECK(joined(errors_of("@icon(\"\")\nextends Node\n")) == "1:7: @icon takes the path of an image, as in \"@icon(\"res://icon.svg\")\".\n");
	CHECK(contains(joined(errors_of("const ICON := \"a.svg\"\n@icon(ICON)\nextends Node\n")), "@icon comes before the variables and functions of the class."));
	CHECK(contains(joined(errors_of("@icon(\"a.svg\")\n@icon(\"b.svg\")\nextends Node\n")), "@icon is written twice."));
	CHECK(joined(errors_of("@static_unload\nextends Node\n")) == "");
	CHECK(joined(errors_of("extends Node\n@export pub var x := 1\n")) == "");
}

// test_checker.cpp:23-27; modules/gdscript/gdscript_parser.cpp:798-806, 1182-1190, 2177-2182.
TEST_CASE("a string on a line of its own is a comment") {
	CHECK(errors_of("\"What the class is for.\"\nclass_name X\nextends Node\n'Its state.'\nvar x := 1\nr\"a\\b\"\n\nfunc f() -> int:\n\t\"What f gives.\"\n\treturn x\n").empty());
	CHECK(contains(joined(errors_of("extends Node\n\"a\" var x := 1\n")), "A string used as a comment has a line to itself."));
}

// test_checker.cpp:29-41. Spec §2.2: the keywords this language adds are
// keywords only where their syntax begins.
TEST_CASE("pub, struct, interface, implements, async and None are names elsewhere") {
	CHECK(errors_of("extends Node\nenum TranslationSource { None, Guess }\npub var pub := 1\nvar interface := TranslationSource.None\n\n\n"
					"pub func struct(implements: int) -> int:\n\tvar async := implements + pub\n\treturn async\n")
					.empty());
	// A bare None is always the empty Option, so nothing its bare name reaches is named None.
	CHECK(has_error("extends Node\nvar None := 1\n", "\"None\" is the empty value, like null, so it cannot be a name."));
	CHECK(has_error("extends Node\n\n\nfunc None():\n\tpass\n", "\"None\" is the empty value"));
	CHECK(has_error("extends Node\nenum { None, Guess }\n", "\"None\" is the empty value"));
	CHECK(has_error("extends Node\n\n\nstruct Hit:\n\tvar None := 0\n", "\"None\" is the empty value"));
	// No class could implement an interface member named None.
	CHECK(has_error("extends Node\n\n\ninterface Named:\n\tfunc None() -> void\n", "\"None\" is the empty value"));
}

// test_checker.cpp:43-61; modules/gdscript/gdscript_parser.cpp:187, 5238-5298.
TEST_CASE("@rpc applies to functions, and the other member annotations to variables") {
	CHECK(errors_of("extends Node\n@rpc(\"any_peer\", \"call_local\", \"unreliable\", 1)\npub func hit(amount: int):\n\tpass\n\n@rpc\npub func sync_state():\n\tpass\n").empty());
	CHECK(contains(joined(errors_of("extends Node\n@rpc\nvar x := 1\n")), "@rpc is for functions."));
	CHECK(contains(joined(errors_of("extends Node\n@export\nfunc f():\n\tpass\n")), "@export is for variables."));
}

// test_checker.cpp:63-71; modules/gdscript/gdscript_parser.cpp:182-184.
TEST_CASE("@warning_ignore stands before members and statements, and its regions anywhere") {
	CHECK(errors_of("extends Node\n@warning_ignore_start(\"unused_variable\")\n@warning_ignore(\"unused_parameter\")\nfunc f(x: int):\n\t@warning_ignore(\"integer_division\")\n\tvar y := x / 2\n\t@warning_ignore_start(\"narrowing_conversion\")\n\tprint(y)\n\t@warning_ignore_restore(\"narrowing_conversion\")\n@warning_ignore_restore(\"unused_variable\")\n@warning_ignore(\"x\")\nvar z := 1\n").empty());
	CHECK(contains(joined(errors_of(in_function("@export pub var y := 1"))), "@export cannot stand inside a function."));
}

// test_checker.cpp:435-461, the parser's part: what parses without a syntax
// error, each as a script of corpus v1 writes it.
TEST_CASE("the parser takes GDScript's names match and when, blocks on a line, accessors and lambdas over lines") {
	CHECK(errors_of(in_function("var a := !true; var b := not a")).empty());
	// A block on the line of its colon takes the statements up to the end of the
	// line (modules/gdscript/gdscript_parser.cpp:1966-2010; ed1daf0).
	CHECK(errors_of(in_function("if randi() > 0: var x := 1; print(x)\nelse: var x := 2; x += 1\nvar x := 3")).empty());
	CHECK(errors_of("extends Node\n\nfunc f() -> int: print(1); return 0\n").empty());
	CHECK(errors_of("extends Node\nvar when: Label?\nfunc match(m: Array) -> int:\n\tvar start := m.size()\n\tfor match in m:\n\t\tstart += 1\n\tmatch start:\n\t\t0 when when != None:\n\t\t\tpass\n\treturn start\n").empty());
	CHECK(errors_of("extends Node\n@export var priority: int = 0:\n\tset = set_priority,\n\tget = get_priority\nvar position_x := 0.0:\n\tget:\n\t\treturn position_x\nfunc set_priority(value: int) -> void:\n\tpriority = value\nfunc get_priority() -> int:\n\treturn priority\n").empty());
	CHECK(errors_of("extends Node\nvar map:\n\tset = _set_map\nfunc _set_map(value: Node) -> void:\n\tpass\n").empty());
	CHECK(errors_of(in_function("var add := (func named(a: int,\n\t\tb: int) -> void:\n\tprint(a + b))\nadd.call(1, 2)")).empty());
	CHECK(errors_of("extends Node\nfunc run(f: Callable, a: float, b: float) -> void:\n\tpass\nfunc go() -> void:\n\trun(\n\t\t\tfunc(v: float) -> void:\n\t\t\t\tprint(v), 0.0, 1.0\n\t\t)\n").empty());
}

// test_checker.cpp:418-421. Spec §8.3.
TEST_CASE("assert takes its condition and message in parentheses") {
	CHECK(joined(errors_of(in_function("var n := randi()\nassert(n >= 0)\nassert(n >= 0, \"negative: \" + str(n))\nassert(n >= 0, \"negative\",)\nassert(\n\tn >= 0,\n\t\"negative\"\n)"))) == "");
	CHECK(has_error(in_function("assert true"), "Expected \"(\", found \"true\"."));
}

// test_checker.cpp:555-560, test_inner_classes.cpp:238-240. Spec §2.1.
TEST_CASE("the class header comes before the members, and only the file's class has one with class_name") {
	CHECK(has_error("class_name A\nclass_name B\nextends Node\n", "already has a name"));
	CHECK(has_error("extends Node\nvar a := 1\nclass_name A\n", "comes before the variables and functions of the class"));
	CHECK(has_error("extends Node\n\nfunc f():\n\tpass\n\nextends Node2D\n", "comes before the variables and functions of the class"));
	CHECK(has_error("extends Node\nclass Shot:\n\tclass_name Shot\n", "\"class_name\" is for the class of the file. An inner class has its name after \"class\"."));
	CHECK(has_error("extends Node\nclass Shot:\n\t@icon(\"res://a.svg\")\n\tvar x := 1\n", "@icon is for the class of the file, not for an inner class."));
	CHECK(has_error("extends Node\nclass Shot:\n\tvar x := 1\n\textends Node\n", "\"extends\" comes before the variables and functions of the class."));
}

// test_rest.cpp:22-28: the parser's part; a rest parameter's type is checked later.
TEST_CASE("a rest parameter is the last, without a default, and not a signal's") {
	CHECK(errors_of("func f(...rest) -> void:\n\tpass\n").empty());
	CHECK(has_error("func f(...rest: Array = []) -> void:\n\tpass\n", "so it has no default value"));
	CHECK(has_error("func f(...rest: Array, last: int) -> void:\n\tpass\n", "so it has to be the last"));
	CHECK(has_error("signal said(...words: Array)\n", "A signal cannot have a parameter with \"...\""));
}

// test_structs.cpp:35-36, test_static_vars.cpp:83-88, test_accessors.cpp:56,
// test_inheritance.cpp:234, test_classes.cpp:594-596.
TEST_CASE("declarations that the parser refuses") {
	// A field not yet named.
	CHECK(errors_of("struct Hit:\n\tvar : int\n\nfunc f() -> void:\n\tHit(3)\n") == Errors{ "2:6: Expected a field name, found \":\"." });
	CHECK(has_error("extends Node\n@export static var a := 1\n", "A static variable cannot have @export."));
	CHECK(has_error("extends Node\n@onready static var a := 1\n", "A static variable cannot have @onready."));
	CHECK(has_error("@reflect static var a := 1\n", "A static variable cannot have @reflect."));
	CHECK(has_error("extends Node\n@rpc static func a(): pass\n", "A static function cannot have @rpc."));
	CHECK(errors_of("@late static var a: Node\n").empty());
	CHECK(has_error("extends Node\nstatic const A := 1\n", "Only variables and functions can be static."));
	CHECK(has_error("extends Node\nvar y: int = 0:\n\tset(a):\n\t\tpass\n\tset(b):\n\t\tpass\n", "The property already has a \"set\"."));
	CHECK(has_error("extends Node\nvar y := 1\n@abstract var x := 1\n", "@abstract is for classes and functions."));
	CHECK(has_error("extends Node\n@readonly\nvar x: int = 1\n", "@readonly is only for the properties of an interface."));
	CHECK(has_error("pub interface Kind:\n\tfunc a():\n\t\tpass\n", "A function in an interface has no body. The class that implements it writes one."));
}

// The tree of each declaration, as cst.h lays it out; what the outline and
// later stages read.
TEST_CASE("the file's header is items of the file: its annotations, class_name, extends and implements") {
	const Parsed parsed("@tool\n@icon(\"res://i.svg\")\nclass_name Player extends CharacterBody3D implements Combat.Damageable, Named\n@export_group(\"Stats\")\n@export var hp := 3\n");
	CHECK(parsed.file->diagnostics.empty());
	CHECK(parsed.kinds(parsed.tree().root()) == Kinds{ NodeKind::Annotation, NodeKind::Annotation, NodeKind::ClassNameClause, NodeKind::ExtendsClause, NodeKind::ImplementsClause, NodeKind::Annotation, NodeKind::VarDecl });
	CHECK(parsed.attrs(parsed.item(NodeKind::Annotation, 1)) == attr::PARENS);
	CHECK(parsed.kinds(parsed.item(NodeKind::Annotation, 1)) == Kinds{ NodeKind::Literal });
	CHECK(parsed.text(parsed.slot(parsed.item(NodeKind::ExtendsClause), slot::Extends::Target)) == "CharacterBody3D");
	CHECK(parsed.kinds(parsed.item(NodeKind::ImplementsClause)) == Kinds{ NodeKind::TypeName, NodeKind::TypeName });
	const NodeIndex hp = parsed.item(NodeKind::VarDecl);
	CHECK(parsed.attrs(hp) == attr::INFERRED);
	CHECK(parsed.kinds(parsed.slot(hp, slot::Var::Annotations)) == Kinds{ NodeKind::Annotation });
	CHECK(parsed.has(hp, slot::Var::Initializer));
	CHECK(!parsed.has(hp, slot::Var::Type));
	// @abstract heads the class where the header follows it (gdscript_parser.cpp:715-754).
	const Parsed abstract("@abstract\nextends Node\n@abstract func f()\n");
	CHECK(abstract.file->diagnostics.empty());
	CHECK(abstract.kinds(abstract.tree().root()) == Kinds{ NodeKind::Annotation, NodeKind::ExtendsClause, NodeKind::FuncDecl });
	const NodeIndex f = abstract.item(NodeKind::FuncDecl);
	CHECK(abstract.has(f, slot::Func::Annotations));
	CHECK(!abstract.has(f, slot::Func::Body));
}

// GDScript gives the @export to the variable after the group (6b1d992
// modules/gdscript/gdscript_parser.cpp:1155-1180).
TEST_CASE("annotations before an export group are reported, and are no member's") {
	const Parsed parsed("extends Node\n@export\n@export_group(\"G\")\nvar x := 1\n");
	CHECK(joined(diagnostic_lines(*parsed.file)) == "2:2: @export stands before a declaration, not before @export_group.\n");
	CHECK(parsed.kinds(parsed.tree().root()) == Kinds{ NodeKind::ExtendsClause, NodeKind::Annotation, NodeKind::Annotation, NodeKind::VarDecl });
	CHECK(!parsed.has(parsed.item(NodeKind::VarDecl), slot::Var::Annotations));
}

TEST_CASE("an inner class takes its header on its line or at the top of its body") {
	const Parsed parsed("extends Node\n@abstract pub class Shape extends Node2D implements Drawn:\n\tvar x := 1\nclass Square:\n\textends Shape\n\tfunc area() -> float:\n\t\treturn 1.0\n");
	CHECK(parsed.file->diagnostics.empty());
	const NodeIndex shape = parsed.item(NodeKind::ClassDecl);
	CHECK(parsed.attrs(shape) == attr::PUB);
	CHECK(parsed.kinds(shape) == Kinds{ NodeKind::List, NodeKind::ExtendsClause, NodeKind::ImplementsClause, NodeKind::Block });
	CHECK(parsed.kinds(parsed.slot(shape, slot::Class::Body)) == Kinds{ NodeKind::VarDecl });
	const NodeIndex square = parsed.item(NodeKind::ClassDecl, 1);
	CHECK(parsed.kinds(square) == Kinds{ NodeKind::Block });
	CHECK(parsed.kinds(parsed.slot(square, slot::Class::Body)) == Kinds{ NodeKind::ExtendsClause, NodeKind::FuncDecl });
}

TEST_CASE("a property keeps its accessors under it, in a block or on its line") {
	const Parsed parsed("extends Node\nvar y: int = 0:\n\tset(value):\n\t\tpass\n\tget:\n\t\treturn 1\nvar z: int: set = put, get = take\nvar w:\n\tget:\n\t\treturn 2\n\tset = put\n");
	CHECK(parsed.file->diagnostics.empty());
	const NodeIndex y = parsed.item(NodeKind::VarDecl);
	CHECK(parsed.slot_mask_is(y, { slot::Var::Type, slot::Var::Initializer, slot::Var::Accessors }));
	const NodeIndex accessors = parsed.slot(y, slot::Var::Accessors);
	REQUIRE(parsed.kinds(accessors) == Kinds{ NodeKind::SetterDecl, NodeKind::GetterDecl });
	const NodeIndex setter = parsed.child(accessors, NodeKind::SetterDecl);
	CHECK(parsed.kinds(parsed.slot(setter, slot::Setter::Params)) == Kinds{ NodeKind::Param });
	CHECK(parsed.kinds(parsed.slot(setter, slot::Setter::Body)) == Kinds{ NodeKind::PassStmt });
	const NodeIndex z = parsed.item(NodeKind::VarDecl, 1);
	const NodeIndex named = parsed.slot(z, slot::Var::Accessors);
	REQUIRE(parsed.kinds(named) == Kinds{ NodeKind::NamedAccessor, NodeKind::NamedAccessor });
	CHECK(parsed.attrs(parsed.child(named, NodeKind::NamedAccessor)) == attr::SETTER);
	CHECK(parsed.attrs(parsed.child(named, NodeKind::NamedAccessor, 1)) == 0);
	const NodeIndex w = parsed.item(NodeKind::VarDecl, 2);
	CHECK(!parsed.has(w, slot::Var::Type));
	const NodeIndex mixed = parsed.slot(w, slot::Var::Accessors);
	CHECK(parsed.kinds(mixed) == Kinds{ NodeKind::GetterDecl, NodeKind::NamedAccessor });
}

// Spec 01 §1.4.1: at least one `enum_case`.
TEST_CASE("an enum without values is reported and kept") {
	const Parsed parsed("extends Node\nenum E {}\n");
	CHECK(joined(diagnostic_lines(*parsed.file)) == "2:9: An enum needs at least one value.\n");
	CHECK(parsed.kinds(parsed.slot(parsed.item(NodeKind::EnumDecl), slot::Enum::Values)).empty());
}

// Spec 01 §1.4.1 writes them `get:` and `set(value):`; spec 02 §2.2 requires
// them synchronous.
TEST_CASE("an async accessor is reported and kept") {
	const Parsed parsed("extends Node\nvar x: int:\n\tasync set(v):\n\t\tpass\n\tget():\n\t\treturn 2\n");
	CHECK(joined(diagnostic_lines(*parsed.file)) == "3:2: \"set\" cannot be async. Move the part that waits into an async function, and start it with \".detach()\".\n");
	CHECK(parsed.kinds(parsed.slot(parsed.item(NodeKind::VarDecl), slot::Var::Accessors)) == Kinds{ NodeKind::SetterDecl, NodeKind::GetterDecl });
}

// Spec 01 §1.4.1 item 4: each segment of a path takes arguments, a name after
// `.` may be a keyword, and a comma may end a list of types.
TEST_CASE("a type path is its segments, each with its type arguments") {
	const Parsed parsed("extends A[int].B\nvar x: Cache[int, String,].Entry[C].in?\nvar y: A.\n");
	CHECK(joined(diagnostic_lines(*parsed.file)) == "3:10: Expected a type name, found the end of the line.\n");
	const NodeIndex base = parsed.slot(parsed.item(NodeKind::ExtendsClause), slot::Extends::Target);
	CHECK(sexpr(*parsed.file, base) == "TypeName(TypeSegment(TypeName(int)) B)");
	const NodeIndex x = parsed.slot(parsed.item(NodeKind::VarDecl), slot::Var::Type);
	CHECK(sexpr(*parsed.file, x) == "TypeName(TypeSegment(TypeName(int) TypeName(String)) TypeSegment(TypeName(C)) in)");
	CHECK(parsed.attrs(x) == 1);
	CHECK(syntax::dotted_name(parsed.file->tree, x).size() == 3);
	CHECK(sexpr(*parsed.file, parsed.slot(parsed.item(NodeKind::VarDecl, 1), slot::Var::Type)) == "TypeName(A Missing)");
}

TEST_CASE("functions, signals and parameters record what is written") {
	const Parsed parsed("extends Node\npub static func f(a: int, b := 2, ...rest: Array) -> int:\n\treturn a\nasync func g(): pass\nsignal died\nsignal hit(amount: int)\n");
	CHECK(parsed.file->diagnostics.empty());
	const NodeIndex f = parsed.item(NodeKind::FuncDecl);
	CHECK(parsed.attrs(f) == (attr::PUB | attr::STATIC));
	CHECK(parsed.has(f, slot::Func::Return));
	const NodeIndex params = parsed.slot(f, slot::Func::Params);
	REQUIRE(parsed.kinds(params) == Kinds{ NodeKind::Param, NodeKind::Param, NodeKind::Param });
	CHECK(parsed.has(parsed.child(params, NodeKind::Param), slot::Param::Type));
	const NodeIndex b = parsed.child(params, NodeKind::Param, 1);
	CHECK(parsed.attrs(b) == attr::INFERRED);
	CHECK(parsed.has(b, slot::Param::Default));
	CHECK(parsed.attrs(parsed.child(params, NodeKind::Param, 2)) == attr::REST);
	const NodeIndex g = parsed.item(NodeKind::FuncDecl, 1);
	CHECK(parsed.attrs(g) == attr::ASYNC);
	CHECK(parsed.kinds(parsed.slot(g, slot::Func::Params)).empty());
	CHECK(parsed.kinds(parsed.slot(g, slot::Func::Body)) == Kinds{ NodeKind::PassStmt });
	CHECK(!parsed.has(parsed.item(NodeKind::SignalDecl), slot::Signal::Params));
	CHECK(parsed.kinds(parsed.slot(parsed.item(NodeKind::SignalDecl, 1), slot::Signal::Params)) == Kinds{ NodeKind::Field });
}

TEST_CASE("enums, structs and interfaces keep their members under them") {
	const Parsed parsed("extends Node\nenum { A, B = 2 }\nenum Command { IDLE, MOVE(target: Vector3, speed: float) }\n"
						"struct Hit:\n\tvar damage: int\n\tvar crit := false\n\tstatic func make() -> Hit:\n\t\treturn Hit(damage = 1)\n"
						"pub interface Damageable extends Named, Killable:\n\t@readonly\n\tvar hp: int\n\tsignal died\n\tfunc take(amount: int, kind: int = ...) -> void\n");
	CHECK(parsed.file->diagnostics.empty());
	const NodeIndex anonymous = parsed.item(NodeKind::EnumDecl);
	const NodeIndex values = parsed.slot(anonymous, slot::Enum::Values);
	REQUIRE(parsed.kinds(values) == Kinds{ NodeKind::EnumValue, NodeKind::EnumValue });
	CHECK(parsed.has(parsed.child(values, NodeKind::EnumValue, 1), slot::EnumValue::Value));
	const NodeIndex command = parsed.slot(parsed.item(NodeKind::EnumDecl, 1), slot::Enum::Values);
	const NodeIndex move = parsed.child(command, NodeKind::EnumValue, 1);
	CHECK(parsed.kinds(parsed.slot(move, slot::EnumValue::Payload)) == Kinds{ NodeKind::Field, NodeKind::Field });
	const NodeIndex hit = parsed.slot(parsed.item(NodeKind::StructDecl), slot::Struct::Body);
	REQUIRE(parsed.kinds(hit) == Kinds{ NodeKind::VarDecl, NodeKind::VarDecl, NodeKind::FuncDecl });
	CHECK(parsed.attrs(parsed.child(hit, NodeKind::VarDecl, 1)) == attr::INFERRED);
	CHECK(parsed.attrs(parsed.child(hit, NodeKind::FuncDecl)) == attr::STATIC);
	const NodeIndex damageable = parsed.item(NodeKind::InterfaceDecl);
	CHECK(parsed.attrs(damageable) == attr::PUB);
	CHECK(parsed.kinds(parsed.slot(damageable, slot::Interface::Extends)) == Kinds{ NodeKind::TypeName, NodeKind::TypeName });
	const NodeIndex members = parsed.slot(damageable, slot::Interface::Body);
	REQUIRE(parsed.kinds(members) == Kinds{ NodeKind::VarDecl, NodeKind::SignalDecl, NodeKind::FuncDecl });
	CHECK(parsed.has(parsed.child(members, NodeKind::VarDecl), slot::Var::Annotations));
	const NodeIndex take = parsed.child(members, NodeKind::FuncDecl);
	CHECK(!parsed.has(take, slot::Func::Body));
	const NodeIndex kind = parsed.child(parsed.slot(take, slot::Func::Params), NodeKind::Param, 1);
	CHECK(parsed.attrs(kind) == attr::ELIDED);
	CHECK(!parsed.has(kind, slot::Param::Default));
}

// Spec 01 §1.4.1 has no `static` before `const`.
TEST_CASE("a static constant is reported and kept as a constant") {
	const Parsed parsed("extends Node\nstatic const A := 1\n");
	CHECK(joined(diagnostic_lines(*parsed.file)) == "2:8: Only variables and functions can be static.\n");
	const NodeIndex constant = parsed.item(NodeKind::ConstDecl);
	REQUIRE(constant != syntax::NO_NODE);
	CHECK(parsed.attrs(constant) == attr::INFERRED);
}

TEST_CASE("statements are nodes of their block, elif branches of their if") {
	const Parsed parsed(in_function("@warning_ignore(\"unused_variable\")\nvar v := 1\nif a:\n\tpass\nelif b:\n\tpass\nelse:\n\tpass\nfor x: int in y:\n\tpass\nwhile c:\n\tbreak\nmatch d:\n\t1, 2 when e:\n\t\tcontinue\n\t_:\n\t\tpass\nconst K = 2\nx += 1\nassert(a, \"m\")\nbreakpoint\nif a: x = 1; y = 2\nreturn"));
	CHECK(parsed.file->diagnostics.empty());
	const NodeIndex body = parsed.slot(parsed.item(NodeKind::FuncDecl), slot::Func::Body);
	REQUIRE(parsed.kinds(body) == Kinds{ NodeKind::Annotation, NodeKind::VarDecl, NodeKind::IfStmt, NodeKind::ForStmt, NodeKind::WhileStmt, NodeKind::MatchStmt, NodeKind::ConstDecl, NodeKind::AssignStmt, NodeKind::AssertStmt, NodeKind::BreakpointStmt, NodeKind::IfStmt, NodeKind::ReturnStmt });
	CHECK(parsed.kinds(parsed.child(body, NodeKind::IfStmt)) == Kinds{ NodeKind::IfBranch, NodeKind::IfBranch, NodeKind::ElseBranch });
	CHECK(parsed.slot_mask_is(parsed.child(body, NodeKind::ForStmt), { slot::For::Type, slot::For::Iterable, slot::For::Body }));
	const NodeIndex branches = parsed.slot(parsed.child(body, NodeKind::MatchStmt), slot::Match::Branches);
	REQUIRE(parsed.kinds(branches) == Kinds{ NodeKind::MatchBranch, NodeKind::MatchBranch });
	const NodeIndex first = parsed.child(branches, NodeKind::MatchBranch);
	CHECK(parsed.slot_mask_is(first, { slot::MatchBranch::Patterns, slot::MatchBranch::Guard, slot::MatchBranch::Body }));
	CHECK(parsed.tree().child_count(parsed.slot(first, slot::MatchBranch::Patterns)) == 2);
	CHECK(parsed.kinds(parsed.child(body, NodeKind::AssertStmt)).size() == 2);
	const NodeIndex inline_if = parsed.child(body, NodeKind::IfStmt, 1);
	CHECK(parsed.kinds(parsed.slot(parsed.child(inline_if, NodeKind::IfBranch), slot::Branch::Body)) == Kinds{ NodeKind::AssignStmt, NodeKind::AssignStmt });
	CHECK(!parsed.has(parsed.child(body, NodeKind::ReturnStmt), slot::Single::Value));
}
