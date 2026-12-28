#include "compiler/engine/written_value.h"
#include "compiler/front/build.h"
#include "doctest.h"
#include "front/gdscript_members.h"
#include "front/project_files.h"

#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <sstream>

using namespace petrichor::tests;
using petrichor::compiler::engine::written_value;
using petrichor::compiler::engine::WrittenTypes;
using B = wire::Builtin;
using V = wire::ConstVal;

namespace {

std::string shown(const V &p_value);

std::string all(const std::vector<V> &p_values) {
	std::string text;
	for (const V &value : p_values) {
		text += (text.empty() ? "" : " ") + shown(value);
	}
	return text;
}

// The parts of a value of the type `p_type`.
std::string of(B p_type, const std::string &p_parts) {
	return std::to_string(int(p_type)) + "(" + p_parts + ")";
}

std::string shown(const V &p_value) {
	if (p_value.if_is<V::Later>()) {
		return "later";
	}
	if (p_value.if_is<V::None>()) {
		return "none";
	}
	if (const V::Bool *value = p_value.if_is<V::Bool>()) {
		return value->b ? "true" : "false";
	}
	if (const V::Int *value = p_value.if_is<V::Int>()) {
		return std::to_string(value->n);
	}
	if (const V::Float *value = p_value.if_is<V::Float>()) {
		double number = 0;
		std::memcpy(&number, &value->bits, sizeof(number));
		char text[64];
		std::snprintf(text, sizeof(text), "%.17gf", number);
		return text;
	}
	if (const V::String *value = p_value.if_is<V::String>()) {
		return "\"" + value->s + "\"";
	}
	if (const V::StringName *value = p_value.if_is<V::StringName>()) {
		return "&\"" + value->s + "\"";
	}
	if (const V::NodePath *value = p_value.if_is<V::NodePath>()) {
		return "^\"" + value->s + "\"";
	}
	if (const V::Enum *value = p_value.if_is<V::Enum>()) {
		return "enum " + std::to_string(value->n);
	}
	if (const V::Array *value = p_value.if_is<V::Array>()) {
		return (value->of ? "typed[" : "[") + all(value->vs) + "]";
	}
	if (const V::Dict *value = p_value.if_is<V::Dict>()) {
		std::string text = value->of ? "typed{" : "{";
		for (const auto &entry : value->kvs) {
			text += shown(entry.first) + ": " + shown(entry.second) + ";";
		}
		return text + "}";
	}
	if (const V::Parts *value = p_value.if_is<V::Parts>()) {
		return of(value->t, all(value->vs));
	}
	return "another";
}

std::string read(std::string_view p_text, const wire::View &p_type) {
	const WrittenTypes types{
		[](std::string_view) { return wire::View{ wire::View::Builtin{ B::Rid } }; },
		[](B p_single) { return p_single == B::Vector3 || p_single == B::Color; },
	};
	return shown(written_value(p_text, p_type, types));
}

std::string read(std::string_view p_text, B p_type) {
	return read(p_text, wire::View{ wire::View::Builtin{ p_type } });
}

// The engine alone, as the check and the build of a project ask about it.
class EngineFacts {
	petrichor::compiler::base::ProjectTables tables_;
	petrichor::compiler::snapshot::InputStore inputs_;
	std::shared_ptr<const petrichor::compiler::snapshot::Snapshot> snapshot_ = snapshot_of(FileBytes(), tables_);
	std::shared_ptr<const petrichor::compiler::engine::HostFacts> host_ = std::make_shared<const petrichor::compiler::engine::HostFacts>(tables_, snapshot_, inputs_, petrichor::compiler::engine::ForeignScripts::Named(), nullptr, 1);
	petrichor::compiler::front::BuildFacts facts_{ tables_, *snapshot_, host_ };

public:
	std::vector<wire::Fact> questions;

	EngineFacts() { host_->questions(questions); }

	wire::NameId number(std::string_view p_name) { return tables_.names.intern(p_name).index(); }
	std::string text(wire::NameId p_name) const { return std::string(tables_.names.text(tables_.names.at(p_name))); }
	std::string text(const wire::ClassRef &p_class) const { return text(p_class.if_is<wire::ClassRef::Engine>()->name); }

	template <typename Question>
	typename Question::Answer ask(const Question &p_question) const {
		wire::Bytes bytes;
		typename Question::Answer answer{};
		CHECK(facts_.answer(wire::Question(wire::Fact{ p_question }), bytes));
		CHECK(wire::decode(bytes, answer));
		return answer;
	}

	// As a type of its own, which a bitfield is not.
	bool has_enum(std::optional<wire::NameId> p_owner, wire::NameId p_name) const {
		const std::optional<wire::HostEnum> found = ask(wire::Fact::HostEnum{ p_owner, p_name });
		return found && !found->bitfield;
	}

	// The engine has every class and enum in the type, and none of them takes type arguments.
	bool has(const wire::View &p_type) const {
		using View = wire::View;
		if (const View::Cls *cls = p_type.if_is<View::Cls>()) {
			return cls->args.empty() && ask(wire::Fact::HostClass{ cls->c }).has_value();
		}
		if (const View::Enum *type = p_type.if_is<View::Enum>()) {
			const wire::EnumRef::Engine *name = type->e.if_is<wire::EnumRef::Engine>();
			return name && type->args.empty() && has_enum(name->owner, name->name);
		}
		if (const View::Option *option = p_type.if_is<View::Option>()) {
			return has(*option->t);
		}
		if (const View::Array *array = p_type.if_is<View::Array>()) {
			return has(*array->elem);
		}
		if (const View::Dict *dict = p_type.if_is<View::Dict>()) {
			return has(*dict->key) && has(*dict->val);
		}
		if (const View::Signal *signal = p_type.if_is<View::Signal>()) {
			return std::all_of(signal->params.begin(), signal->params.end(), [&](const View &p_param) { return has(p_param); });
		}
		return p_type.kind() == View::Kind::Variant || p_type.kind() == View::Kind::Builtin;
	}

	bool has(const wire::HostFunc &p_function) const {
		return std::all_of(p_function.params.begin(), p_function.params.end(), [&](const wire::HostParam &p_param) { return has(p_param.type); }) &&
				(!p_function.rest || has(*p_function.rest)) && (p_function.result.kind() == wire::View::Kind::Void || has(p_function.result));
	}
};

} // namespace

TEST_CASE("values that the engine writes are read") {
	CHECK(read("null", B::Int) == "none");
	CHECK(read("true", B::Bool) == "true");
	CHECK(read("-9223372036854775808", B::Int) == "-9223372036854775808");
	// The type of the parameter tells what the text leaves open.
	CHECK(read("-1", B::Float) == "-1f");
	CHECK(read("1e-05", B::Float) == "1.0000000000000001e-05f");
	CHECK(read("-inf", B::Float) == "-inff");
	CHECK(read("2", wire::View{ wire::View::Enum{ { wire::EnumRef::Engine{ std::nullopt, 7 } }, {} } }) == "enum 2");
	CHECK(read("\"\"", B::StringName) == "&\"\"");
	CHECK(read("&\"Master\"", B::StringName) == "&\"Master\"");
	CHECK(read("\"a\\\\b\\\"c, d\"", B::String) == "\"a\\b\"c, d\"");
	CHECK(read("NodePath(\"A/B:c\")", B::NodePath) == "^\"A/B:c\"");
	CHECK(read("[1, [true, null], \"x\"]", B::BareArray) == "[1 [true none] \"x\"]");
	CHECK(read("Array[RID]([])", B::BareArray) == "typed[]");
	CHECK(read("{\n\"a\": 1,\n2: []\n}", B::BareDict) == "{\"a\": 1;2: [];}");
	CHECK(read("Dictionary[RID, RID]({\n1: \"b\"\n})", B::BareDict) == "typed{1: \"b\";}");
	CHECK(read("Callable()", B::BareCallable) == of(B::BareCallable, ""));
	CHECK(read("RID()", B::Rid) == of(B::Rid, ""));
	// Rounded to 32 bits where the type holds them so.
	CHECK(read("Color(0.1, 0, 0, 1)", B::Color) == of(B::Color, "0.10000000149011612f 0f 0f 1f"));
	CHECK(read("Vector2(0.1, -2)", B::Vector2) == of(B::Vector2, "0.10000000000000001f -2f"));
	CHECK(read("Vector2i(-1, 2)", B::Vector2i) == of(B::Vector2i, "-1 2"));
	CHECK(read("Rect2i(1, 2, 3, 4)", B::Rect2i) == of(B::Rect2i, of(B::Vector2i, "1 2") + " " + of(B::Vector2i, "3 4")));
	CHECK(read("Plane(1, 2, 3, 4)", B::Plane) == of(B::Plane, of(B::Vector3, "1f 2f 3f") + " 4f"));
	// The engine writes the rows of the basis, and `x`, `y` and `z` are its columns.
	const std::string basis = of(B::Basis, of(B::Vector3, "1f 4f 7f") + " " + of(B::Vector3, "2f 5f 8f") + " " + of(B::Vector3, "3f 6f 9f"));
	CHECK(read("Transform3D(1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12)", B::Transform3D) == of(B::Transform3D, basis + " " + of(B::Vector3, "10f 11f 12f")));
	CHECK(read("PackedStringArray(\"a\", \"b\")", B::PackedStringArray) == of(B::PackedStringArray, "\"a\" \"b\""));
	CHECK(read("PackedVector2Array(1, 2, 3, 4)", B::PackedVector2Array) == of(B::PackedVector2Array, of(B::Vector2, "1f 2f") + " " + of(B::Vector2, "3f 4f")));
	for (const char *text : { "", "Object(Node,\"name\":\"a\")", "Resource(\"res://a.tres\")", "Vector2(1)", "Vector2(1, 2", "[1, Object()]", "1 2", "\"a", "RID(3)", "PackedVector2Array(1)" }) {
		CAPTURE(text);
		CHECK(read(text, B::Int) == "later");
	}
}

TEST_CASE("every default in the engine's interface is a value") {
	EngineFacts engine;
	int defaults = 0;
	for (const wire::Fact &question : engine.questions) {
		const wire::Fact::HostMember *of = question.if_is<wire::Fact::HostMember>();
		const auto member = of ? engine.ask(*of) : std::nullopt;
		if (const wire::HostMember::Method *method = member ? member->second.if_is<wire::HostMember::Method>() : nullptr) {
			for (const wire::HostParam &param : method->f.params) {
				if (param.default_) {
					defaults++;
					const std::string name = engine.text(of->n);
					CAPTURE(name);
					CHECK(shown(*param.default_).find("later") == std::string::npos);
				}
			}
		}
	}
	CHECK(defaults > 1800);
	MESSAGE(defaults << " defaults");
}

// The conditions of Front.FactsOk (lean/Front/Ok.lean) on what the engine declares: `host…`,
// `object`, `core` and `global`. No Lean code establishes them.
TEST_CASE("the engine's classes, members and names are of the form that Lean takes for granted") {
	using F = wire::Fact;
	EngineFacts engine;
	const auto cls = [&](const char *p_name) { return wire::ClassRef{ wire::ClassRef::Engine{ engine.number(p_name) } }; };
	const auto base = [&](const char *p_name) {
		const std::optional<wire::HostClass> found = engine.ask(F::HostClass{ cls(p_name) });
		return found ? found->base : std::nullopt;
	};
	const wire::ClassRef object = cls("Object");
	const std::optional<wire::HostClass> root = engine.ask(F::HostClass{ object });
	REQUIRE(root);
	CHECK(root->depth == 0);
	CHECK(base("RefCounted") == object);
	CHECK(base("Node") == object);
	CHECK(base("Resource") == cls("RefCounted"));
	CHECK(base("PackedScene") == cls("Resource"));

	size_t classes = 0;
	size_t members = 0;
	size_t globals = 0;
	for (const F &question : engine.questions) {
		if (const F::HostClass *asked = question.if_is<F::HostClass>()) {
			const std::string name = engine.text(asked->c);
			CAPTURE(name);
			const std::optional<wire::HostClass> found = engine.ask(*asked);
			REQUIRE(found);
			CHECK(found->base.has_value() == !(asked->c == object));
			if (found->base) {
				CHECK(found->base->kind() == wire::ClassRef::Kind::Engine);
				const std::optional<wire::HostClass> above = engine.ask(F::HostClass{ *found->base });
				CHECK((above && above->depth < found->depth));
			}
			classes++;
		} else if (const F::HostMember *member = question.if_is<F::HostMember>()) {
			const wire::HostRef::Cls *in = member->h.if_is<wire::HostRef::Cls>();
			const std::string name = (in ? engine.text(in->c) : "builtin " + std::to_string(int(member->h.if_is<wire::HostRef::Builtin>()->b))) + "." + engine.text(member->n);
			CAPTURE(name);
			const auto found = engine.ask(*member);
			REQUIRE(found);
			CHECK(found->first == (in ? std::optional<wire::ClassRef>(in->c) : std::nullopt));
			using M = wire::HostMember;
			const M &declared = found->second;
			if (const M::Method *method = declared.if_is<M::Method>()) {
				CHECK(engine.has(method->f));
			} else if (const M::Prop *prop = declared.if_is<M::Prop>()) {
				CHECK(engine.has(prop->read));
				CHECK((!prop->write || engine.has(*prop->write)));
			} else if (const M::Signal *signal = declared.if_is<M::Signal>()) {
				CHECK(engine.has(signal->type));
			} else if (const M::Const *constant = declared.if_is<M::Const>()) {
				CHECK(engine.has(constant->type));
			} else {
				const M::Enum *type = declared.if_is<M::Enum>();
				REQUIRE(type);
				// The owner of a value type's enum is its name, which the question about the member lacks.
				const auto of_value = [&](const F &p_question) {
					const F::HostEnum *owned = p_question.if_is<F::HostEnum>();
					return owned && owned->owner && owned->n == member->n && petrichor::compiler::engine::value_type(engine.text(*owned->owner)) == member->h.if_is<wire::HostRef::Builtin>()->b && engine.has_enum(owned->owner, owned->n);
				};
				CHECK((type->bitfield || (in ? engine.has_enum(in->c.if_is<wire::ClassRef::Engine>()->name, member->n) : std::any_of(engine.questions.begin(), engine.questions.end(), of_value))));
			}
			members++;
		} else if (const F::Global *global = question.if_is<F::Global>()) {
			const std::string name = engine.text(global->n);
			CAPTURE(name);
			const std::vector<wire::Global> meanings = engine.ask(*global);
			REQUIRE(meanings.size() == 1);
			using G = wire::Global;
			if (const G::Host *host = meanings[0].if_is<G::Host>()) {
				CHECK(engine.ask(F::HostClass{ host->c }).has_value());
			} else if (const G::Enum *type = meanings[0].if_is<G::Enum>()) {
				CHECK((type->bitfield || engine.has_enum(std::nullopt, global->n)));
			} else if (const G::Const *constant = meanings[0].if_is<G::Const>()) {
				CHECK(engine.has(constant->type));
			} else {
				const G::Utility *utility = meanings[0].if_is<G::Utility>();
				REQUIRE(utility);
				CHECK(engine.has(utility->f));
			}
			globals++;
		}
	}
	CHECK(classes > 800);
	CHECK(members > 10000);
	CHECK(globals > classes);
	MESSAGE(classes << " classes, " << members << " members, " << globals << " names outside of them");
}

TEST_CASE("the methods of the engine that its API file does not tell in full") {
	ProjectFiles project(FileBytes{}, nullptr);
	const auto number = [&](const char *p_name) { return project.tables().names.intern(p_name).index(); };
	const auto method = [&](const char *p_class, const char *p_name) {
		const auto found = std::get<0>(project.facts().parts().host->member({ wire::HostRef::Cls{ { wire::ClassRef::Engine{ number(p_class) } } } }, number(p_name)));
		const wire::HostMember::Method *of = found ? found->second.if_is<wire::HostMember::Method>() : nullptr;
		CHECK(of);
		return of ? of->f : wire::HostFunc();
	};
	// docs/spec 06 §6.3.1: rpc gives the state of the sending.
	const wire::View error{ wire::View::Enum{ { wire::EnumRef::Engine{ std::nullopt, number("Error") } }, {} } };
	CHECK(method("Node", "rpc").result == error);
	CHECK(method("Node", "rpc_id").result == error);
	// Registered by hand, so that ClassDB alone has them.
	CHECK(method("Node", "free").result == wire::View{ wire::View::Void{} });
	CHECK_FALSE(method("Node", "free").virtual_);
	CHECK(method("Node", "_get").virtual_);
	CHECK(method("Node", "_get").result == wire::View{ wire::View::Variant{} });
}

TEST_CASE("which methods change the container that they are called on") {
	ProjectFiles project(FileBytes{}, nullptr);
	const auto number = [&](const char *p_name) { return project.tables().names.intern(p_name).index(); };
	const auto changes = [&](wire::Builtin p_type, const char *p_name) {
		const auto found = std::get<0>(project.facts().parts().host->member({ wire::HostRef::Builtin{ p_type } }, number(p_name)));
		const wire::HostMember::Method *of = found ? found->second.if_is<wire::HostMember::Method>() : nullptr;
		REQUIRE(of);
		return of->f.changes;
	};
	for (const char *name : { "set", "append", "push_back", "append_array", "insert", "remove_at", "resize", "fill", "clear", "sort", "reverse" }) {
		CAPTURE(name);
		CHECK(changes(wire::Builtin::PackedVector2Array, name));
	}
	for (const char *name : { "encode_u8", "encode_var", "bswap16" }) {
		CAPTURE(name);
		CHECK(changes(wire::Builtin::PackedByteArray, name));
	}
	for (const char *name : { "size", "get", "has", "slice", "duplicate", "to_byte_array" }) {
		CAPTURE(name);
		CHECK_FALSE(changes(wire::Builtin::PackedVector2Array, name));
	}
	CHECK(changes(wire::Builtin::BareArray, "clear"));
	CHECK(changes(wire::Builtin::BareDict, "erase"));
	CHECK_FALSE(changes(wire::Builtin::BareDict, "has"));
}

TEST_CASE("a script of another language stands below the class that the snapshot names") {
	FileBytes files = {
		{ "actor.gd", "class_name Actor extends Node2D\n" },
		{ "hero.gd", "extends Actor\n" },
		{ "tool.gd", "extends \"hero.gd\"\n" },
		{ "plain.gd", "" },
		{ "one.gd", "extends \"two.gd\"\n" },
		{ "two.gd", "extends \"one.gd\"\n" },
		{ "below.gd", "extends \"one.gd\"\n" },
		{ "code.cs", "" },
		{ "own.pet", "class_name Own\n" },
	};
	ProjectFiles project(files, nullptr);
	const auto number = [&](const char *p_name) { return project.tables().names.intern(p_name).index(); };
	const auto engine = [&](const char *p_name) { return wire::ClassRef{ wire::ClassRef::Engine{ number(p_name) } }; };
	const auto script = [&](const char *p_path) { return wire::ClassRef{ wire::ClassRef::Script{ { project.tables().paths.intern(std::string("res://") + p_path).index(), 0 } } }; };
	const auto base = [&](const char *p_path) { return project.facts().parts().host->host_class(script(p_path)).value().base.value(); };
	const auto depth = [&](const wire::ClassRef &p_class) { return project.facts().parts().host->host_class(p_class).value().depth; };
	CHECK(base("actor.gd") == engine("Node2D"));
	CHECK(base("hero.gd") == script("actor.gd"));
	CHECK(base("tool.gd") == script("hero.gd"));
	CHECK(base("plain.gd") == engine("RefCounted"));
	// Of these only that they are objects: a circle, and a file of which nobody told anything.
	CHECK(base("one.gd") == engine("Object"));
	CHECK(base("two.gd") == engine("Object"));
	CHECK(base("below.gd") == script("one.gd"));
	CHECK(base("code.cs") == engine("Object"));
	for (const char *path : { "actor.gd", "hero.gd", "tool.gd", "plain.gd", "one.gd", "two.gd", "below.gd", "code.cs" }) {
		CAPTURE(path);
		CHECK(depth(script(path)) == depth(base(path)) + 1);
	}
	CHECK_FALSE(project.facts().parts().host->host_class(script("own.pet")));
	CHECK_FALSE(project.facts().parts().host->host_class(script("nowhere.gd")));

	// Another base is a change for each class below it, and for no other.
	files["actor.gd"] = "class_name Actor extends Node3D\n";
	files.erase("plain.gd");
	const ProjectFiles next(files, &project);
	const auto since = [&](const char *p_path) { return next.facts().parts().host->since(script(p_path)); };
	CHECK(next.facts().parts().host->host_class(script("actor.gd")).value().base == engine("Node3D"));
	for (const char *path : { "actor.gd", "hero.gd", "tool.gd", "plain.gd" }) {
		CAPTURE(path);
		CHECK(since(path) == next.state().revision());
	}
	for (const char *path : { "one.gd", "two.gd", "below.gd", "code.cs" }) {
		CAPTURE(path);
		CHECK(since(path) < next.state().revision());
	}
}

TEST_CASE("the members of a script of another language") {
	FileBytes files = {
		{ "actor.gd", R"(class_name Actor extends Node2D
signal hit(by: Own, damage: int)
enum Mode { WALK, RUN }
enum { NEAR = 2, FAR }
const LIMIT = 30
static var count: int
var target: Actor
var keeper: Own
var bag
var friends: Array[Actor]
func _init(title: String, level: int = 1):
	pass
func swing(force: float, at: Node = null) -> Actor:
	return self
static func make(...rest: Array) -> void:
	pass
func untyped(x):
	return x
)" },
		{ "hero.gd", "class_name Hero extends Actor\nfunc swing(force: float, at: Node = null, twice: bool = false) -> Hero:\n\treturn self\n" },
		{ "ghost.gd", "class_name Ghost extends Actor\nvar x := target()\n" },
		{ "plain.gd", "class_name Plain extends Node\n" },
		{ "pure.gd", "@abstract\nclass_name Pure extends Actor\n" },
		{ "code.cs", "" },
		{ "own.pet", "class_name Own\n" },
		{ "box.pet", "class_name Box[T]\n" },
	};
	ProjectFiles project(files, nullptr);
	const auto number = [&](const char *p_name) { return project.tables().names.intern(p_name).index(); };
	const auto script = [&](const char *p_path) { return wire::ClassRef{ wire::ClassRef::Script{ { project.tables().paths.intern(std::string("res://") + p_path).index(), 0 } } }; };
	const auto engine = [&](const char *p_name) { return wire::ClassRef{ wire::ClassRef::Engine{ number(p_name) } }; };
	const auto member = [&](const wire::ClassRef &p_class, const char *p_name) { return std::get<0>(project.facts().parts().host->member({ wire::HostRef::Cls{ p_class } }, number(p_name))); };
	const auto method = [&](const wire::ClassRef &p_class, const char *p_name) {
		const auto found = member(p_class, p_name);
		const wire::HostMember::Method *of = found ? found->second.if_is<wire::HostMember::Method>() : nullptr;
		REQUIRE(of);
		return of->f;
	};
	const auto value = [](B p_type) { return wire::View{ wire::View::Builtin{ p_type } }; };
	const auto object = [](wire::ClassRef p_class) { return wire::View{ wire::View::Cls{ std::move(p_class), {} } }; };
	const auto optional = [](wire::View p_type) { return wire::View{ wire::View::Option{ wire::Box<wire::View>(std::move(p_type)) } }; };
	const wire::View variant{ wire::View::Variant{} };
	const wire::ClassRef actor = script("actor.gd");
	const wire::ClassRef hero = script("hero.gd");

	// An object can be null wherever one comes from such a script.
	const wire::HostFunc swing = method(actor, "swing");
	REQUIRE(swing.params.size() == 2);
	CHECK(swing.params[0].type == value(B::Float));
	CHECK_FALSE(swing.params[0].default_);
	CHECK(swing.params[1].type == optional(object(engine("Node"))));
	CHECK(swing.params[1].default_);
	CHECK(swing.result == optional(object(actor)));
	CHECK_FALSE(swing.static_);
	CHECK(method(hero, "swing").params.size() == 3);
	CHECK(method(actor, "make").static_);
	CHECK(method(actor, "make").rest == variant);
	CHECK(method(actor, "make").result == wire::View{ wire::View::Void{} });
	CHECK(method(actor, "untyped").params[0].type == variant);
	CHECK(method(actor, "untyped").result == variant);
	const auto type = [&](const char *p_name) {
		const auto found = member(actor, p_name);
		REQUIRE(found);
		const wire::HostMember::Prop *prop = found->second.if_is<wire::HostMember::Prop>();
		REQUIRE(prop);
		CHECK(prop->write == prop->read);
		return prop->read;
	};
	CHECK(type("target") == optional(object(actor)));
	CHECK(type("keeper") == optional(object(script("own.pet"))));
	CHECK(type("bag") == variant);
	CHECK(type("count") == value(B::Int));
	CHECK(type("friends") == wire::View{ wire::View::Array{ wire::Box<wire::View>(object(actor)) } });
	const auto constant = [&](const char *p_name) {
		const auto found = member(actor, p_name);
		REQUIRE(found);
		const wire::HostMember::Const *of = found->second.if_is<wire::HostMember::Const>();
		REQUIRE(of);
		return *of;
	};
	CHECK(constant("LIMIT").value == V{ V::Int{ 30 } });
	CHECK(constant("LIMIT").type == value(B::Int));
	CHECK(constant("FAR").value == V{ V::Int{ 3 } });
	CHECK(constant("Mode").type == value(B::BareDict));
	const auto hit = member(hero, "hit");
	REQUIRE(hit);
	CHECK(hit->first == actor);
	const wire::HostMember::Signal *signal = hit->second.if_is<wire::HostMember::Signal>();
	REQUIRE(signal);
	// Godot emits it with any arguments, whatever it declares.
	CHECK(signal->type == value(B::BareSignal));

	// What is in none of the lists is not there, unless a script on the way up was not read.
	CHECK_FALSE(member(hero, "nowhere"));
	CHECK(member(hero, "position")->first == engine("Node2D"));
	const auto unknown = [&](const wire::ClassRef &p_class, const char *p_name) {
		const auto found = member(p_class, p_name);
		return found && found->second.if_is<wire::HostMember::Unknown>();
	};
	CHECK(unknown(script("ghost.gd"), "nowhere"));
	CHECK(method(script("ghost.gd"), "make").static_);
	CHECK(unknown(script("code.cs"), "nowhere"));
	CHECK_FALSE(unknown(script("code.cs"), "get_class"));

	// `new` takes what the nearest `_init` does, and gives the class that was asked.
	CHECK(method(hero, "new").static_);
	CHECK(method(hero, "new").params.size() == 2);
	CHECK(method(hero, "new").result == object(hero));
	CHECK(member(hero, "new")->first == hero);
	CHECK(unknown(script("plain.gd"), "new"));
	CHECK_FALSE(member(script("pure.gd"), "new"));
	CHECK_FALSE(member(engine("Node"), "new"));

	// The members of one can change with another, and with a name that a type can mean.
	const uint64_t before = project.state().revision();
	const auto since = [&](const ProjectFiles &p_project) { return p_project.facts().parts().host->since_members(actor); };
	CHECK(since(project) <= before);
	files["box.pet"] = "class_name Box[T]\nvar x: int\n";
	const ProjectFiles same(files, &project);
	CHECK(since(same) <= before);
	files["plain.gd"] = "class_name Plain extends Node\nvar x: int\n";
	const ProjectFiles edited(files, &same);
	CHECK(since(edited) == edited.state().revision());
	CHECK(edited.facts().parts().host->since(actor) <= before);
	files["own.pet"] = "class_name Other\n";
	const ProjectFiles renamed(files, &edited);
	CHECK(since(renamed) == renamed.state().revision());
}

TEST_CASE("the facts ask for the members of a script before they tell of one") {
	namespace snapshot = petrichor::compiler::snapshot;
	petrichor::compiler::base::ProjectTables tables;
	snapshot::InputStore inputs;
	const petrichor::compiler::project::State state({ &tables, &inputs }, snapshot_of({ { "a.gd", "class_name A extends Node\n" } }, tables), nullptr);
	const wire::ClassRef cls{ wire::ClassRef::Script{ { tables.paths.intern("res://a.gd").index(), 0 } } };
	const auto &host = *state.facts().parts().host;
	CHECK(host.host_class(cls));
	const auto answer = host.member({ wire::HostRef::Cls{ cls } }, tables.names.intern("get_name").index());
	const auto *missing = std::get_if<petrichor::compiler::front::Missing>(&answer);
	REQUIRE(missing);
	const auto *request = std::get_if<snapshot::ForeignMembersRequest>(&std::get<snapshot::InputRequest>(*missing));
	REQUIRE(request);
	CHECK(tables.paths.text(request->script) == "res://a.gd");
	CHECK(request->source == host.foreign_version());

	// Of an exported variable the engine tells the item types as `24/34:Node`.
	auto members = std::make_shared<snapshot::ForeignMembers>();
	members->script = request->script;
	members->source = request->source;
	members->properties.push_back({ "friends", { 28, "", 31, "24/34:A", 0 } });
	members->properties.push_back({ "levels", { 27, "", 38, "4/0:;2/1:0,10", 0 } });
	inputs.put_foreign_members(members);
	const auto type = [&](const char *p_name) { return std::get<0>(host.member({ wire::HostRef::Cls{ cls } }, tables.names.intern(p_name).index()))->second.if_is<wire::HostMember::Prop>()->read; };
	const auto value = [](B p_type) { return wire::View{ wire::View::Builtin{ p_type } }; };
	CHECK(type("friends") == wire::View{ wire::View::Array{ wire::Box<wire::View>(wire::View{ wire::View::Cls{ cls, {} } }) } });
	CHECK(type("levels") == wire::View{ wire::View::Dict{ wire::Box<wire::View>(value(B::String)), wire::Box<wire::View>(value(B::Int)) } });
}

// PETRICHOR_FRONT_SCRIPTS names folders with a project, with `;` between them. What the tests
// read of the members in their GDScript files goes to build/tests/scripts, for
// engine_scripts.py.
TEST_CASE("scripts that the environment names are written down") {
	const char *projects = std::getenv("PETRICHOR_FRONT_SCRIPTS");
	if (!projects) {
		return;
	}
	std::istringstream list(projects);
	for (std::string path; std::getline(list, path, ';');) {
		ProjectFiles project(path);
		const std::filesystem::path out = "build/tests/scripts/" + std::filesystem::path(path).filename().string() + ".txt";
		std::filesystem::create_directories(out.parent_path());
		std::ofstream text(out, std::ios::binary);
		for (const petrichor::compiler::base::FileId file : project.state().snapshot().files()) {
			const std::string name(project.tables().paths.text(file));
			if (std::filesystem::path(name).extension() == ".gd") {
				const petrichor::compiler::snapshot::ForeignMembers &members = project.members(file);
				text << "script " << name << '\n'
					 << shown(members);
			}
		}
	}
}
