#include "compiler/engine/written_value.h"
#include "compiler/front/build.h"
#include "compiler/syntax/cst.h"
#include "doctest.h"
#include "front/lean_library.h"

#include <algorithm>
#include <cstdio>
#include <cstring>
#include <map>

using namespace petrichor::tests;
namespace front = petrichor::compiler::front;
namespace wire = front::wire;
namespace syntax = petrichor::compiler::syntax;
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
	std::shared_ptr<const petrichor::compiler::snapshot::Snapshot> snapshot_ = snapshot_of(FileBytes(), tables_);
	petrichor::compiler::engine::HostFacts host_{ tables_.names, snapshot_->engine() };
	front::BuildFacts facts_{ tables_.names, *snapshot_, host_ };

public:
	std::vector<wire::Question> questions;

	EngineFacts() { host_.questions(questions); }

	wire::NameId number(std::string_view p_name) { return tables_.names.intern(p_name).index(); }
	std::string text(wire::NameId p_name) const { return std::string(tables_.names.text(tables_.names.at(p_name))); }
	std::string text(const wire::ClassRef &p_class) const { return text(p_class.if_is<wire::ClassRef::Engine>()->name); }

	// Both the question and the answer cross as bytes and keep what they say.
	template <typename Question>
	typename Question::Answer ask(const Question &p_question) const {
		const wire::Question question{ p_question };
		wire::Question arrived;
		CHECK(wire::decode(wire::encode(question), arrived));
		CHECK((arrived == question));
		wire::Bytes bytes;
		typename Question::Answer answer{};
		CHECK(facts_.answer(arrived, bytes));
		CHECK(wire::decode(bytes, answer));
		CHECK((wire::encode(answer) == bytes));
		return answer;
	}

	// Calls `p_visit` with a name and each function in the answers.
	template <typename Visit>
	void each_function(const Visit &p_visit) const {
		using F = wire::Question;
		for (const F &question : questions) {
			if (const F::HostClass *cls = question.if_is<F::HostClass>()) {
				if (const auto found = ask(*cls); found && found->create) {
					p_visit(text(cls->c) + ".new", *found->create);
				}
			} else if (const F::HostMember *member = question.if_is<F::HostMember>()) {
				const auto found = ask(*member);
				if (const auto *method = found ? found->second.if_is<wire::HostMember::Method>() : nullptr) {
					p_visit(text(member->n), method->f);
				}
			} else if (const F::Builtin *type = question.if_is<F::Builtin>()) {
				for (const wire::HostFunc &create : ask(*type).create) {
					p_visit("builtin " + std::to_string(int(type->b)), create);
				}
			} else if (const F::Global *global = question.if_is<F::Global>()) {
				for (const wire::Global &meaning : ask(*global)) {
					if (const auto *utility = meaning.if_is<wire::Global::Utility>()) {
						p_visit(text(global->n), utility->f);
					}
				}
			}
		}
	}

	// As a type of its own, which a bitfield is not.
	bool has_enum(std::optional<wire::NameId> p_owner, wire::NameId p_name) const {
		const std::optional<wire::HostEnum> found = ask(wire::Question::HostEnum{ p_owner, p_name });
		return found && !found->bitfield;
	}

	// The engine has every class and enum in the type, and none of them takes type arguments.
	bool has(const wire::View &p_type) const {
		using View = wire::View;
		if (const View::Cls *cls = p_type.if_is<View::Cls>()) {
			return cls->args.empty() && ask(wire::Question::HostClass{ cls->c }).has_value();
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
	int functions = 0;
	int defaults = 0;
	engine.each_function([&](const std::string &p_name, const wire::HostFunc &p_function) {
		CAPTURE(p_name);
		functions++;
		for (const wire::HostParam &param : p_function.params) {
			if (param.default_) {
				defaults++;
				CHECK(shown(*param.default_).find("later") == std::string::npos);
			}
		}
	});
	CHECK(defaults > 1800);
	MESSAGE(defaults << " defaults in " << functions << " functions");
}

// The conditions of Front.FactsOk (lean/Front/Ok.lean) on what the engine declares: `host…`,
// `object`, `core` and `global`. No Lean code establishes them.
TEST_CASE("the engine's classes, members and names are of the form that Lean takes for granted") {
	using F = wire::Question;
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

	std::map<wire::NameId, std::vector<wire::NameId>> declared_in;
	for (const F &question : engine.questions) {
		const F::HostMember *member = question.if_is<F::HostMember>();
		if (const wire::HostRef::Cls *in = member ? member->h.if_is<wire::HostRef::Cls>() : nullptr) {
			declared_in[in->c.if_is<wire::ClassRef::Engine>()->name].push_back(member->n);
		}
	}

	size_t classes = 0;
	size_t members = 0;
	size_t globals = 0;
	size_t lists = 0;
	size_t enums = 0;
	size_t builtins = 0;
	size_t operators = 0;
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
			CHECK((!found->create || engine.has(*found->create)));
			classes++;
		} else if (const F::HostNames *listed = question.if_is<F::HostNames>()) {
			const std::string name = engine.text(listed->c);
			CAPTURE(name);
			std::vector<wire::NameId> names = engine.ask(*listed);
			CHECK(std::adjacent_find(names.begin(), names.end(), [&](wire::NameId p_a, wire::NameId p_b) { return engine.text(p_a) >= engine.text(p_b); }) == names.end());
			std::vector<wire::NameId> &declared = declared_in[listed->c.if_is<wire::ClassRef::Engine>()->name];
			std::sort(names.begin(), names.end());
			std::sort(declared.begin(), declared.end());
			CHECK((names == declared));
			lists++;
		} else if (const F::HostEnum *numbered = question.if_is<F::HostEnum>()) {
			const std::string name = engine.text(numbered->n);
			CAPTURE(name);
			const std::optional<wire::HostEnum> found = engine.ask(*numbered);
			REQUIRE(found);
			CHECK_FALSE(found->cases.empty());
			CHECK(found->has_zero);
			enums++;
		} else if (const F::Builtin *value = question.if_is<F::Builtin>()) {
			const int type = int(value->b);
			CAPTURE(type);
			const wire::HostBuiltin found = engine.ask(*value);
			CHECK_FALSE(found.create.empty());
			for (const wire::HostFunc &create : found.create) {
				CHECK(engine.has(create));
				CHECK((create.result == wire::View{ wire::View::Builtin{ value->b } }));
			}
			CHECK((!found.index || engine.has(*found.index)));
			builtins++;
		} else if (const F::Operators *row_of = question.if_is<F::Operators>()) {
			const bool unary = row_of->unary;
			const int op = row_of->op;
			const int left = int(row_of->left);
			CAPTURE(unary);
			CAPTURE(op);
			CAPTURE(left);
			const auto rows = engine.ask(*row_of);
			// The check takes the first row that fits (lean/Front/Check/Operator.lean, ofHost and unaryOf).
			CHECK((unary ? rows.size() == 1 : !rows.empty()));
			for (auto row = rows.begin(); row != rows.end(); ++row) {
				CHECK(row->first.has_value() == !unary);
				CHECK((!row->first || engine.has(*row->first)));
				CHECK(engine.has(row->second));
				CHECK(std::none_of(rows.begin(), row, [&](const auto &p_other) { return p_other.first == row->first; }));
			}
			operators++;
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
		} else {
			FAIL_CHECK("no condition for the question " << question.v.index());
		}
	}
	CHECK(classes > 800);
	CHECK(lists == classes);
	CHECK(members > 10000);
	CHECK(globals > classes);
	CHECK(enums > 0);
	CHECK(builtins == size_t(B::PackedColorArray) + 1);
	CHECK(operators > builtins);
	MESSAGE(classes << " classes, " << members << " members, " << globals << " names outside of them, " << enums << " enums, " << builtins << " value types, " << operators << " operators");
}

TEST_CASE("the value types of the engine are made, indexed and combined as its API file says") {
	EngineFacts engine;
	const auto view = [](B p_type) { return wire::View{ wire::View::Builtin{ p_type } }; };
	const auto builtin = [&](B p_type) { return engine.ask(wire::Question::Builtin{ p_type }); };
	const auto result = [&](bool p_unary, uint8_t p_operator, B p_left, std::optional<wire::View> p_right) {
		for (const auto &[right, gives] : engine.ask(wire::Question::Operators{ p_unary, p_operator, p_left })) {
			if (right == p_right) {
				return std::optional<wire::View>(gives);
			}
		}
		return std::optional<wire::View>();
	};
	const std::vector<wire::HostFunc> made = builtin(B::Vector2).create;
	CHECK(std::any_of(made.begin(), made.end(), [&](const wire::HostFunc &p_create) {
		return p_create.params.size() == 2 && engine.text(p_create.params[0].name) == "x" && p_create.params[0].type == view(B::Float) && engine.text(p_create.params[1].name) == "y";
	}));
	CHECK((builtin(B::Vector2).index == view(B::Float)));
	CHECK((builtin(B::PackedByteArray).index == view(B::Int)));
	CHECK_FALSE(builtin(B::Int).index);
	CHECK(builtin(B::Color).single);
	CHECK_FALSE(builtin(B::Float).single);

	const auto mul = uint8_t(syntax::BinaryOp::Multiply);
	for (const auto right : { B::Int, B::Float, B::Vector2, B::Transform2D }) {
		CHECK((result(false, mul, B::Vector2, view(right)) == view(B::Vector2)));
	}
	CHECK(engine.ask(wire::Question::Operators{ false, uint8_t(syntax::BinaryOp::And), B::Vector2 }).empty());
	const auto add = uint8_t(syntax::BinaryOp::Add);
	CHECK((result(false, add, B::Int, view(B::Int)) == view(B::Int)));
	CHECK((result(false, add, B::Int, view(B::Float)) == view(B::Float)));
	CHECK_FALSE(result(false, add, B::Int, view(B::String)));
	CHECK((result(false, uint8_t(syntax::BinaryOp::Power), B::Int, view(B::Int)) == view(B::Int)));
	CHECK((result(true, uint8_t(syntax::UnaryOp::Negate), B::Vector2, std::nullopt) == view(B::Vector2)));
	CHECK((result(true, uint8_t(syntax::UnaryOp::Not), B::Int, std::nullopt) == view(B::Bool)));
	CHECK(engine.ask(wire::Question::Operators{ true, uint8_t(syntax::UnaryOp::BitNot), B::Float }).empty());
}

TEST_CASE("the methods of the engine that its API file does not tell in full") {
	EngineFacts engine;
	const auto number = [&](const char *p_name) { return engine.number(p_name); };
	const auto method = [&](const char *p_class, const char *p_name) {
		const auto found = engine.ask(wire::Question::HostMember{ { wire::HostRef::Cls{ { wire::ClassRef::Engine{ number(p_class) } } } }, number(p_name) });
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
	EngineFacts engine;
	const auto changes = [&](wire::Builtin p_type, const char *p_name) {
		const auto found = engine.ask(wire::Question::HostMember{ { wire::HostRef::Builtin{ p_type } }, engine.number(p_name) });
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

TEST_CASE("engine declarations, inherited members and defaults used by the scene examples") {
	using F = wire::Question;
	using M = wire::HostMember;
	using T = wire::View;
	EngineFacts engine;
	const auto id = [&](const char *name) { return engine.number(name); };
	const auto cls = [&](const char *name) { return wire::ClassRef{ wire::ClassRef::Engine{ id(name) } }; };
	const auto member = [&](const char *owner, const char *name) {
		return engine.ask(F::HostMember{ { wire::HostRef::Cls{ cls(owner) } }, id(name) });
	};
	const auto canvas = engine.ask(F::HostClass{ cls("CanvasItem") });
	REQUIRE(canvas);
	CHECK(canvas->base == cls("Node"));
	CHECK_FALSE(canvas->create);
	const auto button = engine.ask(F::HostClass{ cls("Button") });
	REQUIRE(button);
	CHECK(button->base == cls("BaseButton"));
	REQUIRE(button->create);
	CHECK(button->create->params.empty());
	CHECK((button->create->result == T{ T::Cls{ cls("Button"), {} } }));

	const auto pressed = member("Button", "pressed");
	REQUIRE(pressed);
	CHECK(pressed->first == cls("BaseButton"));
	REQUIRE(pressed->second.if_is<M::Signal>());
	const auto *signal = pressed->second.if_is<M::Signal>()->type.if_is<T::Signal>();
	REQUIRE(signal);
	CHECK(signal->params.empty());
	const auto text = member("Button", "text");
	REQUIRE(text);
	const T string{ T::Builtin{ B::String } };
	CHECK((text->second == M{ M::Prop{ string, string, wire::HostAccessor{ id("get_text"), {} }, wire::HostAccessor{ id("set_text"), { std::nullopt } }, std::nullopt } }));
	CHECK_FALSE(member("Control", "text"));

	const auto method = member("Button", "add_child");
	REQUIRE(method);
	CHECK(method->first == cls("Node"));
	const auto *add = method->second.if_is<M::Method>();
	REQUIRE(add);
	const wire::EnumRef mode{ wire::EnumRef::Engine{ id("Node"), id("InternalMode") } };
	const std::vector<wire::HostParam> params{
		{ id("node"), T{ T::Cls{ cls("Node"), {} } }, std::nullopt, std::nullopt },
		{ id("force_readable_name"), T{ T::Builtin{ B::Bool } }, V{ V::Bool{ false } }, std::nullopt },
		{ id("internal"), T{ T::Enum{ mode, {} } }, V{ V::Enum{ mode, 0 } }, std::nullopt },
	};
	CHECK((add->f.params == params));
	CHECK((add->f.result == T{ T::Void{} }));
	CHECK(add->f.hash == 3863233950u);

	const auto alignment = engine.ask(F::HostEnum{ id("BoxContainer"), id("AlignmentMode") });
	REQUIRE(alignment);
	CHECK((alignment->cases == std::vector<std::pair<wire::NameId, int64_t>>{ { id("ALIGNMENT_BEGIN"), 0 }, { id("ALIGNMENT_CENTER"), 1 }, { id("ALIGNMENT_END"), 2 } }));
	const auto begin = member("VBoxContainer", "ALIGNMENT_BEGIN");
	REQUIRE(begin);
	CHECK(begin->first == cls("BoxContainer"));
	const wire::EnumRef type{ wire::EnumRef::Engine{ id("BoxContainer"), id("AlignmentMode") } };
	CHECK((begin->second == M{ M::Const{ T{ T::Enum{ type, {} } }, V{ V::Int{ 0 } } } }));
	CHECK(engine.ask(F::HostNames{ cls("VBoxContainer") }).empty());
	const auto side = engine.ask(F::HostEnum{ std::nullopt, id("Side") });
	REQUIRE(side);
	CHECK((side->cases == std::vector<std::pair<wire::NameId, int64_t>>{ { id("SIDE_LEFT"), 0 }, { id("SIDE_TOP"), 1 }, { id("SIDE_RIGHT"), 2 }, { id("SIDE_BOTTOM"), 3 } }));
}

TEST_CASE("a foreign script inherits engine members, while its own members remain unknown") {
	if (!lean_front()) {
		return;
	}
	petrichor::compiler::project::Project project(lean_front());
	FileBytes files{
		{ "hero.gd", "class_name Hero extends Actor\n" },
		{ "tool.gd", "class_name Gear extends \"hero.gd\"\n" },
		{ "main.pet", "func pos(a: Gear) -> Vector2:\n\treturn a.position\nfunc label(a: Actor) -> String:\n\treturn a.title\n" },
	};
	for (const std::string base : { "Node2D", "Node3D" }) {
		CAPTURE(base);
		files["actor.gd"] = "class_name Actor extends " + base + "\nvar title: String\n";
		const auto analysis = project.analyze(snapshot_of(files, project.tables()), {}, front::Worker::Urgency::Awaited);
		finish(analysis.ticket);
		REQUIRE(analysis.found->scripts.size() == 1);
		const auto &reports = analysis.found->scripts.front().reports;
		REQUIRE(reports.size() == (base == "Node2D" ? 1 : 2));
		CHECK(reports.back().code == "no_member");
		CHECK(reports.back().excerpt == "title");
		CHECK(reports.back().text.rfind("[unsupported] ", 0) == 0);
		if (base == "Node3D") {
			CHECK(reports.front().code == "mismatch");
			CHECK(reports.front().excerpt == "a.position");
		}
	}
}

TEST_CASE("foreign scripts that extend each other are only objects, and one below them keeps its base") {
	if (!lean_front()) {
		return;
	}
	const auto answer = check_project({
			{ "one.gd", "class_name One extends \"two.gd\"\n" },
			{ "two.gd", "class_name Two extends \"one.gd\"\n" },
			{ "below.gd", "class_name Below extends One\n" },
			{ "plain.gd", "class_name Plain\n" },
			{ "main.pet", R"(func unknown(a: One) -> Variant:
	return a.unknown
func plain(b: Plain) -> RefCounted:
	return b
func up(c: One) -> Two:
	return c
func down(d: Two) -> One:
	return d
func above(e: Below) -> One:
	return e
func object(f: One) -> Object:
	return f
)" },
	});
	REQUIRE(answer->scripts.size() == 1);
	std::vector<std::string> found;
	for (const auto &report : answer->scripts.front().reports) {
		found.push_back(report.code + " " + report.excerpt);
	}
	CHECK(found == std::vector<std::string>{ "no_member unknown", "mismatch c", "mismatch d" });
	CHECK(answer->scripts.front().reports.front().text.rfind("[unsupported] ", 0) == 0);
}
