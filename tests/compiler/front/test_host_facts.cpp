#include "compiler/engine/written_value.h"
#include "doctest.h"
#include "front/project_files.h"

#include <cstdio>
#include <cstring>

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
	ProjectFiles project(FileBytes{}, nullptr);
	int defaults = 0;
	for (const Answered &answered : project.transcript().facts) {
		const wire::Fact::HostMember *of = std::get<wire::Fact>(answered.question).if_is<wire::Fact::HostMember>();
		wire::Fact::HostMember::Answer member;
		if (!of || !wire::decode(answered.answer, member) || !member) {
			continue;
		}
		if (const wire::HostMember::Method *method = member->second.if_is<wire::HostMember::Method>()) {
			for (const wire::HostParam &param : method->f.params) {
				if (param.default_) {
					defaults++;
					const std::string name(project.tables().names.text(project.tables().names.at(of->n)));
					CAPTURE(name);
					CHECK(shown(*param.default_).find("later") == std::string::npos);
				}
			}
		}
	}
	CHECK(defaults > 1800);
	MESSAGE(defaults << " defaults");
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
