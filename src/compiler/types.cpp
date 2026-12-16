#include "compiler/types.h"

#include "bytecode/module.h"
#include "compiler/builtin_api.h"

#include <algorithm>
#include <utility>

namespace petrichor::compiler {

std::string Type::builtin_name() const {
	switch (kind) {
		case TypeKind::Bool:
			return "bool";
		case TypeKind::Int:
			return "int";
		case TypeKind::Float:
			return "float";
		case TypeKind::String:
			return "String";
		case TypeKind::Builtin:
			return name;
		// Their methods are the engine's, such as bind() and connect().
		case TypeKind::Function:
			return "Callable";
		case TypeKind::Signal:
			return "Signal";
		default:
			return std::string();
	}
}

// The type as written (spec §2.4), each class, interface, struct and enum of a
// script by its name or, for `p_error`, as errors name it.
static std::string text(const Type &p_type, bool p_error);

// `func(int, Node = ...) -> bool`, as written (spec §2.4, §3.11); `func(int)`
// returns void.
static std::string signature(const std::vector<Type> &p_params, size_t p_first, size_t p_optional, bool p_error) {
	std::string written = "(";
	for (size_t i = p_first; i < p_params.size(); i++) {
		written += (i > p_first ? ", " : "") + text(p_params[i], p_error) + (i + p_optional >= p_params.size() ? " = ..." : "");
	}
	return written + ")";
}

// What awaiting a signal with these parameters gives (spec §9.6): the struct
// "await Signal(a: int, b: String)".
static std::string arguments_name(const std::vector<Type> &p_params, const std::vector<std::string> &p_names, bool p_error) {
	std::string fields;
	for (size_t i = 0; i < p_params.size(); i++) {
		fields += (i > 0 ? ", " : "") + p_names[i] + ": " + text(p_params[i], p_error);
	}
	return std::string(bytecode::ARGUMENTS_NAME) + "(" + fields + ")";
}

static std::string text(const Type &p_type, bool p_error) {
	const std::vector<Type> &args = p_type.args;
	const std::string name = p_error ? p_type.error_name() : p_type.name;
	switch (p_type.kind) {
		case TypeKind::Error:
			return "<error>";
		case TypeKind::Void:
			return "void";
		case TypeKind::Variant:
			return "Variant";
		case TypeKind::None:
			return "None";
		case TypeKind::Object: {
			// PackedScene[T] carries the type of the scene's root (spec §7.4).
			const std::string written = args.empty() ? name : name + "[" + text(args[0], p_error) + "]";
			return p_type.nullable ? written + "?" : written;
		}
		case TypeKind::Option:
			if (!args.empty() && args[0].kind == TypeKind::Function) {
				return "(" + text(args[0], p_error) + ")?"; // As written (spec §2.4).
			}
			return (args.empty() ? std::string("<error>") : text(args[0], p_error)) + "?";
		case TypeKind::Task:
			return "Task[" + text(args[0], p_error) + "]" + (p_type.nullable ? "?" : "");
		case TypeKind::Function:
			return std::string(p_type.is_async ? "async func" : "func") + signature(args, 1, p_type.optional_params, p_error) + (args.empty() || args[0].kind == TypeKind::Void ? std::string() : " -> " + text(args[0], p_error));
		case TypeKind::Signal:
			return "Signal" + signature(args, 0, 0, p_error);
		case TypeKind::Builtin:
		case TypeKind::PayloadEnum:
			if (!args.empty()) {
				std::string written = name + "[";
				for (size_t i = 0; i < args.size(); i++) {
					written += (i > 0 ? ", " : "") + text(args[i], p_error);
				}
				return written + "]";
			}
			return name;
		case TypeKind::Struct:
			return p_error && p_type.is_arguments() ? arguments_name(args, p_type.names, true) : name;
		case TypeKind::Unsupported:
		case TypeKind::Enum:
			return name;
		default:
			return p_type.builtin_name();
	}
}

std::string Type::to_string() const {
	return text(*this, false);
}

std::string Type::error_text() const {
	return text(*this, true);
}

// From `name`, which begins with the class_name of the file or else with the
// file's name, which unlike a class_name has a dot, before as many names as
// the path has inside the file.
std::string Type::error_name() const {
	if (kind == TypeKind::Object && !names.empty()) {
		return names[0];
	}
	if (script.empty()) {
		return name;
	}
	const bool member = kind != TypeKind::Object || is_interface;
	const std::string path = script + (member ? "::" + interface_name() : std::string());
	size_t head = name.size();
	for (size_t at = path.find("::"); at != std::string::npos; at = path.find("::", at + 2)) {
		head = head == 0 ? std::string::npos : name.rfind('.', head - 1);
		if (head == std::string::npos) {
			return name;
		}
	}
	const std::string first = name.substr(0, head);
	const std::string file = path.substr(0, path.find("::"));
	return bytecode::error_name(first == file.substr(file.find_last_of('/') + 1) ? std::string() : first, path);
}

Type Type::result(const Type &p_value, const Type &p_error) {
	static const std::shared_ptr<const EnumValues> values = std::make_shared<EnumValues>(EnumValues{ { { "Ok", 0 }, { "Err", 1 } } });
	Type type = enumeration("Result", std::string(), values, TypeKind::PayloadEnum);
	type.args = { p_value, p_error };
	return type;
}

Type Type::settled(const Type &p_value) {
	static const std::shared_ptr<const EnumValues> values = std::make_shared<EnumValues>(EnumValues{ { { "Finished", 0 }, { "Cancelled", 1 } } });
	Type type = enumeration("Settled", std::string(), values, TypeKind::PayloadEnum);
	type.args = { p_value };
	return type;
}

Type Type::arguments(const Type &p_signal) {
	Type type = structure(arguments_name(p_signal.args, p_signal.names, false), std::string());
	type.args = p_signal.args;
	type.names = p_signal.names;
	return type;
}

bool Type::is_arguments() const {
	return kind == TypeKind::Struct && name.rfind(bytecode::ARGUMENTS_NAME, 0) == 0;
}

Type Type::cancel_reason() {
	static const std::shared_ptr<const EnumValues> values = [] {
		auto list = std::make_shared<EnumValues>();
		list->list = { { "REQUESTED", 0 }, { "OWNER_FREED", 1 }, { "AWAITED_FREED", 2 } };
		return list;
	}();
	return enumeration("CancelReason", std::string(), values);
}

Type Type::unwrapped() const {
	if (kind == TypeKind::Option) {
		return args.empty() ? of(TypeKind::Error) : args[0];
	}
	Type result = *this;
	result.nullable = false;
	return result;
}

Signature Signature::of(const Type &p_function) {
	Signature out;
	out.params.assign(p_function.args.begin() + 1, p_function.args.end());
	out.optional = p_function.optional_params;
	out.result = p_function.args[0];
	out.is_async = p_function.is_async;
	return out;
}

Type Signature::type() const {
	Type type = Type::function(result, params);
	type.optional_params = uint32_t(optional);
	type.is_async = is_async;
	return type;
}

Misfit misfit(const Signature &p_from, const Signature &p_to, const std::function<bool(const Type &, const Type &)> &p_assignable) {
	Misfit out;
	out.counts = p_from.required() > p_to.required() || (!p_from.rest && (p_to.rest || p_from.params.size() < p_to.params.size()));
	// Each argument `p_to` takes, those of its rest parameter too where `p_from`
	// takes them one by one, and then the rest.
	const size_t fixed = p_to.rest ? std::max(p_to.params.size(), p_from.params.size()) : p_to.params.size();
	for (size_t i = 0; i <= fixed; i++) {
		const std::optional<Type> given = i < fixed ? p_to.argument(i) : p_to.rest;
		const std::optional<Type> taken = p_from.argument(i);
		if (given && taken && !p_assignable(*given, *taken)) {
			out.arguments.push_back(i);
		}
	}
	const bool known = !p_from.result.is_error() && !p_to.result.is_error();
	out.result = known && (p_to.result.kind == TypeKind::Void ? p_from.result.kind != TypeKind::Void : !p_assignable(p_from.result, p_to.result));
	out.async = p_from.is_async != p_to.is_async;
	return out;
}

Type api_type(const std::string &p_name, bool p_object_nullable) {
	if (p_name.empty() || p_name == "void" || p_name == "Nil") {
		return Type::of(TypeKind::Void);
	}
	if (p_name == "bool") {
		return Type::of(TypeKind::Bool);
	}
	if (p_name.rfind("enum::", 0) == 0) {
		if (const std::optional<Type> found = builtin_enum(p_name.substr(6))) {
			return *found;
		}
	}
	if (p_name == "int" || p_name.rfind("enum::", 0) == 0 || p_name.rfind("bitfield::", 0) == 0) {
		return Type::of(TypeKind::Int);
	}
	if (p_name == "float") {
		return Type::of(TypeKind::Float);
	}
	if (p_name == "String") {
		return Type::of(TypeKind::String);
	}
	if (p_name == "Variant") {
		return Type::of(TypeKind::Variant);
	}
	if (p_name.rfind("typedarray::", 0) == 0) {
		// The engine's typed array, whose elements are checked as they are read
		// (spec §3.8); hint forms such as "24/17:Mesh" stay untyped for now.
		const std::string element = p_name.substr(12);
		Type array = Type::builtin("Array");
		if (element.find_first_of(":/") == std::string::npos) {
			array.args.push_back(api_type(element, false));
		}
		return array;
	}
	if (p_name.rfind("typeddictionary::", 0) == 0) {
		// "K;V", as GDScript's hint names them too
		// (modules/gdscript/gdscript_parser.cpp:5438-5446; ed1daf0).
		const std::string entries = p_name.substr(17);
		const size_t split = entries.find(';');
		Type dictionary = Type::builtin("Dictionary");
		if (split != std::string::npos && entries.find_first_of(":/") == std::string::npos) {
			dictionary.args = { api_type(entries.substr(0, split), false), api_type(entries.substr(split + 1), false) };
		}
		return dictionary;
	}
	if (builtin::find_class(p_name)) {
		return Type::builtin(p_name);
	}
	if (p_name.find("::") != std::string::npos || p_name.find('*') != std::string::npos) {
		return Type{ TypeKind::Unsupported, p_name, false };
	}
	return Type::object(p_name, p_object_nullable);
}

Type engine_enum(const std::string &p_name, std::vector<std::pair<std::string, int64_t>> p_values) {
	auto values = std::make_shared<EnumValues>();
	values->list = std::move(p_values);
	values->is_engine = true;
	return Type::enumeration(p_name, std::string(), values);
}

std::optional<Type> builtin_enum(const std::string &p_name) {
	const builtin::Enum *found = builtin::find_enum(p_name);
	if (!found || found->is_bitfield) {
		return std::nullopt;
	}
	std::vector<std::pair<std::string, int64_t>> values;
	for (uint32_t i = 0; i < found->value_count; i++) {
		values.push_back({ found->values[i].name, found->values[i].value });
	}
	return engine_enum(p_name, std::move(values));
}

bool is_text(const Type &p_type) {
	return is_string_like(p_type) || (p_type.kind == TypeKind::Builtin && p_type.name == "NodePath");
}

Conversion conversion(const Type &p_from, const Type &p_to, const ClassRelation &p_classes) {
	using C = Conversion;
	const auto allowed = [](bool p_allowed) { return p_allowed ? C::Same : C::None; };
	if (p_from.is_error() || p_to.is_error() || p_from == p_to) {
		return C::Same;
	}
	if (p_from.kind == TypeKind::Task && p_to.kind == TypeKind::Task) {
		return allowed(p_from.args == p_to.args && (!p_from.nullable || p_to.nullable));
	}
	if (p_from.kind == TypeKind::None) {
		return p_to.is_optional() || p_to.kind == TypeKind::Variant ? C::Nothing : C::None;
	}
	// An enum's value is an int, but an int is one of its values only explicitly (spec §3.7).
	if ((p_from.kind == TypeKind::Int || p_from.kind == TypeKind::Enum) && p_to.kind == TypeKind::Float) {
		return C::IntToFloat;
	}
	if (p_from.kind == TypeKind::Enum && p_to.kind == TypeKind::Int) {
		return C::Same;
	}
	// Converted where needed, as in GDScript (spec §10.7).
	if (is_text(p_from) && is_text(p_to) && (p_from.kind == TypeKind::String || p_to.kind == TypeKind::String)) {
		return C::Construct;
	}
	// The integer vectors and Rect2i widen to their float counterparts (spec §3.14).
	if (p_from.kind == TypeKind::Builtin && p_to.kind == TypeKind::Builtin && p_from.name == p_to.name + "i" && (p_to.name == "Vector2" || p_to.name == "Vector3" || p_to.name == "Vector4" || p_to.name == "Rect2")) {
		return C::Construct;
	}
	if (p_from.kind == TypeKind::Object && p_to.kind == TypeKind::Object) {
		// PackedScene[T] is covariant in T, and a scene of unknown root is
		// not one (spec §3.14, §7.4).
		const bool scene = p_to.args.empty() || (!p_from.args.empty() && p_classes.is_a(p_from.args[0], p_to.args[0]));
		return allowed(scene && (p_to.nullable || !p_from.nullable) && p_classes.is_a(p_from, p_to));
	}
	if (p_to.kind == TypeKind::Option) {
		// A T is wrapped implicitly, as many times as T?? takes; the T inside a
		// T? does not convert (spec §3.14).
		const C inner = conversion(p_from, p_to.args[0], p_classes);
		return inner == C::None || (p_from.kind == TypeKind::Option && inner != C::Same && inner != C::Wrap) ? C::None : C::Wrap;
	}
	if (p_from.kind == TypeKind::Function && p_to.kind == TypeKind::Function) {
		return allowed(misfit(Signature::of(p_from), Signature::of(p_to), [&](const Type &p_a, const Type &p_b) { return is_assignable(p_a, p_b, p_classes); }).fits());
	}
	// The engine takes them as its Callable and Signal. A function value's
	// Callable is called as a pub function is (spec §10.1).
	const bool called_encoded = p_from.kind == TypeKind::Function && std::any_of(p_from.args.begin(), p_from.args.end(), [&](const Type &p_part) { return lost_in_encoding(p_part, p_classes).has_value(); });
	if ((p_from.kind == TypeKind::Function || p_from.kind == TypeKind::Signal) && p_to.kind == TypeKind::Builtin && p_to.name == p_from.builtin_name()) {
		return allowed(!called_encoded);
	}
	// A typed container is the same container through an untyped view (spec
	// §3.14), unless it keeps boxes, which leave only as an encoded copy.
	if (is_typed_container(p_from) && !is_boxed(p_from) && p_to.kind == TypeKind::Builtin && p_to.args.empty() && p_to.name == p_from.name) {
		return C::Same;
	}
	return p_to.kind == TypeKind::Variant && p_from.is_storable() && !(is_typed_container(p_from) && is_boxed(p_from)) && !lost_in_encoding(p_from, p_classes) && !called_encoded ? C::ToVariant : C::None;
}

static std::optional<Type> lost_in_encoding(const Type &p_type, const ClassRelation &p_classes, bool p_copied, std::vector<Type> &r_seen) {
	if (p_type.is_two_level()) {
		return p_type;
	}
	std::vector<Type> parts;
	if (p_type.kind == TypeKind::Option || (p_copied && is_typed_container(p_type))) {
		parts = p_type.args;
	} else if (p_type.kind == TypeKind::Struct || p_type.kind == TypeKind::PayloadEnum) {
		// A struct may hold itself through a container (spec §3.6).
		if (std::find(r_seen.begin(), r_seen.end(), p_type) != r_seen.end()) {
			return std::nullopt;
		}
		r_seen.push_back(p_type);
		p_copied = true;
		parts = p_type.is_result() || p_type.is_settled() ? p_type.args : p_classes.fields(p_type);
	}
	for (const Type &part : parts) {
		if (std::optional<Type> lost = lost_in_encoding(part, p_classes, p_copied, r_seen)) {
			return lost;
		}
	}
	return std::nullopt;
}

std::optional<Type> lost_in_encoding(const Type &p_type, const ClassRelation &p_classes, bool p_copied) {
	std::vector<Type> seen;
	return lost_in_encoding(p_type, p_classes, p_copied, seen);
}

bool is_assignable(const Type &p_from, const Type &p_to, const ClassRelation &p_classes) {
	return conversion(p_from, p_to, p_classes) != Conversion::None;
}

bool is_shared(const Type &p_type) {
	// A Signal names an object's signal; connecting changes the object.
	return (p_type.kind == TypeKind::Builtin && (p_type.name == "Array" || p_type.name == "Dictionary")) || is_packed(p_type) || p_type.kind == TypeKind::Signal;
}

bool is_packed(const Type &p_type) {
	return p_type.kind == TypeKind::Builtin && p_type.name.rfind("Packed", 0) == 0;
}

// The type of what a slot of the value type holds; nullopt for Void.
static std::optional<Type> slot_type(bytecode::ValueType p_type) {
	switch (p_type) {
		case bytecode::ValueType::Void:
			return std::nullopt;
		case bytecode::ValueType::Int:
			return Type::of(TypeKind::Int);
		case bytecode::ValueType::Float:
			return Type::of(TypeKind::Float);
		case bytecode::ValueType::String:
			return Type::of(TypeKind::String);
		default:
			return Type::builtin(bytecode::value_type_name(p_type));
	}
}

std::optional<Type> element_of(const Type &p_type) {
	if (p_type.kind != TypeKind::Builtin) {
		return std::nullopt;
	}
	if (p_type.name == "Array") {
		return p_type.args.empty() ? Type::of(TypeKind::Variant) : p_type.args[0];
	}
	return slot_type(bytecode::packed_element(bytecode::value_type_from_name(p_type.name)));
}

std::optional<Type> part_of(const Type &p_type) {
	return p_type.kind == TypeKind::Builtin ? slot_type(bytecode::fixed_element(bytecode::value_type_from_name(p_type.name))) : std::nullopt;
}

std::optional<std::pair<Type, Type>> entries_of(const Type &p_type) {
	if (p_type.kind != TypeKind::Builtin || p_type.name != "Dictionary") {
		return std::nullopt;
	}
	if (p_type.args.size() != 2) {
		return std::make_pair(Type::of(TypeKind::Variant), Type::of(TypeKind::Variant));
	}
	return std::make_pair(p_type.args[0], p_type.args[1]);
}

bool is_typed_container(const Type &p_type) {
	return p_type.kind == TypeKind::Builtin && (p_type.name == "Array" || p_type.name == "Dictionary") && !p_type.args.empty();
}

bool is_string_like(const Type &p_type) {
	return p_type.kind == TypeKind::String || (p_type.kind == TypeKind::Builtin && p_type.name == "StringName");
}

std::vector<Type> held_types(const Type &p_type) {
	if (p_type.kind == TypeKind::Option || p_type.is_result() || p_type.is_settled()) {
		std::vector<Type> held;
		for (const Type &arg : p_type.args) {
			const std::vector<Type> inner = held_types(arg);
			held.insert(held.end(), inner.begin(), inner.end());
		}
		return held;
	}
	return p_type.kind == TypeKind::Struct || p_type.kind == TypeKind::PayloadEnum ? std::vector<Type>{ p_type } : std::vector<Type>();
}

bool is_boxed(const Type &p_type) {
	switch (p_type.kind) {
		case TypeKind::Option:
		case TypeKind::Struct:
		case TypeKind::PayloadEnum:
		case TypeKind::Function:
		case TypeKind::Task:
			return true;
		default:
			break;
	}
	return is_typed_container(p_type) && std::any_of(p_type.args.begin(), p_type.args.end(), is_boxed);
}

Type optional_of(const Type &p_type) {
	if ((p_type.kind == TypeKind::Object || p_type.kind == TypeKind::Task) && !p_type.nullable) {
		Type type = p_type;
		type.nullable = true;
		return type;
	}
	return Type::option(p_type);
}

} // namespace petrichor::compiler
