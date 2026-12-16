#pragma once

#ifdef DEBUG_ENABLED
#include <atomic>
#endif
#include <cstdint>
#include <functional>
#include <memory>
#include <optional>
#include <string>
#include <utility>
#include <vector>

namespace petrichor::compiler {

// Types the checker works with.
enum class TypeKind {
	Error, // Already reported; suppresses follow-up errors.
	Void,
	Task,
	Bool,
	Int,
	Float,
	String,
	Builtin, // Another built-in value type of the engine, named by `name`.
	Object, // An engine class named by `name`.
	Option, // T? of a value type or of a T? (spec §3.4), T being `args[0]`; objects carry `nullable` instead.
	Struct, // A struct (spec §3.6), named and declared as an interface is.
	Enum, // An enum without payloads (spec §3.7), named as a struct is, or as the engine names it; an int with `values`.
	// An enum with payloads (spec §3.7), named as a struct is; its variants in
	// `values`. Result[T, E] is one whose `args` hold T and E (§3.5).
	PayloadEnum,
	Function, // A function value (spec §3.11): `args` holds the return type, then the parameter types.
	Signal, // A signal of an object: `args` holds the types of its arguments.
	None, // The literal None where nothing says which T? it is.
	Variant,
	Unsupported, // An engine type this compiler cannot handle yet.
};

struct EnumValues;

struct Type {
	TypeKind kind = TypeKind::Error;
	// Builtin: the type, such as Vector3; Object: the class, or the name of a
	// class or interface of a script; Struct: its name, such as Combat.Hit;
	// Unsupported: the engine's name. A class, interface, struct or enum of a
	// script by bytecode::class_display_name(), followed for an interface,
	// struct or enum by a dot and its own name.
	std::string name;
	bool nullable = false; // Object: T? rather than T (spec §3.3).
	// Option: the value type inside; Array: the element type, if typed;
	// Dictionary: the key and value types, if typed; PackedScene: the type of
	// the scene's root, if known.
	std::vector<Type> args;
	// Object: a class or interface of this language, declared in this script
	// (its res:// path), and the engine class its objects have. Struct and the
	// enums: the script that declares it.
	std::string script;
	std::string base;
	bool is_interface = false;
	bool is_async = false;
	uint32_t optional_params = 0; // Function: how many of the last parameters a call may leave out (spec §3.11).
	std::shared_ptr<const EnumValues> values; // Enum and PayloadEnum; the name and the script say which enum it is.
	// Signal: the names of its parameters, which equality ignores; the struct
	// of its arguments: the names of its fields; an object of a script that
	// `name` calls otherwise, as an autoload names a class of another
	// language: the name errors give it (spec §8.4).
	std::vector<std::string> names;
#ifdef DEBUG_ENABLED
	struct Lifetime {
		static inline std::atomic<int64_t> live{ 0 };
		Lifetime() noexcept { live.fetch_add(1, std::memory_order_relaxed); }
		Lifetime(const Lifetime &) noexcept : Lifetime() {}
		Lifetime &operator=(const Lifetime &) = default;
		~Lifetime() { live.fetch_sub(1, std::memory_order_relaxed); }
	} lifetime;
#endif
	static Type task(const Type &p_result) { return Type{ TypeKind::Task, std::string(), false, { p_result } }; }

	static Type of(TypeKind p_kind) { return Type{ p_kind }; }
	static Type builtin(const std::string &p_name) { return Type{ TypeKind::Builtin, p_name }; }
	static Type object(const std::string &p_class, bool p_nullable = false) { return Type{ TypeKind::Object, p_class, p_nullable }; }
	static Type option(const Type &p_inner) { return Type{ TypeKind::Option, std::string(), false, { p_inner } }; }
	static Type array(const Type &p_element) { return Type{ TypeKind::Builtin, "Array", false, { p_element } }; }
	static Type dictionary(const Type &p_key, const Type &p_value) { return Type{ TypeKind::Builtin, "Dictionary", false, { p_key, p_value } }; }
	// PackedScene[T], a scene whose root is a T (spec §7.4).
	static Type scene(const Type &p_root) { return Type{ TypeKind::Object, "PackedScene", false, { p_root } }; }
	static Type function(const Type &p_return, const std::vector<Type> &p_params) {
		Type type{ TypeKind::Function, std::string(), false, { p_return } };
		type.args.insert(type.args.end(), p_params.begin(), p_params.end());
		return type;
	}
	static Type signal(const std::vector<Type> &p_params, const std::vector<std::string> &p_names) {
		Type type{ TypeKind::Signal, std::string(), false, p_params };
		type.names = p_names;
		return type;
	}
	// What awaiting a signal with several parameters gives (spec §9.6): a
	// struct that the language declares, with a field for each parameter,
	// named "await Signal(a: int, b: String)" after them.
	static Type arguments(const Type &p_signal);
	// A class of this language (spec §11.1): its name, its script and the
	// engine class it extends.
	static Type script_class(const std::string &p_name, const std::string &p_script, const std::string &p_base) {
		Type type = object(p_name);
		type.script = p_script;
		type.base = p_base;
		return type;
	}
	// An interface (spec §3.9), named as written, such as Combat.Damageable.
	static Type interface(const std::string &p_name, const std::string &p_script) {
		Type type = script_class(p_name, p_script, "Object");
		type.is_interface = true;
		return type;
	}
	static Type structure(const std::string &p_name, const std::string &p_script) {
		Type type{ TypeKind::Struct, p_name };
		type.script = p_script;
		return type;
	}
	// The struct that try_from() gives in Err (spec §5.3), which the language
	// declares; a struct of a script has a dot in its name.
	static Type conversion_error() { return structure("ConversionError", std::string()); }
	// An enum of a script of this language, named as a struct, or of the engine
	// without a script.
	static Type enumeration(const std::string &p_name, const std::string &p_script, std::shared_ptr<const EnumValues> p_values, TypeKind p_kind = TypeKind::Enum) {
		Type type{ p_kind, p_name };
		type.script = p_script;
		type.values = std::move(p_values);
		return type;
	}
	// Result[T, E], whose variants are Ok(value: T) and Err(error: E) (spec
	// §3.5, §10.1).
	static Type result(const Type &p_value, const Type &p_error);
	// How a task ended, which t.settled() gives (spec §9.2): Settled[T], whose
	// variants are Finished(value: T), without a field for void, and
	// Cancelled(reason: CancelReason).
	static Type settled(const Type &p_value);
	static Type cancel_reason();

	bool operator==(const Type &p_other) const {
		return kind == p_other.kind && name == p_other.name && nullable == p_other.nullable && args == p_other.args && script == p_other.script && is_interface == p_other.is_interface && is_async == p_other.is_async && optional_params == p_other.optional_params;
	}
	bool operator!=(const Type &p_other) const { return !(*this == p_other); }

	bool is_error() const { return kind == TypeKind::Error; }
	bool is_numeric() const { return kind == TypeKind::Int || kind == TypeKind::Float; }
	// Bool, int, float and String have instructions of their own; the other
	// value types go through the engine's functions for each type.
	bool is_primitive() const { return kind == TypeKind::Bool || is_numeric() || kind == TypeKind::String; }
	bool is_storable() const { return kind != TypeKind::Error && kind != TypeKind::Void && kind != TypeKind::Unsupported; }
	// Of the language's generic enums, which no script declares.
	bool is_result() const { return kind == TypeKind::PayloadEnum && args.size() == 2 && name == "Result"; }
	bool is_settled() const { return kind == TypeKind::PayloadEnum && args.size() == 1 && name == "Settled"; }
	bool is_script_payload_enum() const { return kind == TypeKind::PayloadEnum && args.empty(); }
	bool is_arguments() const;
	// May be None: T? of an object or of a value type.
	bool is_optional() const { return kind == TypeKind::Option || ((kind == TypeKind::Object || kind == TypeKind::Task) && nullable); }
	// T?? or Variant?, whose None and the None or null inside are one null in
	// the engine and in GDScript (spec §3.4, §10.1).
	bool is_two_level() const { return kind == TypeKind::Option && (args[0].is_optional() || args[0].kind == TypeKind::Variant); }
	// The type inside T?, which unwrap() gives.
	Type unwrapped() const;
	// Object: the engine class its objects have.
	const std::string &engine_class() const { return script.empty() ? name : base; }
	// The name of the type in the engine's built-in table: "int", "Vector3"…;
	// empty for objects, options and Variant.
	std::string builtin_name() const;
	// An interface's or a struct's name in its script: Damageable of Combat.Damageable.
	std::string interface_name() const { return name.substr(name.find_last_of('.') + 1); }
	// As written, a type of a script by its name, as hover and completion show it.
	std::string to_string() const;
	// As errors write it (spec §8.4): a type of a script by error_name().
	std::string error_text() const;
	// The name errors give a class, interface, struct or enum of a script
	// (spec §8.4): by the class_name of its file or else by the file's path
	// (bytecode::error_name()); `name` for another type.
	std::string error_name() const;
};

struct EnumValues {
	std::vector<std::pair<std::string, int64_t>> list;
	bool is_engine = false; // An enum of the engine, named as it names it.

	bool has(int64_t p_value) const {
		for (const auto &[name, value] : list) {
			if (value == p_value) {
				return true;
			}
		}
		return false;
	}
};

// What a function takes and gives (spec §3.11, §4.6): the types of its
// parameters, how many of the last ones a call may leave out, what it takes
// each argument after them as when it has a rest parameter, its result and
// whether it is async.
struct Signature {
	std::vector<Type> params;
	size_t optional = 0;
	std::optional<Type> rest;
	Type result = Type::of(TypeKind::Void);
	bool is_async = false;

	static Signature of(const Type &p_function);
	Type type() const; // As a function type, which has no rest parameter.
	size_t required() const { return params.size() - optional; }
	bool takes(size_t p_count) const { return p_count >= required() && (rest || p_count <= params.size()); }
	std::optional<Type> argument(size_t p_index) const { return p_index < params.size() ? std::optional<Type>(params[p_index]) : rest; }
	bool operator==(const Signature &p_other) const { return params == p_other.params && optional == p_other.optional && rest == p_other.rest && result == p_other.result && is_async == p_other.is_async; }
};

// How a function of `p_from` fails to stand where one of `p_to` is expected
// (spec §3.14, §4.6). It must take every count of arguments that `p_to`
// takes, and each argument as `p_assignable(argument, parameter)` says;
// where results count, give what `p_to` gives and be async as it is.
struct Misfit {
	bool counts = false;
	std::vector<size_t> arguments; // Each it does not take, by its index.
	bool result = false;
	bool async = false;

	bool takes_arguments() const { return !counts && arguments.empty(); }
	bool fits() const { return takes_arguments() && !result && !async; }
};

Misfit misfit(const Signature &p_from, const Signature &p_to, const std::function<bool(const Type &, const Type &)> &p_assignable);

// A type named as godot-cpp's extension API names it: "float", "Vector3",
// "Variant", "enum::Vector3.Axis", a class… Objects the engine returns are
// nullable until audited (spec §10.2), so `p_object_nullable` says how to read
// a class name.
Type api_type(const std::string &p_name, bool p_object_nullable);

// An enum of the engine (spec §3.7), such as Node.ProcessMode or Key, with its values.
Type engine_enum(const std::string &p_name, std::vector<std::pair<std::string, int64_t>> p_values);
// One of the engine's global enums or an enum of a built-in type, such as
// MouseButton or Vector3.Axis; nullopt for any other name and for a bitfield,
// which stays int.
std::optional<Type> builtin_enum(const std::string &p_name);

// How classes relate: engine classes as ClassDB says, classes of this
// language as their declarations say.
class ClassRelation {
public:
	virtual ~ClassRelation() = default;
	// Whether every object of class `p_from` is a `p_to`; nullability aside.
	virtual bool is_a(const Type &p_from, const Type &p_to) const = 0;
	virtual std::vector<Type> fields(const Type &) const { return {}; }
};

// The T?? or Variant? that a value of the type loses as the engine sees it
// (spec §10.1): its None and the null inside are both null there. Encoding
// copies the containers in a struct or an enum with payloads, and the
// container itself when `p_copied`, as `Array(hits)` does; others pass as
// they are, their elements in boxes.
std::optional<Type> lost_in_encoding(const Type &p_type, const ClassRelation &p_classes, bool p_copied = false);

// How a value of one type becomes one of another where it is expected (spec
// §3.14), which the checker allows and lowering does.
enum class Conversion {
	None, // It cannot.
	Same, // As it is, such as an object to a base class or an enum to int.
	IntToFloat,
	// By the engine's constructor that takes the value: String to and from
	// StringName and NodePath (§10.7), integer vectors to float ones.
	Construct,
	Wrap, // A T into T?, as Some of it converted to the T (§3.4).
	Nothing, // The None literal, as None of a T? or null of a Variant.
	ToVariant,
};

Conversion conversion(const Type &p_from, const Type &p_to, const ClassRelation &p_classes);

// Whether a value of type `p_from` can be stored where `p_to` is expected.
bool is_assignable(const Type &p_from, const Type &p_to, const ClassRelation &p_classes);

// Values that refer to shared engine storage: changing one through a method
// changes it for everyone who holds it, so it is not written back (spec
// §3.8), but for a packed array a property may hand out as a copy.
bool is_shared(const Type &p_type);
bool is_packed(const Type &p_type);

// The elements of a value that can be indexed and iterated (spec §3.8, §5.7);
// Variant for an untyped Array.
std::optional<Type> element_of(const Type &p_type);
// What indexing a value of a fixed size gives, as the engine indexes it: a
// float of a Vector3, a Vector3 of a Basis. It is not iterated (spec §5.7).
std::optional<Type> part_of(const Type &p_type);

// The key and value types of a Dictionary (spec §3.8); Variant for an untyped
// one.
std::optional<std::pair<Type, Type>> entries_of(const Type &p_type);

// An Array[T] or a Dictionary[K, V], which is made empty and typed.
bool is_typed_container(const Type &p_type);

// A String or StringName, which compare alike and whose `%` formats a value of
// any type (spec §5.1); with NodePath, the text types (spec §10.7).
bool is_string_like(const Type &p_type);
bool is_text(const Type &p_type);

// The structs and enums with payloads whose values a value of the type
// holds in its slot: T holds a T, as T? and Settled[T] do, and
// Result[T, E] holds both; a container holds a reference.
std::vector<Type> held_types(const Type &p_type);

// Whether a container keeps values of the type boxed: a
// struct, an enum with payloads, a T? of a value type, a function value, a
// Task, or a container that keeps its elements or keys boxed, which then
// enters a Variant only through `Array(hits)` or `Dictionary(d)` (spec §3.8).
bool is_boxed(const Type &p_type);

// T? of a type: nullable for an object, an Option otherwise, as of T? (spec
// §3.4).
Type optional_of(const Type &p_type);

} // namespace petrichor::compiler
