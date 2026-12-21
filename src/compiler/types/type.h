#pragma once

// Interned types (target architecture §2 "驻留", §14). Every type of spec §3
// is a TypeId: equal types have equal ids, so comparing types is comparing
// two integers, and one class has one type whatever route reached it
// (decision 2.6). Types are structure only: what a class, struct or enum
// declares is in its declaration (S4), found through its DeclId.

#include "compiler/base/decl_id.h"
#include "compiler/base/diagnostic.h"
#include "compiler/base/fingerprint.h"
#include "compiler/base/interner.h"

#include <cstdint>
#include <memory>
#include <optional>
#include <string>
#include <type_traits>
#include <utility>
#include <vector>

namespace petrichor::compiler::types {

// A type. Only a TypeTable makes one, and there is no "no type" value: where
// a type may be absent, the holder says so with std::optional<TypeId>, so a
// resolved result cannot carry an unresolved type (§14: ResolvedMember::type
// is a TypeId, not a nullable pointer). Ids order nothing that is shown or
// stored; fingerprint() does.
class TypeId {
public:
	uint32_t index() const { return index_; }
	bool operator==(TypeId p_other) const { return index_ == p_other.index_; }
	bool operator!=(TypeId p_other) const { return index_ != p_other.index_; }
	// Within one process only.
	bool operator<(TypeId p_other) const { return index_ < p_other.index_; }

private:
	friend class TypeTable;
	explicit TypeId(uint32_t p_index) :
			index_(p_index) {}
	uint32_t index_;
};

struct TypeIdHash {
	size_t operator()(TypeId p_type) const { return p_type.index(); }
};

// The engine's value types, numbered as the engine's Variant::Type
// (thirdparty/godot-cpp/gdextension/gdextension_interface.json:39-195),
// without NIL, OBJECT and VARIANT_MAX: NIL is no type of this language
// (spec §3.13), objects are classes, and Variant is its own kind. The
// numbering is the engine's so that the adapter and the bytecode agree on it.
enum class BuiltinType : uint8_t {
	Bool = 1,
	Int,
	Float,
	String,
	Vector2,
	Vector2i,
	Rect2,
	Rect2i,
	Vector3,
	Vector3i,
	Transform2D,
	Vector4,
	Vector4i,
	Plane,
	Quaternion,
	AABB,
	Basis,
	Transform3D,
	Projection,
	Color,
	StringName,
	NodePath,
	RID,
	// 24 is OBJECT.
	Callable = 25, // untyped; function values have Function types
	Signal, // untyped; signals of a known signature have Signal types
	Dictionary, // untyped; typed ones are Dictionary types
	Array, // untyped; typed ones are Array types
	PackedByteArray,
	PackedInt32Array,
	PackedInt64Array,
	PackedFloat32Array,
	PackedFloat64Array,
	PackedStringArray,
	PackedVector2Array,
	PackedVector3Array,
	PackedColorArray,
	PackedVector4Array,
};

const char *builtin_name(BuiltinType p_type); // as written in source: "int", "Vector2", "PackedByteArray"

enum class TypeKind : uint8_t {
	// Leaves.
	Void, // a function's missing result, and Task[void]'s argument (spec §9.1)
	Builtin,
	Variant,
	// Already reported; whatever reads it reports nothing more. Made only
	// with proof of a reported error (TypeTable::error()).
	Error,
	// A bare `None` that no expected type has placed yet (the old TypeKind::None,
	// types.h:35). Never the type of a declaration.
	NoneLiteral,
	// An engine type this compiler cannot use (a native pointer, old
	// Unsupported, types.cpp:263-265), named by its engine spelling.
	Unsupported,
	// A class, non-null (spec §3.3): of this language or another (by
	// DeclId), or of the engine (by name). T? is Option of it.
	Class,
	Interface, // by DeclId (spec §3.9)
	// A struct (spec §3.6) by DeclId. The standard ConversionError is a struct
	// of the language's own prelude declarations (see PRELUDE).
	Struct,
	// An enum of this language, with or without payloads, by DeclId (spec
	// §3.7); whether it has payloads is its declaration's. CancelReason is one
	// of the prelude's.
	Enum,
	// An engine enum (spec §3.7; open): by its owner's name (an engine class
	// or built-in type; none for a global enum) and its name. Bitfields are
	// int (spec §3.7), not EngineEnum.
	EngineEnum,
	// Composites: their children are types, interned before them.
	Option, // T? (spec §3.4): one child. T?? is Option of Option.
	Array, // Array[T]: the element
	Dictionary, // Dictionary[K, V]: key, value
	PackedScene, // PackedScene[T] (spec §7.4): the root's class
	Result, // Result[T, E] (spec §3.5): T, E
	Task, // Task[T] (spec §9.1): T, possibly Void
	Settled, // Settled[T] (spec §9.2): T, possibly Void
	// A function type (spec §3.11): the parameters' types, then the result
	// (Void if none); how many trailing parameters may be left out and
	// whether it is async are part of it. No rest parameter: a method with
	// one is an untyped Callable (spec §4.6).
	Function,
	// A signal of a known signature (spec §4.7, §9.6): its parameters' types.
	// Parameter names are not part of it, as the old type ignored them
	// (types.h:64-68).
	Signal,
	// What awaiting a signal of several parameters gives (spec §9.6): a value
	// with a field per parameter, which has no written form. Its fields'
	// types are children; their names are part of it.
	SignalArgs,
	// User generics (design-notes §1.1; spec §3.10, not yet allowed). A type
	// parameter, by the declaration that declares it and its position; and a
	// generic declaration applied to type arguments (children). Interned like
	// the rest so that adding generics adds no representation; until spec
	// §3.10 is settled nothing that resolves source makes them.
	Parameter,
	Applied,
};

// A class: of a script (this language's or another's, spec §11.1) by its
// declaration, or of the engine by its ClassDB name. A script class has one
// identity, its DeclId (file and path), whether reached by class_name, by an
// autoload of its script or by preload (decision 2.6; M5).
struct ClassRef {
	enum class Origin : uint8_t {
		Script,
		Engine,
	};
	Origin origin = Origin::Engine;
	base::DeclId script; // Script
	base::NameId engine; // Engine

	static ClassRef of_script(base::DeclId p_class) { return { Origin::Script, p_class, {} }; }
	static ClassRef of_engine(base::NameId p_class) { return { Origin::Engine, {}, p_class }; }
	bool operator==(const ClassRef &p_other) const {
		return origin == p_other.origin && (origin == Origin::Script ? script == p_other.script : engine == p_other.engine);
	}
};

// The path of the file whose declarations are the language's standard ones
// (ConversionError, CancelReason; the old compiler declares ConversionError as
// a struct of the language, ast.h:793-806, found at checker.cpp:1400-1401). How its
// declarations are supplied is S4's (B3); here it is only a FileId's path.
inline constexpr const char *PRELUDE = "petrichor://prelude";

// Facts about a type that follow from its structure alone, computed once
// when it is interned, from its children's (so never by recursion).
enum TypeFlags : uint16_t {
	CONTAINS_ERROR = 1 << 0, // an Error anywhere inside
	CONTAINS_NONE_LITERAL = 1 << 1,
	CONTAINS_PARAMETER = 1 << 2,
	CONTAINS_VARIANT = 1 << 3,
	// T?? or Variant? (spec §3.4): an Option whose child is an Option or
	// Variant, whose two Nones GDScript and the engine cannot tell apart.
	TWO_LEVEL = 1 << 4,
};

struct FunctionShape {
	std::vector<TypeId> params;
	uint32_t optional = 0; // trailing parameters a call may leave out
	TypeId result;
	bool is_async = false;
};

struct SignalField {
	base::NameId name;
	TypeId type;
};

// How to name a script class in text: the class_name of its file, or else
// the file's path (spec §8.4; old error_name(), types.cpp:116-135), and inner
// declarations after it. The table knows DeclIds but not which file has
// which class_name, which is S3's; the caller supplies that.
class ClassNames {
public:
	virtual ~ClassNames() = default;
	virtual std::string file_class(base::FileId p_file) const = 0;
};

// The project's types. One per project service, shared by every thread and
// every snapshot, like the interners of base/ (B6b owns it; tests make
// their own). It only grows: a type once made stays, and the number of
// distinct types in a project is small next to its code.
//
// Invariants:
// - Interning: one id per distinct structure. Two calls with equal arguments
//   return the same id, on any thread.
// - Children first: every child of a type has a smaller id than the type.
//   So any property computed from children can be filled in id order
//   (TypeMemo), and no operation on types needs recursion over their
//   structure. Relations between two types (assignability, S4/S6) walk
//   pairs with an explicit stack.
// - No cycles: a class, struct, enum or interface is a leaf named by its
//   declaration, so a type that refers to itself through its members does
//   so through S4's declarations, never through the type graph.
// - Thread-safety: making a type takes a lock; reading any type whose id one
//   holds takes none (storage that only grows, base/interner.h).
// - Ids depend on the order types were first made, which depends on thread
//   scheduling (TypeScript's lesson: the review's §3.4, roslyn survey). Ids
//   never order output: fingerprint() does.
class TypeTable {
public:
	explicit TypeTable(const base::ProjectTables &p_tables);
	~TypeTable();
	TypeTable(const TypeTable &) = delete;
	TypeTable &operator=(const TypeTable &) = delete;

	// Leaves. The fixed ones exist from construction, in a fixed order.
	TypeId void_type() const;
	TypeId variant() const;
	TypeId none_literal() const;
	TypeId builtin(BuiltinType p_type) const;
	// The error type, given proof that an error has been reported
	// (base/diagnostic.h ErrorReported). There is no other way to get it.
	TypeId error(base::ErrorReported p_proof);
	// The proof the error type was made with, so that code holding the error
	// type shows the error as reported rather than report a second one; none
	// for any other type.
	std::optional<base::ErrorReported> reported(TypeId p_type) const;
	TypeId unsupported(base::NameId p_engine_spelling);
	TypeId class_type(const ClassRef &p_class);
	TypeId interface_type(base::DeclId p_interface);
	TypeId struct_type(base::DeclId p_struct);
	TypeId enum_type(base::DeclId p_enum);
	TypeId engine_enum(base::NameId p_owner, base::NameId p_name); // owner invalid for a global enum

	// Composites.
	TypeId option(TypeId p_inner);
	TypeId array(TypeId p_element);
	TypeId dictionary(TypeId p_key, TypeId p_value);
	TypeId packed_scene(TypeId p_root);
	TypeId result(TypeId p_value, TypeId p_error);
	TypeId task(TypeId p_result);
	TypeId settled(TypeId p_value);
	TypeId function(const FunctionShape &p_shape);
	TypeId signal(const std::vector<TypeId> &p_params);
	TypeId signal_args(const std::vector<SignalField> &p_fields);
	TypeId parameter(base::DeclId p_owner, uint32_t p_index);
	TypeId applied(base::DeclId p_generic, const std::vector<TypeId> &p_arguments);

	// Reading. Each accessor is for the kinds its comment names.
	TypeKind kind(TypeId p_type) const;
	uint16_t flags(TypeId p_type) const;
	bool is_error(TypeId p_type) const { return kind(p_type) == TypeKind::Error; }
	// The children of a composite, in the order of its constructor's
	// arguments (Function: parameters, then the result). Empty for leaves.
	const TypeId *children(TypeId p_type, uint32_t &r_count) const;
	TypeId child(TypeId p_type, uint32_t p_index) const;
	BuiltinType builtin_of(TypeId p_type) const; // Builtin
	ClassRef class_of(TypeId p_type) const; // Class
	base::DeclId decl_of(TypeId p_type) const; // Interface, Struct, Enum, Parameter (its owner), Applied (the generic)
	uint32_t parameter_index(TypeId p_type) const; // Parameter
	base::NameId engine_owner(TypeId p_type) const; // EngineEnum
	base::NameId engine_name(TypeId p_type) const; // EngineEnum, Unsupported
	FunctionShape function_shape(TypeId p_type) const; // Function
	std::vector<SignalField> signal_fields(TypeId p_type) const; // SignalArgs

	// A fingerprint of the structure, with declarations by their text
	// (base::decl_text) and names by their text: equal for equal types in
	// every run and process. Outputs that list types sort by it, and
	// persisted type tables are ordered by it (target architecture §13 items
	// 1, 12).
	const base::Fingerprint &fingerprint(TypeId p_type) const;
	// The type as source writes it and messages print it (spec §8.4):
	// "Array[int]", "Player?", "func(int, String = ...) -> bool". Iterative.
	std::string display(TypeId p_type, const ClassNames &p_names) const;

	uint32_t size() const;
	size_t heap_bytes() const;

private:
	struct Storage;
	const base::ProjectTables *tables_;
	std::unique_ptr<Storage> storage_;
};

// A property of types computed from the property of their children, kept
// per id. get() computes it for the type asked and, first, for each of its
// descendants not yet done, with an explicit stack in children-first order:
// no recursion, and each type is computed once. It reaches only types below
// the one asked, so it hands out no id the caller could not already reach
// (no way around TypeTable::error()). One memo belongs to one user and one
// thread; `p_compute` is called as `T compute(const TypeTable &, TypeId,
// const TypeMemo<T> &)` and may read the memo (at()) for the type's children.
template <typename T>
class TypeMemo {
public:
	template <typename Compute>
	const T &get(const TypeTable &p_table, TypeId p_type, Compute &&p_compute);
	// Only for a type get() has done.
	const T &at(TypeId p_type) const { return values_[p_type.index()].value; }

private:
	// A value wrapped, so that at() refers to a T even for bool, of which a
	// std::vector hands out no references.
	struct Slot {
		T value{};
	};
	std::vector<Slot> values_;
	std::vector<bool> done_;
	std::vector<TypeId> stack_;
};

template <typename T>
template <typename Compute>
const T &TypeMemo<T>::get(const TypeTable &p_table, TypeId p_type, Compute &&p_compute) {
	static_assert(std::is_default_constructible<T>::value, "A TypeMemo keeps a value for every id below the one asked; keep a TypeId as std::optional<TypeId>.");
	const uint32_t index = p_type.index();
	if (index < done_.size() && done_[index]) {
		return values_[index].value;
	}
	// Every descendant has a smaller id, so this makes room for all of them.
	if (values_.size() <= index) {
		values_.resize(index + 1);
		done_.resize(index + 1, false);
	}
	stack_.clear();
	stack_.push_back(p_type);
	while (!stack_.empty()) {
		const TypeId type = stack_.back();
		if (done_[type.index()]) {
			stack_.pop_back();
			continue;
		}
		uint32_t count = 0;
		const TypeId *children = p_table.children(type, count);
		const size_t waiting = stack_.size();
		for (uint32_t i = 0; i < count; i++) {
			if (!done_[children[i].index()]) {
				stack_.push_back(children[i]);
			}
		}
		if (stack_.size() == waiting) {
			T value = p_compute(p_table, type, static_cast<const TypeMemo &>(*this));
			values_[type.index()].value = std::move(value);
			done_[type.index()] = true;
			stack_.pop_back();
		}
	}
	return values_[index].value;
}

} // namespace petrichor::compiler::types
