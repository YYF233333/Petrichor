#pragma once

#include "bytecode/opcodes.h"

#include <cstdint>
#include <string>
#include <string_view>
#include <vector>

namespace petrichor::bytecode {

// The compiled form of one source file: the contract between the compiler and
// the runtime. It has no version number: a file is read only by builds whose
// definition of the format, the files of this directory, is the same
// (FORMAT_ID, which SConstruct generates), and whose value sizes are. The
// meaning of each instruction's operands is written in opcodes.h, so that a
// change to it changes the id.

// How a value is stored in a frame or an instance. Up to Variant the numbers
// are the engine's Variant::Type, so the runtime can hand them to the engine's
// functions for each type; values are stored in the engine's own layout, except
// Bool, which takes 8 bytes like Int and Float, Object, which is held as the
// data of a Variant with it, its ObjectID and the engine's pointer, and a
// packed array, held in a Variant of its type that copies share (spec §3.8).
// Variant is a slot that holds any engine value. Task, after the engine's
// types, holds a Task[T] as the runtime's own handle, which the engine sees as
// a CoroutineTask object (spec §9.1).
enum class ValueType : uint8_t {
	Void,
	Bool,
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
	Object,
	Callable,
	Signal,
	Dictionary,
	Array,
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
	Variant,
	Task,
	Count,
};

// The bytes a slot of the type takes in a frame or an instance, the engine's
// sizes in 64-bit builds of the build's precision (float_64 or double_64).
// Slots are 8-byte aligned.
uint32_t value_size(ValueType p_type);
uint32_t slot_size(ValueType p_type);
const char *value_type_name(ValueType p_type);
// ValueType::Count when the name is not a value type.
ValueType value_type_from_name(const std::string &p_name);
// The elements of a packed array, as a slot holds them, or Void.
ValueType packed_element(ValueType p_type);
// An Array, a Dictionary or a packed array, whose default is made on the heap.
// A frame's slot of one, also inside a struct or T?, is dead, all zero bytes,
// until it is written, and again after CLEAR. verify() refuses code that may
// read it dead.
inline bool starts_dead(ValueType p_type) {
	return p_type >= ValueType::Dictionary && p_type <= ValueType::PackedVector4Array;
}
// What the engine's index gives of a value of a fixed size, such as a float
// of a Vector3 or a Vector3 of a Basis, as a slot holds it; Void for others.
ValueType fixed_element(ValueType p_type);
// Whether a value of the type owns nothing, and so has no destructor. The
// engine's constructors and operators compute such a value whole before they
// store it, so it may go over one of their operands.
bool owns_nothing(ValueType p_type);
// Whether the instruction, storing a value of the type, has read its operands
// then, so that its result may go to one of them.
bool stores_last(Op p_op, ValueType p_dst);

// What an argument or the return value of a method of Array or Dictionary is
// to the container (spec §3.8).
enum class ElementRole : uint8_t {
	None,
	Element,
	// T? of Array[T], or Variant? of an untyped Array: pop_front() and
	// pop_back(), the engine returning null on an empty array
	// (core/variant/array.cpp:781-800). pop_at() gives T, an index out of
	// bounds being a program error as for a[i].
	OptionalElement,
	// Array[T], or Array[V] for values() of Dictionary[K, V], which the engine
	// types (core/variant/dictionary.cpp:386-425).
	Elements,
	Key,
	// K? of Dictionary[K, V]: find_key(), the engine returning null when no
	// key has the value (core/variant/dictionary.cpp:237-246).
	OptionalKey,
	Keys, // Array[K] of Dictionary[K, V].
	Value,
	Entries, // Another container of the same type.
};

// What a method of Dictionary does with keys (spec §3.8): set() and
// get_or_add() may insert their first argument, keys() and find_key()
// hand keys out.
enum class KeyRole : uint8_t {
	None,
	Inserts,
	HandsOut,
};

// A method of Array or Dictionary that the runtime carries out itself, or
// finishes.
enum class Replaced : uint8_t {
	None,
	// On every Array, which they run over as `for` does (spec §3.8). The
	// engine's map() and filter() size their results as they begin, and all
	// five pass the function a pointer into the array, which a callee that
	// passes it on, as emit_signal() does to each connection, reads after
	// the array grew (core/variant/array.cpp:604-719,
	// core/object/object.cpp:1173, 1260-1294; ed1daf0).
	Map,
	Filter,
	Reduce,
	Any,
	All,
	// The rest on a container that keeps boxes, which the engine would hash or
	// leave shared.
	Hash,
	HasAll, // Its keys may be boxes of elements, which are not hashed.
	Duplicate, // With deep, the boxes are copied after the engine.
	DuplicateDeep,
	Slice,
	// The engine has no `<` of boxes (core/variant/variant_op.cpp:731-791):
	// its own algorithm with this language's `<` (spec §3.8).
	Sort,
	Bsearch,
	Min,
	Max,
};

struct ContainerMethod {
	ValueType base = ValueType::Void;
	const char *name = "";
	ElementRole args[2] = { ElementRole::None, ElementRole::None };
	ElementRole result = ElementRole::None;
	KeyRole key_role = KeyRole::None;
	Replaced replaced = Replaced::None;
	bool fills = false; // Takes an untyped container whose elements are checked as it runs.
	bool orders = false; // Orders elements or keys by `<`.
	bool needs_element = false; // A program error on an empty Array: front(), back(), min(), max().
};

const ContainerMethod *find_container_method(ValueType p_base, std::string_view p_name);

// A class that code constructs, tests or casts to: an engine class, a class
// of this language (spec §11.1), or an interface (§3.9).
struct ClassRef {
	std::string name; // The engine class its objects have.
	std::string script; // A class of this language: its script; an interface: the script that declares it.
	std::string interface_name; // An interface: its name in that script.

	bool operator==(const ClassRef &p_other) const { return name == p_other.name && script == p_other.script && interface_name == p_other.interface_name; }
};

// What a type is. A module lists each type that its slots, members,
// signatures, constants and instructions use once, and they refer to it by its
// index. A type inside another comes before it, except the element and the key
// of a container, through which a struct may hold itself (spec §3.6); every
// cycle passes through a struct's or an enum's field.
enum class TypeKind : uint8_t {
	Value, // An engine value type in its own layout, or Variant: `value`.
	Object, // An object of the class `object`, or also None when `nullable` (spec §3.3).
	Option, // T? of a value type or of a T?: None or a value of the type `element` (spec §3.4).
	Array, // Array[T], T being the type `element` (spec §3.8); an untyped Array is a Value.
	Struct, // A struct of this language, `name`, with its `fields` (spec §3.6).
	Dictionary, // Dictionary[K, V], K being the type `key` and V the type `element` (spec §3.8); an untyped Dictionary is a Value.
	Enum, // An int that is one of the `values` of the enum `name` (spec §3.7).
	// An enum with payloads, `name` (spec §3.7), laid out as a struct: the int
	// index of the variant, then the `fields` of every variant one after
	// another; its `values` give each variant's name and how many fields it has.
	PayloadEnum,
	Count,
};

struct EnumValueDesc {
	std::string name;
	int64_t value = 0;

	bool operator==(const EnumValueDesc &p_other) const { return name == p_other.name && value == p_other.value; }
};

struct FieldDesc {
	std::string name;
	uint32_t type = 0;
	// A T? field with a default other than None: its None is encoded as the
	// key with null, so that decoding does not take the default. Another T?
	// field's None has no key (spec §3.6, §10.1). The type key leaves it out,
	// as the values are the same.
	bool keeps_none_key = false;

	bool operator==(const FieldDesc &p_other) const { return name == p_other.name && type == p_other.type && keeps_none_key == p_other.keeps_none_key; }
};

// Type information new to the bytecode refers to a type by its index in this
// table, which a specializer of generics can rewrite, not by a string as
// task_result, a function type's name, base_signature and
// interface_signatures still do.
struct TypeDesc {
	TypeKind kind = TypeKind::Value;
	ValueType value = ValueType::Void;
	uint32_t element = 0;
	uint32_t key = 0; // Dictionary.
	ClassRef object;
	bool nullable = false;
	std::string task_result; // Object: a Task[T], stored as a Task, with T's signature key.
	// Struct and the enums: "script::Name", as interfaces are named; the
	// engine's enum as it names it, such as "Node.ProcessMode". A Callable of a
	// function type, which is never null: the type as errors write it (spec §8.4).
	std::string name;
	std::vector<FieldDesc> fields; // Struct and PayloadEnum.
	std::vector<EnumValueDesc> values; // The enums, in declaration order.

	bool operator==(const TypeDesc &p_other) const {
		return kind == p_other.kind && value == p_other.value && element == p_other.element && key == p_other.key && object == p_other.object && nullable == p_other.nullable &&
				task_result == p_other.task_result && name == p_other.name && fields == p_other.fields && values == p_other.values;
	}
};

// How a slot of the type holds it in the engine's layout. T? and structs have
// no such layout: the slot of T? is an 8-byte tag, 1 for Some, then the value,
// which is there also for None; that of a struct holds its fields one after
// another, each in its own slot's layout, so that a field is a slot inside it.
// A PayloadEnum is laid out as a struct, the fields of variants other than
// its own holding their defaults.
ValueType storage_of(const std::vector<TypeDesc> &p_types, uint32_t p_type);
uint32_t type_size(const std::vector<TypeDesc> &p_types, uint32_t p_type);
// A struct or a PayloadEnum, whose fields are slots inside its slot.
bool has_fields(const std::vector<TypeDesc> &p_types, uint32_t p_type);
// The struct of the arguments that awaiting a signal with several parameters
// gives (spec §9.6), "::await Signal(a: int, b: String)", which a Variant
// holds as the Array of its fields, as GDScript gives the arguments.
inline constexpr char ARGUMENTS_NAME[] = "await Signal";
inline bool is_arguments(const TypeDesc &p_type) {
	return p_type.kind == TypeKind::Struct && p_type.name.rfind(std::string("::") + ARGUMENTS_NAME, 0) == 0;
}
// Where each field of a struct starts in its slot.
std::vector<uint32_t> field_offsets(const std::vector<TypeDesc> &p_types, uint32_t p_type);
// The type as text, equal exactly for equal types in any module.
std::string type_key(const std::vector<TypeDesc> &p_types, uint32_t p_type);
// How a slot of the type is laid out, as text equal for types whose values can
// be copied from one slot to the other as they are.
std::string layout_key(const std::vector<TypeDesc> &p_types, uint32_t p_type);
// Whether a container keeps values of the type boxed, each in a Callable of
// this library: a struct, a PayloadEnum, a T?, a Callable of a function type,
// a Task[T], or a container that keeps its elements or keys boxed, which is
// then boxed in turn.
bool is_boxed(const std::vector<TypeDesc> &p_types, uint32_t p_type);
// Whether a value of the type can hold a reference to an object, so that
// releasing it can be seen (spec §6.8): an object, a Variant, a container or a
// Callable, or a T?, a struct or an enum with payloads that holds one.
bool holds_references(const std::vector<TypeDesc> &p_types, uint32_t p_type);

// A constant of a type of the table; one of an Object type or of T? is None;
// one of a PayloadEnum is the variant `i` with its fields at their defaults.
// One whose value the engine computes (spec §4.5) has its computation's
// hash_source() in `computed`, which hot reload compares, and is written once
// by INIT_CONSTANT in a constants function; one that only names a script's
// class in types has no code that writes it (§2.1).
struct Constant {
	uint32_t type = 0;
	bool b = false;
	int64_t i = 0;
	double f = 0.0;
	std::string s; // String, StringName and NodePath values.
	std::string builtin; // A constant of a built-in type, such as "UP" of Vector3.
	uint64_t computed = 0;
};

// A constant the class declares or inherits (spec §4.5), which the engine and
// GDScript read by name when it is pub (§10.5, §11.3).
struct NamedConstant {
	std::string name;
	uint32_t constant = 0; // In the constants table.
	bool is_pub = false;
	// In a module compiled for declarations only, a pub one the engine
	// computes: its value in the reflected function; -1 for others.
	int32_t reflected = -1;
};

struct Slot {
	std::string name; // Empty for temporaries.
	uint32_t type = 0; // In the module's type table.
	uint32_t offset = 0;
	// A local's lines in which the debugger lists it, from after the line that
	// declares it to the last of its block, so that locals of blocks side by
	// side do not collide, as GDScript's stack_debug keeps them
	// (modules/gdscript/gdscript_function.cpp:179-226; ed1daf0). Both 0 for a
	// parameter, listed throughout.
	uint32_t first_line = 0;
	uint32_t last_line = 0;
};

// A slot of the instance, and what the class says of it.
struct Member : Slot {
	uint32_t line = 0; // Where it is declared, for diagnostics.
	bool is_pub = false;
	bool is_export = false;
	bool is_onready = false; // Set by the ready function (spec §6.3).
	bool must_assign = false; // Spec §6.2.
	bool is_late = false; // Assigned by later code (spec §6.3); a static variable too.
	// The 8 bytes right after its slot are not zero once it has been assigned:
	// of one that must be, and of an @onready or @late one, which is read only
	// after (spec §6.3). A mark apart from the value, for every type, since a
	// struct or an enum with payloads has no value left to mean unassigned.
	bool tracks_assignment() const { return must_assign || is_onready || is_late; }
	// The functions that reading and writing it from outside the class call
	// (spec §4.4); -1 without one.
	int32_t setter = -1;
	int32_t getter = -1;
	// For the inspector: PropertyHint as the engine numbers it, and its string.
	uint32_t hint = 0;
	std::string hint_string;
	// An exported member's class of a script, or that of its container's
	// elements and keys, as the inspector names it: the nearest class along
	// its bases with a global name, or its engine class; empty for one of the
	// engine. Written here, so that listing the properties loads no script,
	// not even one that a constant used only as a type names (spec §2.1).
	std::string export_class;
	std::string export_key_class;
	// For the inspector and scenes: PropertyUsageFlags as the engine numbers
	// them, without SCRIPT_VARIABLE, which every member has.
	uint32_t usage = 0;
	// The value the member starts at, when the compiler knows it: a constant
	// initializer, or its type's default without one (spec §4.3), as the
	// engine sees it (§10.1). The editor shows it as the default, by its
	// value in the reflected function; the module's init function writes the
	// member, with the other initializers.
	bool has_initial = false;
	int32_t initial = -1;
};

// How the multiplayer API calls a method from another peer (@rpc), as the
// engine numbers its modes (scene/main/multiplayer_api.h:48-50,
// scene/main/multiplayer_peer.h:43-45); mode 0 is not called that way.
struct Rpc {
	uint8_t mode = 0;
	uint8_t transfer_mode = 2;
	bool call_local = false;
	int32_t channel = 0;
};

// A slot of an int, a float or a bool that the frame starts with a value in:
// a constant that no instruction writes, read without an instruction of its
// own. `bits` are its 8 bytes.
struct Preset {
	uint32_t offset = 0;
	uint64_t bits = 0;

	bool operator==(const Preset &p_other) const { return offset == p_other.offset && bits == p_other.bits; }
};

// What a place of another object's member names (opcodes.h): the member that
// GET_MEMBER_OF would read, of the object in a slot, and the offset of a
// struct's field in it, 0 for the member itself.
struct OtherMember {
	uint32_t object = 0;
	uint32_t property = 0;
	uint32_t field = 0;

	bool operator==(const OtherMember &p_other) const { return object == p_other.object && property == p_other.property && field == p_other.field; }
};

struct Function {
	bool is_inherited = false;
	std::string base_signature;
	// Of the interface methods it implements, the signatures other than its own:
	// those that a child interface redeclares with a narrower result (spec §3.9).
	std::vector<std::string> interface_signatures;
	bool is_async = false;
	std::string name;
	std::vector<Slot> params;
	// The last parameters' default values, before a lambda's captures, as the
	// engine's method list shows them: by their values in the reflected
	// function, -1 for one that is no constant, which it shows as NIL (spec
	// §4.6, §3.11). The code computes those a call leaves out first, from the
	// count of arguments the call writes into the int slot at `given`.
	std::vector<int32_t> defaults;
	uint32_t given = NO_SLOT;
	// The last parameter before a lambda's captures is a rest parameter, an
	// Array of the arguments after the others (spec §4.6).
	bool is_vararg = false;
	bool is_static = false;
	// The return value's type, Void when there is none; name and offset mean
	// nothing.
	Slot result;
	bool is_pub = false;
	bool is_override = false; // Overrides an engine virtual method.
	Rpc rpc;
	// @abstract: no code, which a class that extends this one provides (spec §4.1).
	bool is_abstract = false;
	// A lambda (spec §3.11): no method of the class, run only by the Callable
	// that MAKE_LAMBDA makes, whose captures are its last `captures` params. It
	// is static when it does not use self. Lambdas come after the class's
	// functions, before the init and ready functions.
	bool is_lambda = false;
	uint32_t captures = 0;
	uint32_t line = 0;
	uint32_t frame_size = 0;
	std::vector<Slot> slots; // All slots with their types, params first.
	std::vector<Preset> presets;
	std::vector<OtherMember> other_members; // By the places of Space::Other.
	std::vector<uint32_t> code;

	// The parameters a call fills one argument each, and whether it may pass
	// `p_argc` arguments.
	size_t fixed_params() const { return params.size() - captures - (is_vararg ? 1 : 0); }
	bool takes(size_t p_argc) const { return p_argc + defaults.size() >= fixed_params() && (is_vararg || p_argc <= fixed_params()); }
};

// A signal the class declares (spec §4.7); the engine finds it by name.
struct SignalInfo {
	std::string name;
	std::vector<Slot> params; // Types and names; the offsets mean nothing.
	bool is_pub = false;
};

// The name the engine knows a signal by. A non-pub one gets a name no
// identifier has, since this language's connect and emit also pass through
// the engine's lookup by name (spec §10.5).
inline std::string engine_signal_name(const std::string &p_name, bool p_is_pub) {
	return p_is_pub ? p_name : "@" + p_name;
}

// `p_head` followed by the names inside a file down to the class, interface,
// struct or enum at `p_path`, which is the file's path followed for one inside
// it by "::" and those names: Shot of res://player.pet::Shot.
inline std::string dotted_names(std::string p_head, const std::string &p_path) {
	for (size_t at = p_path.find("::"); at != std::string::npos;) {
		const size_t next = p_path.find("::", at + 2);
		p_head += "." + p_path.substr(at + 2, next == std::string::npos ? next : next - at - 2);
		at = next;
	}
	return p_head;
}

// The name the compiler gives a class, interface, struct or enum where no
// error shows it, as in types, hover and completion: the class_name of its
// file, or else the file's name, followed by the names inside the file, as
// Player.Shot or player.pet.Shot.
inline std::string class_display_name(const std::string &p_file_class, const std::string &p_path) {
	const std::string file = p_path.substr(0, p_path.find("::"));
	return dotted_names(p_file_class.empty() ? file.substr(file.find_last_of('/') + 1) : p_file_class, p_path);
}

// The name errors give it, at compile time and at run time (spec §8.4): the
// class_name of its file, or else the file's path, which tells apart files of
// the same name, followed by the names inside the file, as Combat.Hit or
// res://units/camera.pet.Leaf.
inline std::string error_name(const std::string &p_file_class, const std::string &p_path) {
	return dotted_names(p_file_class.empty() ? p_path.substr(0, p_path.find("::")) : p_file_class, p_path);
}

// `@export_category`, `@export_group` or `@export_subgroup`: a heading the
// inspector shows before a member.
struct ExportGroup {
	std::string name;
	std::string prefix;
	uint8_t level = 1; // 0: category, 1: group, 2: subgroup.
	uint32_t before_member = 0;
};

// A method of an engine class, or of another language's class, called by name
// with Variants. One with an `owner` is called through the MethodBind the
// engine finds by the hash, with pointers to the arguments and the result in
// the layouts of `params` and `return_type` (an object by its pointer). After
// a change to the engine's API, that lookup finds no method and linking fails;
// it never calls another.
struct EngineCall {
	std::string method;
	uint32_t result_type = 0; // The slot that receives the result, by type.
	std::string static_class; // A static method: the class it is called through, with no base.
	std::string owner; // The class whose MethodBind it is, or one that extends it.
	uint32_t hash = 0;
	std::vector<ValueType> params;
	// Of the last parameters, which a call can leave out, as the engine's
	// var_to_str() writes them.
	std::vector<std::string> defaults;
	ValueType return_type = ValueType::Void;
	bool returns_reference = false; // A RefCounted object, which the engine hands over with a reference.

	bool operator==(const EngineCall &p_other) const {
		return method == p_other.method && result_type == p_other.result_type && static_class == p_other.static_class && owner == p_other.owner && hash == p_other.hash && params == p_other.params &&
				defaults == p_other.defaults && return_type == p_other.return_type && returns_reference == p_other.returns_reference;
	}
};

// A method of a class of this language, called on an object of that class or
// of an interface the class implements (spec §3.9, §11.1), with the signature
// the caller was compiled against. The runtime calls the method only while it
// has exactly this signature, with arguments and result in their slots' own
// layout (spec §8.1).
struct MethodCall {
	bool is_async = false;
	std::string method;
	std::vector<Slot> params; // Names and offsets mean nothing.
	uint32_t defaults = 0; // How many of the last parameters have default values, which a call may leave out.
	// The last parameter is a rest parameter, which the arguments after the
	// others go into.
	bool is_vararg = false;
	Slot result; // As Function::result.
	// A static method (spec §4.8): the class whose script declares it, an index
	// into the classes; called with no base.
	int32_t static_class = -1;
	// A method called on an object of a class of this language or of an
	// interface: that class, an index into the classes, by which the runtime
	// links the name; -1 otherwise.
	int32_t receiver = -1;
};

// A signature of a method as text that is equal exactly for equal signatures
// in any module: the parameters' and the result's types (`p_types` being the
// table they refer to), how many parameters have defaults and whether the last
// is a rest parameter.
std::string signature_key(const std::vector<TypeDesc> &p_types, const std::vector<Slot> &p_params, size_t p_defaults, const Slot &p_result, bool p_async = false, bool p_vararg = false);
// The signature key of a Task[T] handle's T.
std::string task_result_key(const std::vector<TypeDesc> &p_types, uint32_t p_type);

// A property of an engine object, read and written by name.
struct PropertyAccess {
	std::string name;
	uint32_t type = 0; // The slot it is read into or written from, by type.
	// A member of another object (GET_MEMBER_OF): as MethodCall::receiver.
	int32_t receiver = -1;
};

// A global utility function of the engine, such as print or lerp. Parameters
// of type Variant, and extra arguments of a vararg function, are passed as
// Variant; others in the slot's own layout.
struct UtilityCall {
	std::string function;
	uint32_t hash = 0;
	bool is_vararg = false;
	std::vector<ValueType> params;
	ValueType return_type = ValueType::Void; // As the engine declares it.
	uint32_t result_type = 0; // The slot that receives it, by type.
};

// An operator of the engine's table (spec §5.1), as Variant::Operator.
struct OperatorCall {
	uint8_t op = 0;
	ValueType left = ValueType::Void;
	ValueType right = ValueType::Void; // Void for a unary operator.
	ValueType result = ValueType::Void;
};

// A member of a built-in type, such as x of Vector3.
struct FieldAccess {
	ValueType base = ValueType::Void;
	std::string name;
	ValueType type = ValueType::Void;
};

// A constructor of a built-in type, by its index in the engine's list.
struct ConstructorCall {
	ValueType type = ValueType::Void;
	uint32_t index = 0;
	std::vector<ValueType> params;
};

// Whether the construction may run code of a script (opcodes.h): one that
// takes a value that reaches an object, unless it was checked against the
// engine, as a constructor the engine adds is not. A PackedStringArray of an
// Array makes each element a String, an object through _to_string()
// (core/variant/variant_construct.h:637-656,
// core/variant/variant.cpp:1712-1718; ed1daf0).
bool runs_code(const ConstructorCall &p_call);

// A method of a built-in type, such as lerp of Vector3.
struct BuiltinMethodCall {
	ValueType base = ValueType::Void;
	std::string method;
	uint32_t hash = 0;
	bool is_vararg = false; // Extra arguments are passed as Variant.
	// Changes nothing; one that changes an Array or Dictionary is refused on a
	// read-only one (spec §3.8).
	bool is_const = true;
	bool is_static = false; // Called with no base, as Color.from_hsv().
	// Through an untyped view of a container, or with one as the argument that
	// fills it: the arguments that go in as its elements, keys or values, or are
	// looked up as them, are checked against the types the container has when
	// it runs (spec §3.8).
	bool checks_elements = false;
	// The container's type, when it has types and an untyped container fills
	// it: what fills it is checked against that whole, inner types, enum
	// values and interfaces too. NO_SLOT through an untyped view, which knows
	// only the types the engine keeps. The call carries it, as its base is a
	// place, which may be a member of self or of another object, a type the
	// frame's slots do not give.
	uint32_t filled_type = NO_SLOT;
	std::vector<ValueType> params;
	ValueType return_type = ValueType::Void;
	uint32_t result_type = 0; // The slot that receives it, by type.
};

// Whether the engine's call and the read-only check are all a call of the
// method needs: a fixed signature, its result in its slot, nothing to handle
// of elements or keys (spec §3.8).
bool is_plain(const BuiltinMethodCall &p_call);
// Whether a call of the method may run code of a script while it reads its
// base (opcodes.h): all but a plain const method that takes no Variant,
// Callable or Object. Of Array, Dictionary, Callable, Signal and
// PackedByteArray, which reach objects, only the methods checked against the
// engine run none, as a method the engine adds does not until it is checked.
// One not yet checked that runs none costs only speed: the call works on a
// copy of its base.
bool runs_code(const BuiltinMethodCall &p_call);

// How many entries of each table there were once the init function was
// lowered, before the other functions: the entries it can use.
struct TablePrefix {
	uint32_t types = 0;
	uint32_t constants = 0;
	uint32_t engine_calls = 0;
	uint32_t properties = 0;
	uint32_t utility_calls = 0;
	uint32_t operators = 0;
	uint32_t fields = 0;
	uint32_t constructors = 0;
	uint32_t builtin_methods = 0;
	uint32_t classes = 0;
	uint32_t method_calls = 0;
};

// How many levels source code nests at most (spec §2.7). The compiler takes
// no deeper code, so a module's inner classes nest no deeper either.
inline constexpr int MAX_NESTING = 256;

struct Module {
	uint64_t source_hash = 0; // Checked where the script loads with its source.
	uint64_t compiler_id = 0; // Of the build that compiled it (architecture §2.4).
	// Compiled without function bodies, to describe the class while it is
	// being loaded in the editor; it cannot run.
	bool declarations_only = false;
	bool is_abstract = false; // @abstract: not instantiated (spec §4.1).
	bool is_tool = false; // Its file has @tool: it runs in the editor (spec §12.6).
	std::string global_name;
	std::string base_class;
	std::string base_script;
	uint32_t inherited_members = 0;
	std::vector<TypeDesc> types;
	std::vector<Member> members;
	std::vector<SignalInfo> signals;
	std::vector<ExportGroup> groups;
	uint32_t instance_size = 0;
	std::vector<Function> functions;
	// Runs the member initializers in declaration order, before anything else
	// on a new instance (spec §6.1); -1 when there are none. It is lowered
	// first, so that its code and the table entries it uses, which hot reload
	// compares as declarations, do not change when only a function body does.
	int32_t init_function = -1;
	// Runs when the node is ready, before its _ready(): checks the exports the
	// scene must assign (spec §7.5) and runs the @onready initializers (§6.3);
	// -1 when there is nothing to do. Lowered right after the init function,
	// and compared with it as declarations.
	int32_t ready_function = -1;
	TablePrefix init_tables; // What the two use.
	// @parent(T): the class the parent must fit, by its index in the classes,
	// checked as the node gets a parent (spec §6.4, §7.3); -1 without one. The
	// line is the annotation's, where a failure is reported.
	int32_t parent_class = -1;
	uint32_t parent_line = 0;
	// The static variables (spec §4.8) in declaration order, at their offsets
	// in the class's static storage; `has_initial` marks those without an
	// initializer, which hold their type's default from the start.
	std::vector<Member> statics;
	uint32_t statics_size = 0;
	// Gives the static variables their first values in declaration order and
	// calls _static_init(), once when the class loads; -1 when there is nothing
	// to do. A body: hot reload neither compares nor runs it again.
	int32_t static_init_function = -1;
	// A hash of the tokens of the static variables' declarations and of
	// _static_init(): the editor restarts the static variables when it changes
	// (spec §12.6), where the game keeps them (§4.8).
	uint64_t static_text = 0;
	bool static_unload = false; // @static_unload: the class may unload with its static variables (spec §4.8).
	// Static functions without parameters that compute the constants the
	// engine computes, each once (spec §4.5): as the class loads, and the
	// containers of a class of this file once the file's scripts hold their
	// images (§7.6); -1 when there are none. Bodies: hot reload compares the
	// constants instead.
	int32_t constants_function = -1;
	int32_t waiting_function = -1;
	// Gives, on each call, the value of the int it takes as reflection shows
	// it (spec §10.1), writable and made then: members' initial values,
	// default arguments and, without bodies, pub constants; -1 when there is
	// none. It also runs in a module compiled for declarations only.
	int32_t reflected_function = -1;
	// Lowered before the init function, so that their entries are among the
	// declarations hot reload compares (spec §4.5, §12.4).
	std::vector<NamedConstant> named_constants;
	std::vector<Constant> constants;
	std::vector<EngineCall> engine_calls;
	std::vector<PropertyAccess> properties;
	std::vector<UtilityCall> utility_calls;
	std::vector<OperatorCall> operators;
	std::vector<FieldAccess> fields;
	std::vector<ConstructorCall> constructors;
	std::vector<BuiltinMethodCall> builtin_methods;
	std::vector<ClassRef> classes;
	std::vector<MethodCall> method_calls;
	// The interfaces the class implements, as "script::Name" (spec §3.9).
	std::vector<std::string> interfaces;
	// An inner class's name in the class whose module holds it, empty for a
	// file's class; its path is that class's followed by "::" and the name
	// (spec §2.1, §4.1).
	std::string name;
	bool is_pub = false;
	std::vector<Module> inner_classes;
};

uint64_t hash_source(const std::string &p_utf8);

bool same_class_declarations(const Module &p_a, const Module &p_b);
std::vector<uint8_t> serialize(const Module &p_module);
// Returns false and sets r_error when the data is not a module of this format,
// or does not pass verify().
bool deserialize(const uint8_t *p_data, size_t p_size, Module &r_module, std::string &r_error);

// Checks the module's own structure, so that a damaged or outdated cache file
// is refused instead of run: instructions are whole, jumps land on
// instructions, code cannot run past its end, operands name slots of the
// types their instructions use, slots fit their frames without overlapping,
// and table indices are in range. The engine signatures recorded in the tables
// (operators, fields, constructors, methods, utility functions) are trusted:
// the compiler takes them from the engine's API, and the engine finds methods
// and utility functions by name and hash. It does not defend against a file
// crafted to lie about them.
bool verify(const Module &p_module, std::string &r_error);

// A readable listing, for tests and debugging. A real script uses engine
// classes that FakeEngine mostly lacks; list it from the file the editor
// compiled, deserializing .godot/petrichor/<path>.petc in a temporary doctest.
std::string disassemble(const Module &p_module, const Function &p_function);

} // namespace petrichor::bytecode
