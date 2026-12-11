#include "bytecode/module.h"

#include "bytecode/opcodes.h"
#include "format_id.gen.h"
#include "value_types.gen.h"

#include <algorithm>
#include <cstring>
#include <sstream>
#include <type_traits>
#include <utility>

namespace petrichor::bytecode {

namespace {

struct OpInfo {
	const char *name;
	const char *emit;
	const char *verify;
};

const OpInfo OP_INFOS[] = {
#define PETRICHOR_OPCODE_INFO(m_name, m_emit, m_verify, m_effects) { #m_name, m_emit, m_verify },
	PETRICHOR_OPCODES(PETRICHOR_OPCODE_INFO)
#undef PETRICHOR_OPCODE_INFO
};

} // namespace

const char *int_range_name(IntRange p_range) {
	static const char *const names[] = { "int8", "int16", "int32", "uint8", "uint16", "uint32", "char32" };
	static_assert(sizeof(names) / sizeof(names[0]) == size_t(IntRange::COUNT), "one name per range");
	return p_range < IntRange::COUNT ? names[uint32_t(p_range)] : "?";
}

const char *op_name(Op p_op) {
	return uint32_t(p_op) < uint32_t(Op::COUNT) ? OP_INFOS[uint32_t(p_op)].name : "?";
}

const char *op_emit_schema(Op p_op) {
	return uint32_t(p_op) < uint32_t(Op::COUNT) ? OP_INFOS[uint32_t(p_op)].emit : "";
}

const char *op_verify_schema(Op p_op) {
	return uint32_t(p_op) < uint32_t(Op::COUNT) ? OP_INFOS[uint32_t(p_op)].verify : "";
}

static_assert(sizeof(TYPES) / sizeof(TYPES[0]) == size_t(ValueType::Count), "one entry per value type");

uint32_t value_size(ValueType p_type) {
	return p_type < ValueType::Count ? TYPES[uint32_t(p_type)].size : 0;
}

uint32_t slot_size(ValueType p_type) {
	return (value_size(p_type) + 7) & ~7u;
}

const char *value_type_name(ValueType p_type) {
	return p_type < ValueType::Count ? TYPES[uint32_t(p_type)].name : "?";
}

ValueType value_type_from_name(const std::string &p_name) {
	for (uint32_t i = 0; i < uint32_t(ValueType::Count); i++) {
		if (p_name == TYPES[i].name) {
			return ValueType(i);
		}
	}
	return ValueType::Count;
}

ValueType packed_element(ValueType p_type) {
	return p_type < ValueType::Count ? TYPES[uint32_t(p_type)].packed_element : ValueType::Void;
}

ValueType fixed_element(ValueType p_type) {
	return p_type < ValueType::Count ? TYPES[uint32_t(p_type)].fixed_element : ValueType::Void;
}

// core/variant/variant_destruct.cpp:40-58, variant_construct.h:115-116 and
// variant_op.h:50-83 (ed1daf0).
bool owns_nothing(ValueType p_type) {
	return (p_type >= ValueType::Bool && p_type <= ValueType::Float) || (p_type >= ValueType::Vector2 && p_type <= ValueType::Color) || p_type == ValueType::RID;
}

bool is_plain(const BuiltinMethodCall &p_call) {
	const ContainerMethod *container = find_container_method(p_call.base, p_call.method);
	const bool special = container && (container->needs_element || container->replaced != Replaced::None || container->key_role != KeyRole::None);
	const bool calls = p_call.base == ValueType::Callable && p_call.method == "call";
	return !p_call.is_vararg && !calls && !p_call.checks_elements && !special && p_call.return_type != ValueType::Variant && p_call.return_type != ValueType::Object;
}

bool runs_code(const BuiltinMethodCall &p_call) {
	if (!is_plain(p_call) || !p_call.is_const || std::any_of(p_call.params.begin(), p_call.params.end(), [](ValueType p_param) { return p_param == ValueType::Variant || p_param == ValueType::Callable || p_param == ValueType::Object; })) {
		return true;
	}
	// The methods of the types that reach an object, checked against the
	// engine. PackedByteArray reaches one by decoding it: has_encoded_var() and
	// decode_var_size() run its script's setters (core/io/marshalls.cpp:731-780;
	// ed1daf0). Callable's queries reach the language's script instance, not a
	// script's code (core/variant/callable.cpp:148-255,
	// core/object/object.cpp:655-705).
	static const std::pair<ValueType, std::string_view> checked[] = {
		{ ValueType::Array, " size is_empty is_typed is_same_typed get_typed_builtin get_typed_class_name is_read_only " },
		{ ValueType::Dictionary, " size is_empty merged values is_typed is_typed_key is_typed_value is_same_typed is_same_typed_key is_same_typed_value get_typed_key_builtin get_typed_value_builtin get_typed_key_class_name get_typed_value_class_name is_read_only recursive_equal " },
		{ ValueType::Callable, " is_null is_custom is_standard is_valid get_object_id get_method get_argument_count get_bound_arguments_count get_bound_arguments get_unbound_arguments_count hash unbind " },
		{ ValueType::Signal, " is_null get_object_id get_name get_connections has_connections " },
		{ ValueType::PackedByteArray, " get size is_empty has slice bsearch duplicate find rfind count get_string_from_ascii get_string_from_utf8 get_string_from_utf16 get_string_from_utf32 get_string_from_wchar get_string_from_multibyte_char hex_encode compress decompress decompress_dynamic decode_u8 decode_s8 decode_u16 decode_s16 decode_u32 decode_s32 decode_u64 decode_s64 decode_half decode_float decode_double to_int32_array to_int64_array to_float32_array to_float64_array to_vector2_array to_vector3_array to_vector4_array to_color_array " },
	};
	for (const auto &[base, names] : checked) {
		if (base == p_call.base) {
			return names.find(" " + p_call.method + " ") == std::string_view::npos;
		}
	}
	return false;
}

bool runs_code(const ConstructorCall &p_call) {
	using V = ValueType;
	if (std::none_of(p_call.params.begin(), p_call.params.end(), [](V p_param) { return p_param == V::Variant || p_param == V::Object || p_param == V::Callable || p_param == V::Signal || p_param == V::Array || p_param == V::Dictionary; })) {
		return false;
	}
	// Checked against the engine: copies, the typed containers, which convert
	// no object (core/variant/array.cpp:217-280,
	// core/variant/dictionary.cpp:426-560), a Callable or Signal of an object,
	// and the packed arrays of an Array but PackedStringArray's (opcodes.h).
	static const std::pair<V, std::vector<V>> checked[] = {
		{ V::Array, { V::Array } },
		{ V::Array, { V::Array, V::Int, V::StringName, V::Variant } },
		{ V::Dictionary, { V::Dictionary } },
		{ V::Dictionary, { V::Dictionary, V::Int, V::StringName, V::Variant, V::Int, V::StringName, V::Variant } },
		{ V::Callable, { V::Callable } },
		{ V::Callable, { V::Object, V::StringName } },
		{ V::Signal, { V::Signal } },
		{ V::Signal, { V::Object, V::StringName } },
		{ V::PackedByteArray, { V::Array } },
		{ V::PackedInt32Array, { V::Array } },
		{ V::PackedInt64Array, { V::Array } },
		{ V::PackedFloat32Array, { V::Array } },
		{ V::PackedFloat64Array, { V::Array } },
		{ V::PackedVector2Array, { V::Array } },
		{ V::PackedVector3Array, { V::Array } },
		{ V::PackedVector4Array, { V::Array } },
		{ V::PackedColorArray, { V::Array } },
	};
	return std::none_of(std::begin(checked), std::end(checked), [&](const auto &p_checked) { return p_checked.first == p_call.type && p_checked.second == p_call.params; });
}

bool stores_last(Op p_op, ValueType p_dst) {
	return std::strchr(op_emit_schema(p_op), 'd') || p_op == Op::MAKE_CONTAINER || ((p_op == Op::EVALUATE || p_op == Op::CONSTRUCT) && owns_nothing(p_dst));
}

const ContainerMethod *find_container_method(ValueType p_base, std::string_view p_name) {
	using R = ElementRole;
	static const ContainerMethod methods[] = {
		{ ValueType::Array, "append", { R::Element, R::None } },
		{ ValueType::Array, "push_back", { R::Element, R::None } },
		{ ValueType::Array, "push_front", { R::Element, R::None } },
		{ ValueType::Array, "insert", { R::None, R::Element } },
		{ ValueType::Array, "set", { R::None, R::Element } },
		{ ValueType::Array, "fill", { R::Element, R::None } },
		{ ValueType::Array, "erase", { R::Element, R::None } },
		{ ValueType::Array, "has", { R::Element, R::None } },
		{ ValueType::Array, "count", { R::Element, R::None } },
		{ ValueType::Array, "find", { R::Element, R::None } },
		{ ValueType::Array, "rfind", { R::Element, R::None } },
		{ ValueType::Array, "bsearch", { R::Element, R::None }, R::None, KeyRole::None, Replaced::Bsearch, false, true, false },
		{ ValueType::Array, "bsearch_custom", { R::Element, R::None } },
		{ ValueType::Array, "append_array", { R::Elements, R::None }, R::None, KeyRole::None, Replaced::None, true },
		{ ValueType::Array, "assign", { R::Elements, R::None }, R::None, KeyRole::None, Replaced::None, true },
		{ ValueType::Array, "get", {}, R::Element },
		{ ValueType::Array, "front", {}, R::Element, KeyRole::None, Replaced::None, false, false, true },
		{ ValueType::Array, "back", {}, R::Element, KeyRole::None, Replaced::None, false, false, true },
		{ ValueType::Array, "pick_random", {}, R::Element },
		{ ValueType::Array, "pop_at", {}, R::Element },
		{ ValueType::Array, "pop_front", {}, R::OptionalElement },
		{ ValueType::Array, "pop_back", {}, R::OptionalElement },
		{ ValueType::Array, "min", {}, R::Element, KeyRole::None, Replaced::Min, false, true, true },
		{ ValueType::Array, "max", {}, R::Element, KeyRole::None, Replaced::Max, false, true, true },
		{ ValueType::Array, "sort", {}, R::None, KeyRole::None, Replaced::Sort, false, true, false },
		{ ValueType::Array, "duplicate", {}, R::Entries, KeyRole::None, Replaced::Duplicate },
		{ ValueType::Array, "duplicate_deep", {}, R::Entries, KeyRole::None, Replaced::DuplicateDeep },
		{ ValueType::Array, "slice", {}, R::Entries, KeyRole::None, Replaced::Slice },
		{ ValueType::Array, "map", {}, R::None, KeyRole::None, Replaced::Map },
		{ ValueType::Array, "filter", {}, R::Entries, KeyRole::None, Replaced::Filter },
		{ ValueType::Array, "reduce", {}, R::None, KeyRole::None, Replaced::Reduce },
		{ ValueType::Array, "any", {}, R::None, KeyRole::None, Replaced::Any },
		{ ValueType::Array, "all", {}, R::None, KeyRole::None, Replaced::All },
		{ ValueType::Array, "hash", {}, R::None, KeyRole::None, Replaced::Hash },
		{ ValueType::Dictionary, "has", { R::Key, R::None } },
		{ ValueType::Dictionary, "erase", { R::Key, R::None } },
		{ ValueType::Dictionary, "get", { R::Key, R::Value }, R::Value },
		{ ValueType::Dictionary, "set", { R::Key, R::Value }, R::None, KeyRole::Inserts },
		{ ValueType::Dictionary, "get_or_add", { R::Key, R::Value }, R::Value, KeyRole::Inserts },
		{ ValueType::Dictionary, "find_key", { R::Value, R::None }, R::OptionalKey, KeyRole::HandsOut },
		{ ValueType::Dictionary, "has_all", { R::Keys, R::None }, R::None, KeyRole::None, Replaced::HasAll },
		{ ValueType::Dictionary, "merge", { R::Entries, R::None }, R::None, KeyRole::None, Replaced::None, true },
		{ ValueType::Dictionary, "merged", { R::Entries, R::None }, R::Entries, KeyRole::None, Replaced::None, true },
		{ ValueType::Dictionary, "assign", { R::Entries, R::None }, R::None, KeyRole::None, Replaced::None, true },
		{ ValueType::Dictionary, "keys", {}, R::Keys, KeyRole::HandsOut },
		{ ValueType::Dictionary, "values", {}, R::Elements },
		{ ValueType::Dictionary, "duplicate", {}, R::Entries, KeyRole::None, Replaced::Duplicate },
		{ ValueType::Dictionary, "duplicate_deep", {}, R::Entries, KeyRole::None, Replaced::DuplicateDeep },
		{ ValueType::Dictionary, "sort", {}, R::None, KeyRole::None, Replaced::Sort, false, true, false },
		{ ValueType::Dictionary, "hash", {}, R::None, KeyRole::None, Replaced::Hash },
		{ ValueType::Dictionary, "is_same_typed", { R::Entries, R::None } },
		{ ValueType::Dictionary, "is_same_typed_key", { R::Entries, R::None } },
		{ ValueType::Dictionary, "is_same_typed_value", { R::Entries, R::None } },
		{ ValueType::Dictionary, "recursive_equal", { R::Entries, R::None } },
	};
	for (const ContainerMethod &m : methods) {
		if (m.base == p_base && p_name == m.name) {
			return &m;
		}
	}
	return nullptr;
}

ValueType storage_of(const std::vector<TypeDesc> &p_types, uint32_t p_type) {
	if (p_type >= p_types.size()) {
		return ValueType::Void;
	}
	switch (p_types[p_type].kind) {
		case TypeKind::Value:
			return p_types[p_type].value;
		case TypeKind::Object:
			return p_types[p_type].task_result.empty() ? ValueType::Object : ValueType::Task;
		case TypeKind::Array:
			return ValueType::Array;
		case TypeKind::Dictionary:
			return ValueType::Dictionary;
		case TypeKind::Enum:
			return ValueType::Int;
		default:
			return ValueType::Void;
	}
}

// The fields of a type and the T of T? come before it, which the verifier
// checks; until then, sizes and layouts do not follow one that does not.
// is_boxed() follows containers, whose cycles it checks first.
bool has_fields(const std::vector<TypeDesc> &p_types, uint32_t p_type) {
	return p_type < p_types.size() && (p_types[p_type].kind == TypeKind::Struct || p_types[p_type].kind == TypeKind::PayloadEnum);
}

uint32_t type_size(const std::vector<TypeDesc> &p_types, uint32_t p_type) {
	if (p_type < p_types.size() && p_types[p_type].kind == TypeKind::Option && p_types[p_type].element < p_type) {
		return 8 + type_size(p_types, p_types[p_type].element);
	}
	if (has_fields(p_types, p_type)) {
		uint32_t size = 0;
		for (const FieldDesc &field : p_types[p_type].fields) {
			size += field.type < p_type ? type_size(p_types, field.type) : 0;
		}
		return size;
	}
	return slot_size(storage_of(p_types, p_type));
}

std::vector<uint32_t> field_offsets(const std::vector<TypeDesc> &p_types, uint32_t p_type) {
	std::vector<uint32_t> offsets;
	uint32_t offset = 0;
	for (const FieldDesc &field : p_types[p_type].fields) {
		offsets.push_back(offset);
		offset += field.type < p_type ? type_size(p_types, field.type) : 0;
	}
	return offsets;
}

std::string layout_key(const std::vector<TypeDesc> &p_types, uint32_t p_type) {
	if (p_type < p_types.size() && p_types[p_type].kind == TypeKind::Option && p_types[p_type].element < p_type) {
		return "?(" + layout_key(p_types, p_types[p_type].element) + ")";
	}
	if (has_fields(p_types, p_type)) {
		std::string key = "s(";
		for (const FieldDesc &field : p_types[p_type].fields) {
			key += (field.type < p_type ? layout_key(p_types, field.type) : "!") + ",";
		}
		return key + ")";
	}
	return std::to_string(int(storage_of(p_types, p_type)));
}

bool is_boxed(const std::vector<TypeDesc> &p_types, uint32_t p_type) {
	if (p_type >= p_types.size()) {
		return false;
	}
	const TypeDesc &type = p_types[p_type];
	switch (type.kind) {
		case TypeKind::Option:
		case TypeKind::Struct:
		case TypeKind::PayloadEnum:
			return true;
		case TypeKind::Value:
			return type.value == ValueType::Callable && !type.name.empty();
		case TypeKind::Object:
			return !type.task_result.empty();
		case TypeKind::Array:
			return is_boxed(p_types, type.element);
		case TypeKind::Dictionary:
			return is_boxed(p_types, type.key) || is_boxed(p_types, type.element);
		default:
			return false;
	}
}

bool holds_references(const std::vector<TypeDesc> &p_types, uint32_t p_type) {
	if (p_type < p_types.size() && p_types[p_type].kind == TypeKind::Option && p_types[p_type].element < p_type) {
		return holds_references(p_types, p_types[p_type].element);
	}
	if (has_fields(p_types, p_type)) {
		return std::any_of(p_types[p_type].fields.begin(), p_types[p_type].fields.end(), [&](const FieldDesc &p_field) { return p_field.type < p_type && holds_references(p_types, p_field.type); });
	}
	switch (storage_of(p_types, p_type)) {
		case ValueType::Object:
		case ValueType::Variant:
		case ValueType::Array:
		case ValueType::Dictionary:
		case ValueType::Callable:
		case ValueType::Task:
			return true;
		default:
			return false;
	}
}

// A type met again inside itself is keyed by how many types out it is.
static std::string type_key(const std::vector<TypeDesc> &p_types, uint32_t p_type, std::vector<uint32_t> &r_path) {
	if (p_type >= p_types.size()) {
		return "!";
	}
	const auto outer = std::find(r_path.begin(), r_path.end(), p_type);
	if (outer != r_path.end()) {
		return "^" + std::to_string(r_path.end() - outer - 1);
	}
	r_path.push_back(p_type);
	const TypeDesc &type = p_types[p_type];
	const auto inner = [&](uint32_t p_inner) { return type_key(p_types, p_inner, r_path); };
	const auto text = [](const std::string &p_text) { return std::to_string(p_text.size()) + ":" + p_text; };
	std::string key;
	switch (type.kind) {
		case TypeKind::Value:
			// A function type as written, as each is a type of its own (spec §3.11).
			key = "v" + std::to_string(int(type.value)) + (type.name.empty() ? std::string() : text(type.name));
			break;
		case TypeKind::Object:
			key = std::string(type.nullable ? "o?" : "o") + text(type.object.name) + text(type.object.script) + text(type.object.interface_name) + text(type.task_result);
			break;
		case TypeKind::Option:
			key = "?(" + inner(type.element) + ")";
			break;
		case TypeKind::Array:
			key = "a(" + inner(type.element) + ")";
			break;
		case TypeKind::Dictionary:
			key = "d(" + inner(type.key) + "," + inner(type.element) + ")";
			break;
		case TypeKind::Struct:
		case TypeKind::PayloadEnum: {
			// With its fields, so that a struct changed in one module is not taken
			// for the old one by another; an enum with its variants too.
			key = (type.kind == TypeKind::Struct ? "s" : "p") + text(type.name) + "(";
			for (const EnumValueDesc &value : type.values) {
				key += text(value.name) + std::to_string(value.value) + ",";
			}
			for (const FieldDesc &field : type.fields) {
				key += text(field.name) + inner(field.type) + ",";
			}
			key += ")";
			break;
		}
		case TypeKind::Enum: {
			// With its values, as a struct with its fields; an enum of the engine,
			// named without "::", is open, and later versions add values (spec §3.7).
			key = "e" + text(type.name) + "(";
			for (const EnumValueDesc &value : type.values) {
				if (type.name.find("::") != std::string::npos) {
					key += text(value.name) + std::to_string(value.value) + ",";
				}
			}
			key += ")";
			break;
		}
		default:
			key = "!";
	}
	r_path.pop_back();
	return key;
}

std::string type_key(const std::vector<TypeDesc> &p_types, uint32_t p_type) {
	std::vector<uint32_t> path;
	return type_key(p_types, p_type, path);
}

std::string signature_key(const std::vector<TypeDesc> &p_types, const std::vector<Slot> &p_params, size_t p_defaults, const Slot &p_result, bool p_async, bool p_vararg) {
	std::string key = std::to_string(p_defaults) + (p_async ? "a" : "s") + (p_vararg ? "v" : "");
	for (const Slot &param : p_params) {
		key += '|' + type_key(p_types, param.type);
	}
	return key + "->" + type_key(p_types, p_result.type);
}

std::string task_result_key(const std::vector<TypeDesc> &p_types, uint32_t p_type) {
	Slot result;
	result.type = p_type;
	return signature_key(p_types, {}, 0, result);
}

uint64_t hash_source(const std::string &p_utf8) {
	// FNV-1a.
	uint64_t hash = 14695981039346656037ull;
	for (unsigned char c : p_utf8) {
		hash ^= c;
		hash *= 1099511628211ull;
	}
	return hash;
}

/* Serialization */

namespace {

const uint8_t MAGIC[4] = { 'P', 'E', 'T', 'C' };

class Writer {
public:
	static constexpr bool reading = false;
	std::vector<uint8_t> data;

	void u8(uint8_t p_value) { data.push_back(p_value); }
	template <typename T>
	void integer(T p_value) {
		for (size_t i = 0; i < sizeof(T); i++) {
			data.push_back(uint8_t(p_value >> (8 * i)));
		}
	}
	void str(const std::string &p_value) {
		integer(uint32_t(p_value.size()));
		data.insert(data.end(), p_value.begin(), p_value.end());
	}
};

class Reader {
	const uint8_t *data;
	size_t size;
	size_t at = 0;

public:
	static constexpr bool reading = true;
	int depth = 0;
	bool failed = false;

	Reader(const uint8_t *p_data, size_t p_size) :
			data(p_data), size(p_size) {}

	bool take(size_t p_count) {
		if (failed || size - at < p_count) {
			failed = true;
			return false;
		}
		return true;
	}
	uint8_t get_u8() {
		return take(1) ? data[at++] : 0;
	}
	template <typename T>
	T get_integer() {
		if (!take(sizeof(T))) {
			return 0;
		}
		T value = 0;
		for (size_t i = 0; i < sizeof(T); i++) {
			value |= T(data[at++]) << (8 * i);
		}
		return value;
	}
	void u8(uint8_t &r_value) { r_value = get_u8(); }
	template <typename T>
	void integer(T &r_value) { r_value = get_integer<T>(); }
	void str(std::string &r_value) {
		const uint32_t length = get_integer<uint32_t>();
		if (!take(length)) {
			r_value.clear();
			return;
		}
		r_value.assign(reinterpret_cast<const char *>(data + at), length);
		at += length;
	}
	// Counts are bounded by the remaining data, so corrupt input cannot
	// request huge allocations.
	uint32_t count() {
		const uint32_t value = get_integer<uint32_t>();
		if (value > size - at) {
			failed = true;
			return 0;
		}
		return value;
	}
};

template <typename Ar, typename... Ts>
void io(Ar &r_ar, Ts &...r_fields);

struct DeclarationWriter : Writer {
	const Module &module;
	bool initializer = false;

	explicit DeclarationWriter(const Module &p_module) :
			module(p_module) {}
};

template <typename Ar, typename... Ts>
void file_only(Ar &r_ar, Ts &...r_fields) {
	if constexpr (!std::is_same_v<Ar, DeclarationWriter>) {
		io(r_ar, r_fields...);
	}
}

template <typename Ar, typename T>
void table(Ar &r_ar, T &r_table, uint32_t p_prefix) {
	if constexpr (std::is_same_v<Ar, DeclarationWriter>) {
		r_ar.integer(p_prefix);
		for (uint32_t i = 0; i < p_prefix; i++) {
			io(r_ar, r_table[i]);
		}
	} else {
		io(r_ar, r_table);
	}
}

void archive_initializer(DeclarationWriter &r_ar, const Module &p_module, const Function &p_function) {
	io(r_ar, p_function);
	for (size_t pc = 0; pc < p_function.code.size(); pc += instruction_length(p_function.code.data() + pc)) {
		if (Op(p_function.code[pc]) == Op::MAKE_LAMBDA && p_function.code[pc + 1] < p_module.functions.size()) {
			archive_initializer(r_ar, p_module, p_module.functions[p_function.code[pc + 1]]);
		}
	}
}

void declaration_functions(DeclarationWriter &r_ar, const Module &p_module) {
	const int32_t generated[] = { p_module.init_function, p_module.ready_function, p_module.static_init_function, p_module.constants_function, p_module.waiting_function, p_module.reflected_function };
	uint32_t count = 0;
	while (count < p_module.functions.size() && !p_module.functions[count].is_lambda && std::find(std::begin(generated), std::end(generated), int32_t(count)) == std::end(generated)) {
		count++;
	}
	table(r_ar, p_module.functions, count);
	r_ar.initializer = true;
	for (int32_t index : { p_module.init_function, p_module.ready_function }) {
		r_ar.u8(index >= 0);
		if (index >= 0) {
			archive_initializer(r_ar, p_module, p_module.functions[index]);
		}
	}
	r_ar.initializer = false;
}

template <typename Ar, typename T>
void archive(Ar &r_ar, T &r_value) {
	using V = std::remove_const_t<T>;
	if constexpr (std::is_same_v<V, uint8_t>) {
		r_ar.u8(r_value);
	} else if constexpr (std::is_same_v<V, bool>) {
		uint8_t raw = r_value ? 1 : 0;
		r_ar.u8(raw);
		if constexpr (Ar::reading) {
			r_value = raw != 0;
		}
	} else if constexpr (std::is_same_v<V, uint32_t> || std::is_same_v<V, uint64_t>) {
		r_ar.integer(r_value);
	} else if constexpr (std::is_same_v<V, int32_t> || std::is_same_v<V, int64_t>) {
		std::make_unsigned_t<V> raw = std::make_unsigned_t<V>(r_value);
		r_ar.integer(raw);
		if constexpr (Ar::reading) {
			r_value = V(raw);
		}
	} else if constexpr (std::is_same_v<V, double>) {
		uint64_t bits = 0;
		if constexpr (!Ar::reading) {
			std::memcpy(&bits, &r_value, sizeof(bits));
		}
		r_ar.integer(bits);
		if constexpr (Ar::reading) {
			std::memcpy(&r_value, &bits, sizeof(r_value));
		}
	} else if constexpr (std::is_same_v<V, std::string>) {
		r_ar.str(r_value);
	} else if constexpr (std::is_same_v<V, ValueType> || std::is_same_v<V, TypeKind>) {
		uint8_t raw = uint8_t(r_value);
		r_ar.u8(raw);
		if constexpr (Ar::reading) {
			if (raw >= uint8_t(V::Count)) {
				r_ar.failed = true;
				r_value = V(0);
			} else {
				r_value = V(raw);
			}
		}
	} else if constexpr (std::is_same_v<V, Slot>) {
		io(r_ar, r_value.name);
		if constexpr (std::is_same_v<Ar, DeclarationWriter>) {
			r_ar.str(type_key(r_ar.module.types, r_value.type));
			if (r_ar.initializer) {
				io(r_ar, r_value.offset);
			}
		} else {
			io(r_ar, r_value.type, r_value.offset, r_value.first_line, r_value.last_line);
		}
	} else if constexpr (std::is_same_v<V, ClassRef>) {
		io(r_ar, r_value.name, r_value.script, r_value.interface_name);
	} else if constexpr (std::is_same_v<V, FieldDesc>) {
		io(r_ar, r_value.name, r_value.type, r_value.keeps_none_key);
	} else if constexpr (std::is_same_v<V, EnumValueDesc>) {
		io(r_ar, r_value.name, r_value.value);
	} else if constexpr (std::is_same_v<V, TypeDesc>) {
		io(r_ar, r_value.kind, r_value.value, r_value.element, r_value.key, r_value.object, r_value.nullable, r_value.task_result, r_value.name, r_value.fields, r_value.values);
	} else if constexpr (std::is_same_v<V, Constant>) {
		io(r_ar, r_value.type, r_value.b, r_value.i, r_value.f, r_value.s, r_value.builtin, r_value.computed);
	} else if constexpr (std::is_same_v<V, Member>) {
		io(r_ar, r_value.name, r_value.type, r_value.offset);
		file_only(r_ar, r_value.line);
		io(r_ar, r_value.is_pub, r_value.is_export, r_value.is_onready, r_value.must_assign, r_value.is_late, r_value.setter, r_value.getter, r_value.hint, r_value.hint_string, r_value.export_class, r_value.export_key_class, r_value.usage, r_value.has_initial);
		file_only(r_ar, r_value.initial);
	} else if constexpr (std::is_same_v<V, SignalInfo>) {
		io(r_ar, r_value.name, r_value.is_pub, r_value.params);
	} else if constexpr (std::is_same_v<V, ExportGroup>) {
		io(r_ar, r_value.name, r_value.prefix, r_value.level, r_value.before_member);
	} else if constexpr (std::is_same_v<V, Rpc>) {
		io(r_ar, r_value.mode, r_value.transfer_mode, r_value.call_local, r_value.channel);
	} else if constexpr (std::is_same_v<V, Preset>) {
		io(r_ar, r_value.offset, r_value.bits);
	} else if constexpr (std::is_same_v<V, OtherMember>) {
		io(r_ar, r_value.object, r_value.property, r_value.field);
	} else if constexpr (std::is_same_v<V, Function>) {
		io(r_ar, r_value.name, r_value.is_inherited, r_value.base_signature, r_value.interface_signatures, r_value.params);
		if constexpr (std::is_same_v<Ar, DeclarationWriter>) {
			r_ar.integer(uint32_t(r_value.defaults.size()));
		} else {
			io(r_ar, r_value.defaults, r_value.given);
		}
		io(r_ar, r_value.is_vararg, r_value.is_async, r_value.is_static, r_value.result, r_value.is_pub, r_value.is_override, r_value.rpc, r_value.is_abstract, r_value.is_lambda, r_value.captures);
		file_only(r_ar, r_value.line);
		bool with_body = true;
		if constexpr (std::is_same_v<Ar, DeclarationWriter>) {
			with_body = r_ar.initializer;
		}
		if (with_body) {
			io(r_ar, r_value.frame_size, r_value.slots, r_value.presets, r_value.other_members);
			if constexpr (std::is_same_v<Ar, DeclarationWriter>) {
				std::vector<uint32_t> code = r_value.code;
				for (size_t pc = 0; pc < code.size(); pc += instruction_length(code.data() + pc)) {
					if (Op(code[pc]) == Op::LINE) {
						code[pc + 1] = 0;
					}
				}
				io(r_ar, code);
			} else {
				io(r_ar, r_value.code);
			}
		}
	} else if constexpr (std::is_same_v<V, TablePrefix>) {
		io(r_ar, r_value.types, r_value.constants, r_value.engine_calls, r_value.properties, r_value.utility_calls, r_value.operators, r_value.fields, r_value.constructors, r_value.builtin_methods, r_value.classes, r_value.method_calls);
	} else if constexpr (std::is_same_v<V, NamedConstant>) {
		io(r_ar, r_value.name, r_value.constant, r_value.is_pub, r_value.reflected);
	} else if constexpr (std::is_same_v<V, EngineCall>) {
		io(r_ar, r_value.method, r_value.result_type, r_value.static_class, r_value.owner, r_value.hash, r_value.params, r_value.defaults, r_value.return_type, r_value.returns_reference);
	} else if constexpr (std::is_same_v<V, PropertyAccess>) {
		io(r_ar, r_value.name, r_value.type, r_value.receiver);
	} else if constexpr (std::is_same_v<V, UtilityCall>) {
		io(r_ar, r_value.function, r_value.hash, r_value.is_vararg, r_value.params, r_value.return_type, r_value.result_type);
	} else if constexpr (std::is_same_v<V, OperatorCall>) {
		io(r_ar, r_value.op, r_value.left, r_value.right, r_value.result);
	} else if constexpr (std::is_same_v<V, FieldAccess>) {
		io(r_ar, r_value.base, r_value.name, r_value.type);
	} else if constexpr (std::is_same_v<V, ConstructorCall>) {
		io(r_ar, r_value.type, r_value.index, r_value.params);
	} else if constexpr (std::is_same_v<V, BuiltinMethodCall>) {
		io(r_ar, r_value.base, r_value.method, r_value.hash, r_value.is_vararg, r_value.is_const, r_value.is_static, r_value.checks_elements, r_value.filled_type, r_value.params, r_value.return_type, r_value.result_type);
	} else if constexpr (std::is_same_v<V, MethodCall>) {
		io(r_ar, r_value.method, r_value.params, r_value.defaults, r_value.is_vararg, r_value.is_async, r_value.result, r_value.static_class, r_value.receiver);
	} else if constexpr (std::is_same_v<V, Module>) {
		if constexpr (Ar::reading) {
			if (r_ar.depth > 64) {
				r_ar.failed = true;
				return;
			}
			r_ar.depth++;
		}
		file_only(r_ar, r_value.source_hash, r_value.compiler_id);
		io(r_ar, r_value.declarations_only, r_value.is_abstract, r_value.is_tool, r_value.global_name, r_value.base_class, r_value.base_script, r_value.inherited_members);
		const TablePrefix &prefix = r_value.init_tables;
		table(r_ar, r_value.types, prefix.types);
		io(r_ar, r_value.members, r_value.signals, r_value.groups, r_value.instance_size);
		if constexpr (std::is_same_v<Ar, DeclarationWriter>) {
			declaration_functions(r_ar, r_value);
		} else {
			io(r_ar, r_value.functions, r_value.init_function, r_value.ready_function);
		}
		io(r_ar, r_value.init_tables, r_value.parent_class);
		file_only(r_ar, r_value.parent_line);
		io(r_ar, r_value.statics, r_value.statics_size);
		file_only(r_ar, r_value.static_init_function, r_value.static_text);
		io(r_ar, r_value.static_unload);
		file_only(r_ar, r_value.constants_function, r_value.waiting_function, r_value.reflected_function);
		io(r_ar, r_value.named_constants);
		table(r_ar, r_value.constants, prefix.constants);
		table(r_ar, r_value.engine_calls, prefix.engine_calls);
		table(r_ar, r_value.properties, prefix.properties);
		table(r_ar, r_value.utility_calls, prefix.utility_calls);
		table(r_ar, r_value.operators, prefix.operators);
		table(r_ar, r_value.fields, prefix.fields);
		table(r_ar, r_value.constructors, prefix.constructors);
		table(r_ar, r_value.builtin_methods, prefix.builtin_methods);
		table(r_ar, r_value.classes, prefix.classes);
		table(r_ar, r_value.method_calls, prefix.method_calls);
		io(r_ar, r_value.interfaces, r_value.name, r_value.is_pub);
		file_only(r_ar, r_value.inner_classes);
		if constexpr (Ar::reading) {
			r_ar.depth--;
		}
	} else {
		if constexpr (Ar::reading) {
			r_value.resize(r_ar.count());
		} else {
			r_ar.integer(uint32_t(r_value.size()));
		}
		for (auto &item : r_value) {
			archive(r_ar, item);
		}
	}
}

template <typename Ar, typename... Ts>
void io(Ar &r_ar, Ts &...r_fields) {
	(archive(r_ar, r_fields), ...);
}

} // namespace

std::vector<uint8_t> serialize(const Module &p_module) {
	Writer w;
	for (uint8_t byte : MAGIC) {
		w.u8(byte);
	}
	w.integer(FORMAT_ID);
	archive(w, p_module);
	return w.data;
}

bool same_class_declarations(const Module &p_a, const Module &p_b) {
	if (p_a.declarations_only || p_b.declarations_only) {
		return false;
	}
	DeclarationWriter a(p_a);
	DeclarationWriter b(p_b);
	archive(a, p_a);
	archive(b, p_b);
	return a.data == b.data;
}

bool deserialize(const uint8_t *p_data, size_t p_size, Module &r_module, std::string &r_error) {
	Reader r(p_data, p_size);
	for (uint8_t byte : MAGIC) {
		if (r.get_u8() != byte) {
			r_error = "not a compiled Petrichor script";
			return false;
		}
	}
	if (r.get_integer<uint64_t>() != FORMAT_ID) {
		r_error = "compiled by a build of Petrichor with another bytecode format";
		return false;
	}
	Module module;
	archive(r, module);
	if (r.failed) {
		r_error = "truncated or corrupt compiled script";
		return false;
	}
	std::string problem;
	if (!verify(module, problem)) {
		r_error = "invalid compiled script: " + problem;
		return false;
	}
	r_module = std::move(module);
	return true;
}

std::string disassemble(const Module &p_module, const Function &p_function) {
	std::ostringstream out;
	for (const Preset &preset : p_function.presets) {
		out << "preset " << preset.offset << ' ' << preset.bits << '\n';
	}
	for (const OtherMember &member : p_function.other_members) {
		out << "other member " << member.object << ' ' << member.property << ' ' << member.field << '\n';
	}
	const std::vector<uint32_t> &code = p_function.code;
	size_t pc = 0;
	while (pc < code.size()) {
		const Op op = Op(code[pc]);
		out << pc << ": " << op_name(op);
		const int count = operand_count(op);
		if (count >= 0) {
			for (int i = 0; i < count; i++) {
				out << ' ' << code[pc + 1 + i];
			}
		} else {
			const uint32_t argc = code[pc + 4];
			out << ' ' << code[pc + 1] << ' ' << code[pc + 2] << ' ' << code[pc + 3] << ' ' << argc;
			for (uint32_t i = 0; i < argc; i++) {
				out << " (" << value_type_name(storage_of(p_module.types, code[pc + 5 + 2 * i])) << ' ' << code[pc + 6 + 2 * i] << ')';
			}
		}
		pc += instruction_length(code.data() + pc);
		out << '\n';
	}
	return out.str();
}

} // namespace petrichor::bytecode
