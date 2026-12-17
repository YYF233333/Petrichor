#include "runtime/values.h"

#include "runtime/load_cycles.h"
#include "runtime/method_callable.h"
#include "runtime/task.h"
#include "runtime/vm.h"

#include <godot_cpp/classes/object.hpp>
#include <godot_cpp/classes/project_settings.hpp>
#include <godot_cpp/classes/resource_loader.hpp>
#include <godot_cpp/classes/script.hpp>
#include <godot_cpp/godot.hpp>
#include <godot_cpp/templates/hashfuncs.hpp>
#include <godot_cpp/variant/callable.hpp>
#include <godot_cpp/variant/callable_custom.hpp>
#include <godot_cpp/variant/dictionary.hpp>
#include <godot_cpp/variant/utility_functions.hpp>

#include <algorithm>
#include <array>
#include <cmath>
#include <memory>
#include <mutex>
#include <new>
#include <optional>
#include <unordered_map>
#include <unordered_set>

using namespace godot;

namespace petrichor {

using bytecode::ValueType;

FastPaths fast_paths;

namespace {

// Slots that the engine's functions for each type do not handle.
bool is_variant_slot(ValueType p_type) {
	return p_type == ValueType::Object || p_type == ValueType::Variant || p_type == ValueType::Task;
}

/* Objects */

struct ObjectData {
	uint64_t id = 0;
	void *object = nullptr;
};

ObjectData &object_data(uint8_t *p_slot) {
	return *reinterpret_cast<ObjectData *>(p_slot);
}

const ObjectData &object_data(const uint8_t *p_slot) {
	return *reinterpret_cast<const ObjectData *>(p_slot);
}

bool holds_reference(const ObjectData &p_data) {
	return p_data.object && (p_data.id >> 63);
}

// Drops the reference the data holds, as a Variant with it would.
void release(const ObjectData &p_data) {
	if (holds_reference(p_data)) {
		ObjectView view(reinterpret_cast<const uint8_t *>(&p_data));
		gdextension_interface::variant_destroy(view.get()._native_ptr());
	}
}

// Holds the object of an OBJECT Variant, with a reference of its own.
void take_object(uint8_t *p_slot, const Variant &p_value) {
	const ObjectData old = object_data(p_slot);
	alignas(Variant) uint8_t copy[sizeof(Variant)];
	gdextension_interface::variant_new_copy(copy, p_value._native_ptr());
	std::memcpy(p_slot, copy + 8, sizeof(ObjectData));
	release(old);
}

void copy_object(uint8_t *p_dst, const uint8_t *p_src) {
	if (holds_reference(object_data(p_src))) {
		ObjectView view(p_src);
		take_object(p_dst, view.get());
		return;
	}
	const ObjectData old = object_data(p_dst);
	object_data(p_dst) = object_data(p_src);
	release(old);
}

// The engine's functions for one value type, on values in its own layout.
struct TypeOps {
	GDExtensionPtrConstructor construct = nullptr; // Without arguments.
	GDExtensionPtrConstructor copy = nullptr;
	// Null for types that own nothing (core/variant/variant_destruct.cpp:33-57).
	GDExtensionPtrDestructor destroy = nullptr;
	GDExtensionVariantFromTypeConstructorFunc to_variant = nullptr;
	GDExtensionTypeFromVariantConstructorFunc from_variant = nullptr;
	GDExtensionPtrOperatorEvaluator equal = nullptr; // With a value of the same type.
	GDExtensionPtrIndexedGetter get_indexed = nullptr;
	GDExtensionPtrIndexedSetter set_indexed = nullptr;
	GDExtensionVariantGetInternalPtrFunc internal = nullptr; // A packed array's, in its Variant.
	int64_t fixed_size = 0;
	uint32_t size = 0;
	bool zero_default = true; // The default value is all zero bytes.
};

// Function pointers only, so a plain global (godot-cpp values cannot be).
std::array<TypeOps, size_t(ValueType::Count)> type_ops;

const TypeOps &ops(ValueType p_type) {
	return type_ops[size_t(p_type)];
}

// A value whose default is not all zero bytes, made in zeroed memory; a packed
// array's Variant holds a new empty array.
void make_default(ValueType p_type, uint8_t *p_slot) {
	if (is_packed(p_type)) {
		gdextension_interface::variant_construct(GDExtensionVariantType(p_type), p_slot, nullptr, 0, nullptr);
	} else {
		ops(p_type).construct(p_slot, nullptr);
	}
}

// The engine's destructor of a value in its own layout, which a dead Array or
// Dictionary (bytecode::starts_dead()) does not reach: the engine's prints an
// error for a Dictionary (core/variant/dictionary.cpp:351-352, 779-781;
// ed1daf0). An Array's would return at once (core/variant/array.cpp:74-77),
// after a call that the test saves.
void destroy_native(ValueType p_type, uint8_t *p_slot) {
	if ((p_type == ValueType::Array || p_type == ValueType::Dictionary) && !*reinterpret_cast<void *const *>(p_slot)) {
		return;
	}
	ops(p_type).destroy(p_slot);
}

} // namespace

/* Boxes */

struct BoxType : std::enable_shared_from_this<BoxType> {
	std::vector<TypeImage> images; // The type and the types inside it, in their module's order.
	uint32_t index = 0; // Of the type.
	bool holds_containers = false; // Its values can hold an Array or a Dictionary.
	const TypeImage &type() const { return images[index]; }
};

namespace {

bool same_values(const TypeImage &p_type, const uint8_t *p_a, const uint8_t *p_b);
uint32_t hash_of(const TypeImage &p_type, const uint8_t *p_slot);

// The engine stops at this depth too (core/typedefs.h:242).
constexpr int MAX_DEPTH = 100;

// A value that holds itself through a container (spec §3.6) has no end to
// walk. Each walk into a box counts, and one past the depth at which the
// engine stops its own walks is a program error (§3.6). While a function of
// this language runs on the thread, the walk is left for the VM to report
// (walked_too_deep()), and every walk ends at once until then. A walk that
// the engine starts on its own gets the engine's error and the result it
// gives at that depth (core/variant/array.cpp:149-153, 195-199).
thread_local int box_depth = 0;
thread_local bool walk_failed = false;

void walked_past() {
	if (vm::stack().empty()) {
		ERR_PRINT("Max recursion reached");
	} else if (!walk_failed) {
		walk_failed = true;
		unasked_walks.fetch_add(1, std::memory_order_relaxed);
	}
}

class BoxLevel {
public:
	const bool too_deep;
	BoxLevel() :
			too_deep(++box_depth > MAX_DEPTH || walk_failed) {
		if (too_deep && !walk_failed) {
			walked_past();
		}
	}
	~BoxLevel() { box_depth--; }
	BoxLevel(const BoxLevel &) = delete;
	BoxLevel &operator=(const BoxLevel &) = delete;
};

class Box : public CallableCustom {
	std::unique_ptr<uint64_t[]> storage;
	// The registry lets go of its types when the library is unloaded, while
	// a container the engine has yet to free may still hold boxes.
	std::shared_ptr<const BoxType> holder;

	// The engine's has(), find(), erase(), `==` of containers and Dictionary
	// lookups reach it through hash_compare() and Callable's `==`
	// (core/variant/variant.cpp:3384-3388, core/variant/callable.cpp:263-286; 6b1d992).
	static bool equal(const CallableCustom *p_a, const CallableCustom *p_b) {
		const Box *a = static_cast<const Box *>(p_a);
		const Box *b = static_cast<const Box *>(p_b);
		const BoxLevel level;
		return a->type == b->type && (level.too_deep || same_values(a->type->type(), a->value(), b->value()));
	}
	static bool less(const CallableCustom *p_a, const CallableCustom *p_b) { return p_a < p_b; }

public:
	const BoxType *const type;
	const bool is_key;
	uint32_t hash_value = 0;

	Box(const BoxType *p_type, const uint8_t *p_value, bool p_key) :
			storage(new uint64_t[p_type->type().size / 8 + 1]), holder(p_type->shared_from_this()), type(p_type), is_key(p_key) {
		construct_value(type->type(), value());
		copy_value(type->type(), value(), p_value);
		// The engine asks once, when it makes the Callable; an element's box
		// is not hashed.
		hash_value = p_key ? hash_of(type->type(), value()) : uint32_t(uintptr_t(this) >> 4);
	}
	~Box() override { destroy_value(type->type(), value()); }
	uint8_t *value() const { return reinterpret_cast<uint8_t *>(storage.get()); }

	uint32_t hash() const override { return hash_value; }
	String get_as_text() const override {
		const BoxLevel level;
		return level.too_deep ? String("...") : value_text(type->type(), value(), Reader::Program);
	}
	CompareEqualFunc get_compare_equal_func() const override { return equal; }
	CompareLessFunc get_compare_less_func() const override { return less; }
	bool is_valid() const override { return false; }
	ObjectID get_object() const override { return ObjectID(); }
	void call(const Variant **, int, Variant &, GDExtensionCallError &r_call_error) const override { r_call_error.error = GDEXTENSION_CALL_ERROR_INVALID_METHOD; }
};

const Box *as_box(const Variant &p_value) {
	if (type_of(p_value) != Variant::CALLABLE) {
		return nullptr;
	}
	return dynamic_cast<const Box *>(reinterpret_cast<const Callable *>(data_of(p_value))->get_custom());
}

// One type for each type key, kept until the library is unloaded, so that
// boxes outlive the images that made them and boxes of one type made by two
// images are of the same type.
std::recursive_mutex box_mutex;
std::unordered_map<std::string, std::shared_ptr<BoxType>> *box_types = nullptr;

// Calls `p_fn` on each index of a type inside the type.
template <typename Fn>
void for_each_inner(bytecode::TypeDesc &r_type, Fn &&p_fn) {
	for (bytecode::FieldDesc &field : r_type.fields) {
		p_fn(field.type);
	}
	if (r_type.kind == bytecode::TypeKind::Option || r_type.kind == bytecode::TypeKind::Array || r_type.kind == bytecode::TypeKind::Dictionary) {
		p_fn(r_type.element);
	}
	if (r_type.kind == bytecode::TypeKind::Dictionary) {
		p_fn(r_type.key);
	}
}

// The type and the types inside it, in a table of their own in their order,
// which keeps the order the verifier checked; the type's index there.
uint32_t copy_types(const std::vector<bytecode::TypeDesc> &p_from, uint32_t p_type, std::vector<bytecode::TypeDesc> &r_to) {
	std::vector<uint32_t> copied(p_from.size(), UINT32_MAX);
	std::vector<uint32_t> pending = { p_type };
	copied[p_type] = 0;
	while (!pending.empty()) {
		bytecode::TypeDesc type = p_from[pending.back()];
		pending.pop_back();
		for_each_inner(type, [&](uint32_t p_inner) {
			if (copied[p_inner] == UINT32_MAX) {
				copied[p_inner] = 0;
				pending.push_back(p_inner);
			}
		});
	}
	for (uint32_t i = 0; i < p_from.size(); i++) {
		if (copied[i] != UINT32_MAX) {
			copied[i] = uint32_t(r_to.size());
			r_to.push_back(p_from[i]);
		}
	}
	for (bytecode::TypeDesc &type : r_to) {
		for_each_inner(type, [&](uint32_t &r_inner) { r_inner = copied[r_inner]; });
	}
	return copied[p_type];
}

bool holds_containers(const TypeImage &p_type) {
	if (p_type.kind == bytecode::TypeKind::Option) {
		return holds_containers(*p_type.element);
	}
	if (!p_type.fields.empty()) {
		return std::any_of(p_type.fields.begin(), p_type.fields.end(), [](const FieldImage &p_field) { return holds_containers(*p_field.type); });
	}
	return p_type.storage == ValueType::Array || p_type.storage == ValueType::Dictionary || p_type.storage == ValueType::Variant || is_packed(p_type.storage);
}

const BoxType *box_type(const std::vector<bytecode::TypeDesc> &p_types, uint32_t p_type) {
	// The function types share one, as a value of one goes as it is where
	// another is expected (spec §3.14), and calls check the signature.
	const std::string key = p_types[p_type].kind == bytecode::TypeKind::Value ? std::string("function") : bytecode::type_key(p_types, p_type);
	std::lock_guard<std::recursive_mutex> lock(box_mutex);
	if (!box_types) {
		box_types = new std::unordered_map<std::string, std::shared_ptr<BoxType>>();
	}
	const auto found = box_types->find(key);
	if (found != box_types->end()) {
		return found->second.get();
	}
	// Registered before its images, which may hold boxes of it.
	BoxType *box = box_types->emplace(key, std::make_shared<BoxType>()).first->second.get();
	std::vector<bytecode::TypeDesc> closure;
	box->index = copy_types(p_types, p_type, closure);
	box->images = type_images(closure);
	box->holds_containers = holds_containers(box->type());
	return box;
}

/* Diagnostics */

// The class_name of the file at the path, without loading it: from the
// declarations of its script when that is loaded, else from the project's
// global classes; empty for none.
std::string file_class(const String &p_file) {
	const Ref<Script> file = class_script(p_file, false);
	if (const ClassHandle declared = file.is_valid() ? declared_image(file) : nullptr) {
		return declared->file->classes[0].module.global_name;
	}
	const TypedArray<Dictionary> classes = ProjectSettings::get_singleton()->get_global_class_list();
	for (int64_t i = 0; i < classes.size(); i++) {
		const Dictionary entry = classes[i];
		if (String(entry.get("path", String())) == p_file) {
			return to_utf8(String(entry.get("class", String())));
		}
	}
	return std::string();
}

// A class of this language as `p_reader` reads its name: a diagnostic by
// class_label(), the program by its file's class_name and the names inside the
// file, or else by its path.
String class_text(const ClassImage &p_image, Reader p_reader) {
	if (p_reader == Reader::Diagnostic) {
		return class_label(p_image);
	}
	const std::string &global = p_image.file->classes[0].module.global_name;
	return global.empty() ? p_image.path : to_godot(bytecode::class_display_name(global, to_utf8(p_image.path)));
}

// A script as messages name it: one of this language as class_text() does,
// from its declarations, which know its file's class_name also once the
// file's script is freed; another by its class_name, or else by its path.
// Empty for a script without a path, as GDScript's inner classes are.
String script_name(const Ref<Script> &p_script, Reader p_reader) {
	if (p_script.is_null()) {
		return String();
	}
	if (const ClassHandle declared = declared_image(p_script)) {
		return class_text(*declared, p_reader);
	}
	const StringName global = p_script->get_global_name();
	return global.is_empty() ? script_path(p_script) : String(global);
}

// Objects of the engine class with the script, or with none. GDScript's inner
// classes have no path and no class_name to name them by (engine facts):
// "Node (a GDScript without a path)".
String objects_description(const StringName &p_class, const Ref<Script> &p_script, Reader p_reader) {
	if (p_script.is_null()) {
		return p_class;
	}
	const String name = script_name(p_script, p_reader);
	return name.is_empty() ? vformat("%s (a %s without a path)", p_class, p_script->get_class()) : name;
}

// An engine class, a class of this language or an interface, struct or enum
// ("script::Name") as `p_reader` reads its name. A class whose script is gone,
// as after a save that removed it, by its path.
String class_description(const StringName &p_class, const String &p_script, const String &p_interface, Reader p_reader) {
	if (!p_interface.is_empty() && p_reader == Reader::Diagnostic) {
		return to_godot(bytecode::error_name(file_class(p_interface.substr(0, p_interface.find("::"))), to_utf8(p_interface)));
	}
	if (!p_interface.is_empty()) {
		const int64_t split = p_interface.rfind("::");
		const Ref<Script> owner = load_resource(p_interface.substr(0, split));
		const String name = p_interface.substr(split + 2);
		return owner.is_valid() && !owner->get_global_name().is_empty() ? String(owner->get_global_name()) + "." + name : name;
	}
	if (!p_script.is_empty()) {
		const String name = script_name(class_script(p_script), p_reader);
		return !name.is_empty() ? name : (p_reader == Reader::Diagnostic ? class_path_label(p_script) : p_script);
	}
	return p_class;
}

// An element type of a container, or a Dictionary's key type.
String element_description(ValueType p_type, const StringName &p_class, const String &p_script, const String &p_interface, Reader p_reader) {
	return p_type == ValueType::Object ? class_description(p_class, p_script, p_interface, p_reader) : String(bytecode::value_type_name(p_type));
}

String type_description(ValueType p_type, const ValueCheck &p_check, Reader p_reader) {
	switch (p_type) {
		case ValueType::Object:
		case ValueType::Task: {
			const String name = class_description(p_check.class_name, p_check.script, p_check.interface, p_reader);
			return p_check.nullable ? name + String("?") : name;
		}
		case ValueType::Variant:
			return "Variant";
		case ValueType::Array:
			if (p_check.element == ValueType::Void) {
				return "Array";
			}
			return "Array[" + element_description(p_check.element, p_check.class_name, p_check.script, p_check.interface, p_reader) + "]";
		case ValueType::Dictionary:
			if (p_check.key == ValueType::Void) {
				return "Dictionary";
			}
			return "Dictionary[" + element_description(p_check.key, p_check.key_class_name, p_check.key_script, p_check.key_interface, p_reader) + ", " +
					element_description(p_check.element, p_check.class_name, p_check.script, p_check.interface, p_reader) + "]";
		default:
			return bytecode::value_type_name(p_type);
	}
}

// How the engine types a container's elements, or a Dictionary's keys.
String typed_description(int64_t p_builtin, const StringName &p_class, const Variant &p_script, Reader p_reader) {
	return p_builtin == Variant::OBJECT ? objects_description(p_class, p_script, p_reader) : Variant::get_type_name(Variant::Type(p_builtin));
}

} // namespace

String class_path_label(const String &p_path) {
	return to_godot(bytecode::error_name(file_class(p_path.substr(0, p_path.find("::"))), to_utf8(p_path)));
}

String describe_value(const Variant &p_value, Reader p_reader) {
	if (is_none(p_value)) {
		return "None";
	}
	if (type_of(p_value) == Variant::CALLABLE && Callable(p_value).is_null()) {
		return "a null Callable";
	}
	if (const Box *box = as_box(p_value)) {
		return type_description(box->type->type(), p_reader);
	}
	if (type_of(p_value) == Variant::OBJECT) {
		const Object *object = p_value.get_validated_object();
		return object ? objects_description(object->get_class(), object->get_script(), p_reader) : String("a freed object");
	}
	if (type_of(p_value) == Variant::ARRAY) {
		const Array array = p_value;
		if (!array.is_typed()) {
			return "Array";
		}
		return "Array[" + typed_description(array.get_typed_builtin(), array.get_typed_class_name(), array.get_typed_script(), p_reader) + "]";
	}
	if (type_of(p_value) == Variant::DICTIONARY) {
		const Dictionary dictionary = p_value;
		if (!dictionary.is_typed()) {
			return "Dictionary";
		}
		return "Dictionary[" + typed_description(dictionary.get_typed_key_builtin(), dictionary.get_typed_key_class_name(), dictionary.get_typed_key_script(), p_reader) + ", " +
				typed_description(dictionary.get_typed_value_builtin(), dictionary.get_typed_value_class_name(), dictionary.get_typed_value_script(), p_reader) + "]";
	}
	return Variant::get_type_name(p_value.get_type());
}

namespace {

// A container typed as the engine types it, with the element type, and with
// the class and script of object elements (spec §3.8); a container does not
// vary with its element type (§3.14). A script without a path, such as one of
// GDScript's inner classes, is a script all the same.
bool exactly_typed(int64_t p_builtin, const StringName &p_class, const Variant &p_script, ValueType p_type, const StringName &p_want_class, const String &p_want_script) {
	return p_builtin == int64_t(variant_type(p_type)) && (p_type != ValueType::Object || (p_class == p_want_class && (p_want_script.is_empty() ? !p_script.booleanize() : script_path(p_script) == p_want_script)));
}

// The engine types containers by class or script only: an element of an
// interface type is checked one by one. A freed or null element is the
// reader's to report (spec §3.8).
bool implements(const Variant &p_element, const String &p_interface) {
	return p_interface.is_empty() || !p_element.booleanize() || implements_interface(p_element, p_interface);
}

// The implicit conversions of spec §3.14: int to float, the integer vectors and
// Rect2i to their float counterparts, String to and from StringName and
// NodePath.
bool converts(Variant::Type p_have, Variant::Type p_want) {
	switch (p_want) {
		case Variant::FLOAT:
			return p_have == Variant::INT;
		case Variant::VECTOR2:
			return p_have == Variant::VECTOR2I;
		case Variant::VECTOR3:
			return p_have == Variant::VECTOR3I;
		case Variant::VECTOR4:
			return p_have == Variant::VECTOR4I;
		case Variant::RECT2:
			return p_have == Variant::RECT2I;
		case Variant::STRING:
			return p_have == Variant::STRING_NAME || p_have == Variant::NODE_PATH;
		case Variant::STRING_NAME:
		case Variant::NODE_PATH:
			return p_have == Variant::STRING;
		default:
			return false;
	}
}

} // namespace

void init_values() {
	String error;
	if (!check_value_sizes(error)) {
		return;
	}
	for (uint32_t i = 0; i < uint32_t(ValueType::Count); i++) {
		const ValueType type = ValueType(i);
		TypeOps &entry = type_ops[i];
		entry.size = bytecode::value_size(type);
		if (type == ValueType::Void || is_variant_slot(type)) {
			continue; // A NIL Variant and None are all zero bytes.
		}
		const GDExtensionVariantType engine_type = GDExtensionVariantType(i);
		// Constructor 0 takes no arguments and 1 copies, for every built-in type.
		entry.construct = gdextension_interface::variant_get_ptr_constructor(engine_type, 0);
		entry.copy = gdextension_interface::variant_get_ptr_constructor(engine_type, 1);
		entry.destroy = gdextension_interface::variant_get_ptr_destructor(engine_type);
		entry.to_variant = gdextension_interface::get_variant_from_type_constructor(engine_type);
		entry.from_variant = gdextension_interface::get_variant_to_type_constructor(engine_type);
		entry.equal = gdextension_interface::variant_get_ptr_operator_evaluator(GDEXTENSION_VARIANT_OP_EQUAL, engine_type, engine_type);
		entry.get_indexed = gdextension_interface::variant_get_ptr_indexed_getter(engine_type);
		entry.set_indexed = gdextension_interface::variant_get_ptr_indexed_setter(engine_type);
		// Asked of the engine rather than listed: Basis and Color, say, are not zero.
		alignas(16) uint8_t probe[LARGEST_VALUE] = {};
		entry.construct(probe, nullptr);
		for (uint32_t b = 0; b < entry.size; b++) {
			entry.zero_default = entry.zero_default && probe[b] == 0;
		}
		if (is_packed(type)) {
			entry.internal = gdextension_interface::variant_get_ptr_internal_getter(engine_type);
			entry.zero_default = false;
		}
		// The bounds that the pointer getter and setter check only in debug
		// builds (core/variant/variant_setget.cpp:484-656; ed1daf0).
		if (bytecode::fixed_element(type) != ValueType::Void) {
			Variant value;
			entry.to_variant(value._native_ptr(), probe);
			GDExtensionBool valid = true;
			GDExtensionBool oob = false;
			while (!oob) {
				Variant part;
				gdextension_interface::variant_get_indexed(value._native_ptr(), entry.fixed_size, part._native_ptr(), &valid, &oob);
				entry.fixed_size += oob ? 0 : 1;
			}
		}
		if (entry.destroy) {
			entry.destroy(probe);
		}
	}
}

void construct_value(ValueType p_type, uint8_t *p_slot) {
	std::memset(p_slot, 0, bytecode::slot_size(p_type));
	if (!ops(p_type).zero_default) {
		make_default(p_type, p_slot);
	}
}

void destroy_value(ValueType p_type, uint8_t *p_slot) {
	if (p_type == ValueType::Object) {
		release(object_data(p_slot));
		object_data(p_slot) = ObjectData();
	} else if (p_type == ValueType::Variant || is_packed(p_type)) {
		// The engine destroys nothing of these (core/variant/variant.h:268-272, 314-319).
		if (type_of(variant_at(p_slot)) > Variant::FLOAT) {
			variant_at(p_slot).~Variant();
		}
	} else if (p_type == ValueType::Task) {
		task_at(p_slot) = TaskRef();
	} else if (ops(p_type).destroy) {
		destroy_native(p_type, p_slot);
	}
}

ObjectView::ObjectView(const uint8_t *p_slot) {
	if (p_slot && object_data(p_slot).object) {
		*reinterpret_cast<int32_t *>(bytes) = Variant::OBJECT;
		std::memcpy(bytes + 8, p_slot, sizeof(ObjectData));
	}
}

void set_object(uint8_t *p_slot, const Variant &p_value) {
	if (is_none(p_value) || type_of(p_value) != Variant::OBJECT) {
		destroy_value(ValueType::Object, p_slot);
	} else {
		take_object(p_slot, p_value);
	}
}

void take_returned_object(uint8_t *p_slot, void *p_object, bool p_with_reference) {
	const ObjectData old = object_data(p_slot);
	if (p_with_reference || !p_object) {
		object_data(p_slot) = p_object ? ObjectData{ uint64_t(gdextension_interface::object_get_instance_id(p_object)), p_object } : ObjectData();
	} else {
		// As a Variant holds it (core/variant/variant.cpp:1094-1114).
		static const GDExtensionVariantFromTypeConstructorFunc from_object = gdextension_interface::get_variant_from_type_constructor(GDEXTENSION_VARIANT_TYPE_OBJECT);
		alignas(Variant) uint8_t value[sizeof(Variant)];
		from_object(value, &p_object);
		std::memcpy(p_slot, value + 8, sizeof(ObjectData));
	}
	release(old);
}

bool is_none_object(const uint8_t *p_slot) {
	return !object_data(p_slot).object;
}

// A number for each layout or type key, the same in every image.
static uint32_t key_id(const std::string &p_key) {
	static std::mutex mutex;
	static std::unordered_map<std::string, uint32_t> ids;
	std::lock_guard<std::mutex> lock(mutex);
	return ids.emplace(p_key, uint32_t(ids.size())).first->second;
}

std::vector<TypeImage> type_images(const std::vector<bytecode::TypeDesc> &p_types) {
	// A container's element may come after it (bytecode/module.h).
	std::vector<TypeImage> images(p_types.size());
	for (uint32_t i = 0; i < p_types.size(); i++) {
		const bytecode::TypeDesc &type = p_types[i];
		TypeImage &image = images[i];
		image.kind = type.kind;
		image.storage = bytecode::storage_of(p_types, i);
		image.element = type.kind == bytecode::TypeKind::Option ? &images[type.element] : nullptr;
		image.size = bytecode::type_size(p_types, i);
		image.layout = key_id(bytecode::layout_key(p_types, i));
		image.type_id = key_id(bytecode::type_key(p_types, i));
		image.result_key = bytecode::task_result_key(p_types, i);
		ValueCheck &check = image.check;
		const bool container = type.kind == bytecode::TypeKind::Array || type.kind == bytecode::TypeKind::Dictionary;
		// The class of an object, or of the objects in a container, whose tasks
		// are boxes.
		const auto class_of = [&](uint32_t p_object, StringName &r_class, String &r_script, String &r_interface) {
			const bytecode::TypeDesc &object = p_types[p_object];
			if (object.kind == bytecode::TypeKind::Object && !(container && bytecode::is_boxed(p_types, p_object))) {
				r_class = to_godot(object.object.name);
				if (object.object.interface_name.empty()) {
					r_script = to_godot(object.object.script);
				} else {
					r_interface = to_godot(object.object.script + "::" + object.object.interface_name);
				}
			}
		};
		class_of(container ? type.element : i, check.class_name, check.script, check.interface);
		check.task_result = type.task_result;
		const bool function = type.kind == bytecode::TypeKind::Value && type.value == ValueType::Callable && !type.name.empty();
		check.nullable = (type.kind != bytecode::TypeKind::Object && !function) || type.nullable;
		if (function) {
			image.name = to_godot(type.name);
		}
		// How the engine types a container's elements or keys: Callable for boxes.
		const auto kept_as = [&](uint32_t p_type) {
			return bytecode::is_boxed(p_types, p_type) ? ValueType::Callable : bytecode::storage_of(p_types, p_type);
		};
		if (container) {
			check.element = kept_as(type.element);
			image.item = &images[type.element];
		}
		if (type.kind == bytecode::TypeKind::Dictionary) {
			check.key = kept_as(type.key);
			class_of(type.key, check.key_class_name, check.key_script, check.key_interface);
			image.key = &images[type.key];
		}
		if (bytecode::is_boxed(p_types, i)) {
			image.box = box_type(p_types, i);
		}
		if (bytecode::has_fields(p_types, i)) {
			image.name = to_godot(type.name);
			image.arguments = bytecode::is_arguments(type);
			const std::vector<uint32_t> offsets = bytecode::field_offsets(p_types, i);
			for (size_t f = 0; f < type.fields.size(); f++) {
				const bytecode::TypeDesc &field = p_types[type.fields[f].type];
				const bool optional = field.kind == bytecode::TypeKind::Option || (field.kind == bytecode::TypeKind::Object && field.nullable);
				image.fields.push_back({ to_godot(type.fields[f].name), &images[type.fields[f].type], offsets[f], optional, type.fields[f].keeps_none_key });
			}
		}
		if (type.kind == bytecode::TypeKind::PayloadEnum) {
			int64_t first = 1;
			for (const bytecode::EnumValueDesc &value : type.values) {
				image.enum_values.push_back(first);
				image.enum_declared.push_back({ to_godot(value.name), value.value });
				first += value.value;
			}
		}
		if (type.kind == bytecode::TypeKind::Enum) {
			image.name = to_godot(type.name);
			// The engine gives values outside its enums, such as a Key with the
			// bits of modifiers (core/input/input_event.cpp:394-396; ed1daf0).
			image.enum_checked = type.name.find("::") != std::string::npos;
			for (const bytecode::EnumValueDesc &value : type.values) {
				image.enum_values.push_back(value.value);
				image.enum_declared.push_back({ to_godot(value.name), value.value });
			}
			std::sort(image.enum_values.begin(), image.enum_values.end());
		}
		// The fields of a type and the T of T? come before it (bytecode/verify.cpp).
		image.may_hold_packed = is_packed(image.storage) || image.storage == ValueType::Variant || (image.element && image.element->may_hold_packed) ||
				std::any_of(image.fields.begin(), image.fields.end(), [](const FieldImage &p_field) { return p_field.type->may_hold_packed; });
		image.holds_references = bytecode::holds_references(p_types, i);
	}
	return images;
}

/* Values by their type */

static bool is_option(const TypeImage &p_type) {
	return p_type.kind == bytecode::TypeKind::Option;
}

// A struct or a PayloadEnum, whose fields are slots inside its slot.
static bool is_struct(const TypeImage &p_type) {
	return p_type.kind == bytecode::TypeKind::Struct || p_type.kind == bytecode::TypeKind::PayloadEnum;
}

static bool is_payload_enum(const TypeImage &p_type) {
	return p_type.kind == bytecode::TypeKind::PayloadEnum;
}

// A function type, named as errors write it; a Callable has no name.
static bool is_function(const TypeImage &p_type) {
	return p_type.storage == ValueType::Callable && !p_type.name.is_empty();
}

// Result[T, E] (spec §3.5) and Settled[T] (§9.2), which no script declares.
static bool is_result(const TypeImage &p_type) {
	return is_payload_enum(p_type) && p_type.name == "Result";
}

static bool is_settled(const TypeImage &p_type) {
	return is_payload_enum(p_type) && p_type.name == "Settled";
}

// The key of an encoded PayloadEnum that names its variant (spec §10.1).
static const char *const VARIANT_KEY = "$variant";

static uint64_t &tag(uint8_t *p_slot) {
	return *reinterpret_cast<uint64_t *>(p_slot);
}

static uint64_t tag(const uint8_t *p_slot) {
	return *reinterpret_cast<const uint64_t *>(p_slot);
}

// Calls `p_fn` on the fields that the value of a struct or a PayloadEnum
// holds, while it returns true: a struct's every field, a PayloadEnum's index
// of its variant and that variant's fields; the others hold their defaults.
template <typename Fn>
static bool all_held_fields(const TypeImage &p_type, const uint8_t *p_slot, Fn &&p_fn) {
	size_t first = 0;
	size_t end = p_type.fields.size();
	if (is_payload_enum(p_type)) {
		if (!p_fn(p_type.fields[0])) {
			return false;
		}
		const size_t variant = size_t(tag(p_slot));
		first = size_t(p_type.enum_values[variant]);
		end = first + size_t(p_type.enum_declared[variant].second);
	}
	for (size_t i = first; i < end; i++) {
		if (!p_fn(p_type.fields[i])) {
			return false;
		}
	}
	return true;
}

template <typename Fn>
static void for_each_slot_leaf(const TypeImage &p_type, uint32_t p_offset, Fn &&p_fn) {
	if (is_option(p_type)) {
		for_each_slot_leaf(*p_type.element, p_offset + 8, p_fn);
	} else if (is_struct(p_type)) {
		for (const FieldImage &field : p_type.fields) {
			for_each_slot_leaf(*field.type, p_offset + field.offset, p_fn);
		}
	} else {
		p_fn(p_type.storage, p_offset);
	}
}

template <typename Ptr, typename Fn>
static void for_each_active_leaf(const TypeImage &p_type, Ptr *p_slot, Fn &&p_fn) {
	if (is_option(p_type)) {
		if (tag(p_slot)) {
			for_each_active_leaf(*p_type.element, p_slot + 8, p_fn);
		}
	} else if (is_struct(p_type)) {
		all_held_fields(p_type, p_slot, [&](const FieldImage &p_field) {
			for_each_active_leaf(*p_field.type, p_slot + p_field.offset, p_fn);
			return true;
		});
	} else {
		p_fn(p_type.storage, p_slot);
	}
}

void SlotLayout::add(uint32_t p_offset, const TypeImage &p_type) {
	for_each_slot_leaf(p_type, p_offset, [&](ValueType p_storage, uint32_t p_at) {
		if (!ops(p_storage).zero_default) {
			constructed.emplace_back(p_at, p_storage);
		}
		if (is_variant_slot(p_storage) || ops(p_storage).destroy) {
			destroyed.emplace_back(p_at, p_storage);
		}
	});
}

void construct_value(const TypeImage &p_type, uint8_t *p_slot, bool p_dead) {
	std::memset(p_slot, 0, p_type.size);
	for_each_slot_leaf(p_type, 0, [&](ValueType p_storage, uint32_t p_offset) {
		if (!ops(p_storage).zero_default && !(p_dead && bytecode::starts_dead(p_storage))) {
			make_default(p_storage, p_slot + p_offset);
		}
	});
}

bool is_dead(const TypeImage &p_type, const uint8_t *p_slot) {
	bool dead = false;
	for_each_slot_leaf(p_type, 0, [&](ValueType p_storage, uint32_t p_offset) {
		// A live packed array's Variant has its type there.
		dead = dead || (bytecode::starts_dead(p_storage) && !*reinterpret_cast<const uint64_t *>(p_slot + p_offset));
	});
	return dead;
}

void destroy_value(const TypeImage &p_type, uint8_t *p_slot) {
	for_each_slot_leaf(p_type, 0, [&](ValueType p_storage, uint32_t p_offset) { destroy_value(p_storage, p_slot + p_offset); });
}

void clear_value(const TypeImage &p_type, uint8_t *p_slot, bool p_dead) {
	// The value moves out first, as the engine's values can be moved by their
	// bytes. A destructor that stops at a breakpoint then shows the slot
	// already cleared, not half destroyed.
	alignas(16) uint8_t small[64];
	std::unique_ptr<uint8_t[]> large(p_type.size > sizeof(small) ? new uint8_t[p_type.size] : nullptr);
	uint8_t *old = large ? large.get() : small;
	std::memcpy(old, p_slot, p_type.size);
	construct_value(p_type, p_slot, p_dead);
	destroy_value(p_type, old);
}

void copy_value(const TypeImage &p_type, uint8_t *p_dst, const uint8_t *p_src) {
	if (is_option(p_type)) {
		tag(p_dst) = tag(p_src);
		copy_value(*p_type.element, p_dst + 8, p_src + 8);
	} else if (is_struct(p_type)) {
		for (const FieldImage &field : p_type.fields) {
			copy_value(*field.type, p_dst + field.offset, p_src + field.offset);
		}
	} else {
		copy_value(p_type.storage, p_dst, p_src);
	}
}

// Each value is returned as it is made, not moved: godot-cpp's move swaps
// the bytes in wide pieces, which stall on a Variant just written field by
// field (thirdparty/godot-cpp/src/variant/variant.cpp:90-92).
Variant to_variant(const TypeImage &p_type, const uint8_t *p_slot) {
	if (is_option(p_type) && !tag(p_slot)) {
		return Variant(); // None is NIL (spec §10.1).
	}
	if (is_option(p_type)) {
		return to_variant(*p_type.element, p_slot + 8);
	}
	if (is_struct(p_type)) {
		return encode(p_type, p_slot);
	}
	return to_variant(p_type.storage, p_slot);
}

Variant encode_variant(const TypeImage &p_type, size_t p_variant, const std::vector<Variant> &p_fields) {
	Dictionary encoded;
	encoded[VARIANT_KEY] = p_type.enum_declared[p_variant].first;
	size_t field = 1;
	for (size_t v = 0; v < p_variant; v++) {
		field += size_t(p_type.enum_declared[v].second);
	}
	for (const Variant &value : p_fields) {
		const FieldImage &image = p_type.fields[field++];
		if (!image.optional || !is_none(value)) {
			encoded[image.name] = value;
		}
	}
	return encoded;
}

// A key or an element as spec §10.1 encodes it, out of its box.
static Variant encode_kept(const TypeImage &p_type, const Variant &p_value) {
	const uint8_t *value = opened(p_type, p_value);
	if (!value) {
		return p_value;
	}
	const BoxLevel level;
	const Variant encoded = level.too_deep ? Variant() : encode(p_type, value);
	// A walk too deep leaves the engine nothing deep to walk in turn.
	return walk_failed ? Variant() : encoded;
}

Variant encode(const TypeImage &p_type, const uint8_t *p_slot) {
	if (is_option(p_type)) {
		return tag(p_slot) ? encode(*p_type.element, p_slot + 8) : Variant();
	}
	if (p_type.arguments) {
		Array encoded;
		for (const FieldImage &field : p_type.fields) {
			encoded.push_back(encode(*field.type, p_slot + field.offset));
		}
		return encoded;
	}
	if (is_struct(p_type)) {
		// A PayloadEnum names its variant by the reserved key (spec §3.7). A T?
		// field that is None has no key, unless its default is not None (§3.6).
		Dictionary encoded;
		all_held_fields(p_type, p_slot, [&](const FieldImage &p_field) {
			if (is_payload_enum(p_type) && &p_field == &p_type.fields[0]) {
				encoded[VARIANT_KEY] = p_type.enum_declared[tag(p_slot)].first;
				return true;
			}
			const uint8_t *field = p_slot + p_field.offset;
			Variant value = encode(*p_field.type, field);
			const bool none = is_option(*p_field.type) ? !tag(field) : is_none(value);
			if (!p_field.optional || p_field.keeps_none_key || !none) {
				encoded[p_field.name] = value;
			}
			return true;
		});
		return encoded;
	}
	if (p_type.box && p_type.storage == ValueType::Array) {
		const Array &array = *reinterpret_cast<const Array *>(p_slot);
		Array encoded;
		for (int64_t i = 0; i < array.size(); i++) {
			encoded.push_back(encode_kept(*p_type.item, array[i]));
		}
		return encoded;
	}
	if (p_type.box && p_type.storage == ValueType::Dictionary) {
		const Dictionary &dictionary = *reinterpret_cast<const Dictionary *>(p_slot);
		const Array keys = dictionary.keys();
		Dictionary encoded;
		for (int64_t i = 0; i < keys.size(); i++) {
			encoded[encode_kept(*p_type.key, keys[i])] = encode_kept(*p_type.item, dictionary[keys[i]]);
		}
		return encoded;
	}
	// A T? keeps a freed object, as a value converted to Variant does (spec §3.3).
	return to_variant(p_type.storage, p_slot);
}

static bool decode_container(const TypeImage &p_type, const Variant &p_value, uint8_t *p_slot);
static String found_description(ValueType p_type, const Variant &p_value, const ValueCheck &p_check, Reader p_reader);
static String described(const TypeImage &p_type, const Variant &p_value, bool p_decoding, Reader p_reader);

// A float that is exactly an integer within its range, as the engine parses
// every number in JSON (spec §10.8).
static bool whole_float(const Variant &p_value, int64_t &r_int) {
	if (type_of(p_value) != Variant::FLOAT) {
		return false;
	}
	const double value = p_value;
	if (!(value >= -9223372036854775808.0 && value < 9223372036854775808.0) || value != double(int64_t(value))) {
		return false;
	}
	r_int = int64_t(value);
	return true;
}

// As `T.try_from` decodes a field (spec §5.3): an int or an enum without
// payloads also from a whole float.
static bool decode_field(const TypeImage &p_type, const Variant &p_value, uint8_t *p_slot, bool p_check) {
	if (is_option(p_type) && !is_none(p_value)) {
		if (!decode_field(*p_type.element, p_value, p_slot + 8, p_check)) {
			return false;
		}
		tag(p_slot) = 1;
		return true;
	}
	if (p_type.storage == ValueType::Int && type_of(p_value) == Variant::FLOAT) {
		int64_t whole = 0;
		return whole_float(p_value, whole) && from_variant(p_type, whole, p_slot, p_check);
	}
	if (p_type.item && !from_variant(p_type, p_value, p_slot, true)) {
		return decode_container(p_type, p_value, p_slot);
	}
	return from_variant(p_type, p_value, p_slot, p_check);
}

// A key or an element decoded as a container keeps it.
static bool decode_kept(const TypeImage &p_type, const Variant &p_value, bool p_key, Variant &r_kept) {
	ValueBuffer value(p_type);
	const BoxLevel level;
	if (level.too_deep || !decode_field(p_type, p_value, value.data, true)) {
		return false;
	}
	r_kept = p_type.box ? make_box(p_type, value.data, p_key) : to_variant(p_type, value.data);
	return true;
}

// A new container of the type from an engine container typed otherwise, each
// key and element decoded, as JSON, say, gives untyped ones (spec §3.6).
static bool decode_container(const TypeImage &p_type, const Variant &p_value, uint8_t *p_slot) {
	if (p_type.storage == ValueType::Array && type_of(p_value) == Variant::ARRAY) {
		const Array source = p_value;
		Array decoded;
		String error;
		if (!typed_array(p_type.check.element, p_type.check.class_name, p_type.check.script, decoded, error)) {
			return false;
		}
		for (int64_t i = 0; i < source.size(); i++) {
			Variant element;
			if (!decode_kept(*p_type.item, source[i], false, element)) {
				return false;
			}
			decoded.push_back(element);
		}
		*reinterpret_cast<Array *>(p_slot) = decoded;
		return true;
	}
	if (p_type.storage == ValueType::Dictionary && type_of(p_value) == Variant::DICTIONARY) {
		const Dictionary source = p_value;
		const Array keys = source.keys();
		Dictionary decoded;
		String error;
		if (!typed_dictionary(p_type.check, decoded, error)) {
			return false;
		}
		for (int64_t i = 0; i < keys.size(); i++) {
			Variant key;
			Variant value;
			if (!decode_kept(*p_type.key, keys[i], true, key) || !decode_kept(*p_type.item, source[keys[i]], false, value)) {
				return false;
			}
			decoded[frozen_copy(key)] = value;
		}
		// Also into a dead slot, which godot-cpp's assignment would destroy
		// (destroy_native()).
		copy_value(ValueType::Dictionary, p_slot, static_cast<const uint8_t *>(decoded._native_ptr()));
		return true;
	}
	return false;
}

// The variant that an encoded PayloadEnum names, or -1 (spec §10.1).
static int64_t encoded_variant(const TypeImage &p_type, const Dictionary &p_encoded) {
	const Variant name = p_encoded.get(VARIANT_KEY, Variant());
	if (type_of(name) == Variant::STRING || type_of(name) == Variant::STRING_NAME) {
		for (size_t i = 0; i < p_type.enum_declared.size(); i++) {
			if (p_type.enum_declared[i].first == String(name)) {
				return int64_t(i);
			}
		}
	}
	return -1;
}

// While a mismatch is described by decoding again, a field left out only has
// to have a default, so that no default runs twice. The defaults computed on
// this thread that ended in a program error tell such a decoding from a
// mismatch.
static thread_local bool describing = false;
static thread_local uint64_t defaults_failed = 0;

// A struct's field left out takes its default, which the function
// "@Struct.field" of the struct's class computes, as for a construction that
// leaves it out, and a T? field without one None (spec §3.6). A variant's
// fields have none (§3.7).
static bool decode_default(const TypeImage &p_type, const FieldImage &p_field, uint8_t *p_slot) {
	const int64_t at = p_type.name.rfind("::");
	const ClassHandle image = is_payload_enum(p_type) ? nullptr : script_image(p_type.name.substr(0, at));
	const int index = image ? image->find_function("@" + p_type.name.substr(at + 2) + "." + p_field.name) : -1;
	if (index < 0) {
		return p_field.optional && from_variant(*p_field.type, Variant(), p_slot, false);
	}
	if (describing) {
		return true;
	}
	GDExtensionCallError error;
	bool failed = false;
	const Variant value = vm::invoke_engine(image, index, InstanceContext(), nullptr, 0, error, &failed);
	if (failed) {
		defaults_failed++;
		return false;
	}
	return error.error == GDEXTENSION_CALL_OK && decode_field(*p_field.type, value, p_slot, true);
}

// Decodes the fields that the encoded struct, or the variant whose index is
// already in the slot, holds; false at the first that does not decode, which
// goes in `r_failed`.
static bool decode_fields(const TypeImage &p_type, const Dictionary &p_encoded, uint8_t *p_slot, bool p_check, const FieldImage **r_failed = nullptr) {
	return all_held_fields(p_type, p_slot, [&](const FieldImage &p_field) {
		if (is_payload_enum(p_type) && &p_field == &p_type.fields[0]) {
			return true;
		}
		if (p_encoded.has(p_field.name) ? decode_field(*p_field.type, p_encoded[p_field.name], p_slot + p_field.offset, p_check) : decode_default(p_type, p_field, p_slot + p_field.offset)) {
			return true;
		}
		if (r_failed) {
			*r_failed = &p_field;
		}
		return false;
	});
}

// Whether the type of the keys or elements of a container needs a look at
// each, the engine typing them as Callable or one level deep (spec §3.8).
static bool checked_one_by_one(const TypeImage &p_type) {
	return p_type.box || p_type.kind == bytecode::TypeKind::Array || p_type.kind == bytecode::TypeKind::Dictionary;
}

// As the element would be read out (from_variant()): a box of the type, or a
// Callable that the engine passes where a function type is expected, of
// unknown signature until it is called (spec §3.11); not a box of another
// type (§3.14).
static bool kept_fits(const TypeImage &p_type, const Variant &p_value) {
	if (p_type.box && opened(p_type, p_value)) {
		return true;
	}
	ValueBuffer value(p_type);
	return from_variant(p_type, p_value, value.data, true);
}

// The keys and elements of a container the engine has typed as the type says.
static int64_t misfit_element(const TypeImage &p_type, const Variant &p_value) {
	const bool keys = p_type.key && checked_one_by_one(*p_type.key);
	const bool items = checked_one_by_one(*p_type.item);
	if (type_of(p_value) == Variant::ARRAY && items) {
		const Array &array = *reinterpret_cast<const Array *>(data_of(p_value));
		for (int64_t i = 0; i < array.size(); i++) {
			if (!kept_fits(*p_type.item, array[i])) {
				return i;
			}
		}
	}
	if (type_of(p_value) == Variant::DICTIONARY && (keys || items)) {
		const Dictionary &dictionary = *reinterpret_cast<const Dictionary *>(data_of(p_value));
		const Array all = dictionary.keys();
		for (int64_t i = 0; i < all.size(); i++) {
			if ((keys && !kept_fits(*p_type.key, all[i])) || (items && !kept_fits(*p_type.item, dictionary[all[i]]))) {
				return i;
			}
		}
	}
	return -1;
}

bool from_variant(const TypeImage &p_type, const Variant &p_value, uint8_t *p_slot, bool p_check) {
	if (const uint8_t *value = opened(p_type, p_value)) {
		copy_value(p_type, p_slot, value);
		// A key keeps its packed arrays to itself (spec §3.8).
		if (p_type.may_hold_packed && holds_packed(p_type, p_slot) && as_box(p_value)->is_key) {
			unshare(p_type, p_slot);
		}
		return true;
	}
	if (is_option(p_type)) {
		if (is_none(p_value)) {
			tag(p_slot) = 0;
			return true;
		}
		if (!from_variant(*p_type.element, p_value, p_slot + 8, p_check)) {
			return false;
		}
		tag(p_slot) = 1;
		return true;
	}
	if (p_type.arguments) {
		if (type_of(p_value) != Variant::ARRAY || Array(p_value).size() != int64_t(p_type.fields.size())) {
			return false;
		}
		const Array arguments = p_value;
		for (size_t i = 0; i < p_type.fields.size(); i++) {
			if (!from_variant(*p_type.fields[i].type, arguments[int64_t(i)], p_slot + p_type.fields[i].offset, p_check)) {
				return false;
			}
		}
		return true;
	}
	if (is_struct(p_type)) {
		if (type_of(p_value) != Variant::DICTIONARY) {
			return false;
		}
		const Dictionary encoded = p_value;
		if (is_payload_enum(p_type)) {
			const int64_t variant = encoded_variant(p_type, encoded);
			if (variant < 0) {
				return false;
			}
			// The fields of the other variants back at their defaults.
			destroy_value(p_type, p_slot);
			construct_value(p_type, p_slot);
			tag(p_slot) = uint64_t(variant);
		}
		return decode_fields(p_type, encoded, p_slot, p_check);
	}
	// A box that opened() did not open holds a value of another type, which the
	// engine would take as the Callable a function type keeps (spec §3.14).
	if (p_type.box && as_box(p_value)) {
		return false;
	}
	if (!from_variant(p_type.storage, p_value, p_slot, p_check ? &p_type.check : nullptr)) {
		return false;
	}
	if (p_check && p_type.enum_checked) {
		return is_enum_value(p_type, *reinterpret_cast<const int64_t *>(p_slot));
	}
	return !p_check || !p_type.item || misfit_element(p_type, p_value) < 0;
}

bool is_enum_value(const TypeImage &p_type, int64_t p_value) {
	return std::binary_search(p_type.enum_values.begin(), p_type.enum_values.end(), p_value);
}

bool try_from(const TypeImage &p_result, const Variant &p_value, uint8_t *p_slot) {
	destroy_value(p_result, p_slot);
	construct_value(p_result, p_slot);
	const FieldImage &value = p_result.fields[1];
	const uint64_t failures = defaults_failed;
	if (decode_field(*value.type, p_value, p_slot + value.offset, true)) {
		return true;
	}
	if (defaults_failed != failures || walk_failed) {
		return false;
	}
	// The value field back at its default, as the other variant's fields are.
	destroy_value(*value.type, p_slot + value.offset);
	construct_value(*value.type, p_slot + value.offset);
	tag(p_slot) = 1;
	const FieldImage &error = p_result.fields[2];
	*reinterpret_cast<String *>(p_slot + error.offset + error.type->fields[0].offset) = described(*value.type, p_value, true, Reader::Diagnostic);
	return true;
}

std::atomic<int> unasked_walks{ 0 };

bool walked_too_deep() {
	if (!walk_failed) {
		return false;
	}
	walk_failed = false;
	unasked_walks.fetch_sub(1, std::memory_order_relaxed);
	return true;
}

String type_description(const TypeImage &p_type, Reader p_reader) {
	if (is_result(p_type)) {
		return "Result[" + type_description(*p_type.fields[1].type, p_reader) + ", " + type_description(*p_type.fields[2].type, p_reader) + "]";
	}
	if (is_settled(p_type)) {
		return "Settled[" + (p_type.enum_declared[0].second ? type_description(*p_type.fields[1].type, p_reader) : String("void")) + "]";
	}
	if (is_struct(p_type) && p_type.name.begins_with("::") && p_reader == Reader::Diagnostic) {
		// Of a signal (spec §9.6), with its fields' types as diagnostics name them.
		String fields;
		for (const FieldImage &field : p_type.fields) {
			fields += (fields.is_empty() ? "" : ", ") + field.name + ": " + type_description(*field.type, p_reader);
		}
		return String(bytecode::ARGUMENTS_NAME) + "(" + fields + ")";
	}
	if (is_struct(p_type) || (p_type.kind == bytecode::TypeKind::Enum && p_type.name.contains("::"))) {
		return class_description(StringName(), String(), p_type.name, p_reader);
	}
	if (p_type.kind == bytecode::TypeKind::Enum || is_function(p_type)) {
		return p_type.name;
	}
	if (p_type.kind == bytecode::TypeKind::Array) {
		return "Array[" + type_description(*p_type.item, p_reader) + "]";
	}
	if (p_type.kind == bytecode::TypeKind::Dictionary) {
		return "Dictionary[" + type_description(*p_type.key, p_reader) + ", " + type_description(*p_type.item, p_reader) + "]";
	}
	if (is_option(p_type)) {
		// As the compiler writes it (spec §2.4, §8.4).
		const String element = type_description(*p_type.element, p_reader);
		return is_function(*p_type.element) ? vformat("(%s)?", element) : element + String("?");
	}
	return type_description(p_type.storage, p_type.check, p_reader);
}

// Why the value does not fit the type, after the path to where it lies in a
// value being decoded: "SaveData.enemies[2].pos: expected Vector2, found
// String". Decoding takes what decode_field() takes, an entry check a
// container only as the engine types it (spec §3.8).
static String mismatch(const TypeImage &p_type, const Variant &p_value, const String &p_path, bool p_decoding, Reader p_reader) {
	const String at = p_path.is_empty() ? String() : p_path + String(": ");
	const String where = p_path.is_empty() ? type_description(p_type, p_reader) : p_path;
	const BoxLevel level;
	if (level.too_deep) {
		return vformat("%sthe value nests more than %d levels deep, or holds itself", at, MAX_DEPTH);
	}
	if (p_decoding && is_option(p_type) && !is_none(p_value)) {
		return mismatch(*p_type.element, p_value, p_path, true, p_reader);
	}
	int64_t whole = 0;
	if (p_decoding && p_type.storage == ValueType::Int && whole_float(p_value, whole)) {
		return mismatch(p_type, whole, p_path, true, p_reader);
	}
	Variant kept;
	if (p_decoding && p_type.item && p_type.storage == ValueType::Array && type_of(p_value) == Variant::ARRAY) {
		const Array array = p_value;
		for (int64_t i = 0; i < array.size(); i++) {
			if (!decode_kept(*p_type.item, array[i], false, kept)) {
				return mismatch(*p_type.item, array[i], vformat("%s[%d]", where, i), true, p_reader);
			}
		}
	}
	if (p_decoding && p_type.item && p_type.storage == ValueType::Dictionary && type_of(p_value) == Variant::DICTIONARY) {
		const Dictionary dictionary = p_value;
		const Array keys = dictionary.keys();
		for (int64_t i = 0; i < keys.size(); i++) {
			const String key = UtilityFunctions::var_to_str(keys[i]);
			if (!decode_kept(*p_type.key, keys[i], true, kept)) {
				return mismatch(*p_type.key, keys[i], vformat("%s (the key %s)", where, key), true, p_reader);
			}
			if (!decode_kept(*p_type.item, dictionary[keys[i]], false, kept)) {
				return mismatch(*p_type.item, dictionary[keys[i]], vformat("%s[%s]", where, key), true, p_reader);
			}
		}
	}
	if (p_type.item) {
		// Typed as the engine types it, with an element that is not what the
		// type says: "found Array[float] at index 2".
		ValueBuffer value(p_type);
		const int64_t misfit = from_variant(p_type.storage, p_value, value.data, &p_type.check) ? misfit_element(p_type, p_value) : -1;
		String found = misfit < 0 ? found_description(p_type.storage, p_value, p_type.check, p_reader) : String();
		if (misfit >= 0 && type_of(p_value) == Variant::ARRAY) {
			found = vformat("%s at index %d", describe_value(Array(p_value)[misfit], p_reader), misfit);
		} else if (misfit >= 0) {
			const Dictionary dictionary = p_value;
			const Variant key = dictionary.keys()[misfit];
			found = kept_fits(*p_type.key, key) ? vformat("%s for the key %s", describe_value(dictionary[key], p_reader), UtilityFunctions::var_to_str(key)) : vformat("the key %s", describe_value(key, p_reader));
		}
		return vformat("%sexpected %s, found %s", at, type_description(p_type, p_reader), found);
	}
	if (p_type.kind == bytecode::TypeKind::Enum && type_of(p_value) == Variant::INT) {
		return vformat("%sexpected %s, found %d, which is none of its values", at, type_description(p_type, p_reader), int64_t(p_value));
	}
	if (is_struct(p_type) && type_of(p_value) == Variant::DICTIONARY) {
		// Which field: "Hit.damage: expected int, found String", or of a
		// variant: "Command.MOVE.target is missing".
		const Dictionary encoded = p_value;
		ValueBuffer slot(p_type);
		String field_path = where;
		if (is_payload_enum(p_type)) {
			const int64_t variant = encoded_variant(p_type, encoded);
			if (variant < 0) {
				return vformat("%sexpected %s, found a Dictionary whose \"%s\" names none of its variants", at, type_description(p_type, p_reader), VARIANT_KEY);
			}
			tag(slot.data) = uint64_t(variant);
			field_path += "." + p_type.enum_declared[variant].first;
		}
		const FieldImage *field = nullptr;
		if (!decode_fields(p_type, encoded, slot.data, true, &field)) {
			field_path += "." + field->name;
			return encoded.has(field->name) ? mismatch(*field->type, encoded[field->name], field_path, true, p_reader) : field_path + " is missing";
		}
	}
	if (is_option(p_type) || is_struct(p_type) || is_function(p_type)) {
		return vformat("%sexpected %s, found %s", at, type_description(p_type, p_reader), describe_value(p_value, p_reader));
	}
	return at + entry_mismatch(p_type.storage, p_value, p_type.check, p_reader);
}

// A mismatch described without computing defaults again.
static String described(const TypeImage &p_type, const Variant &p_value, bool p_decoding, Reader p_reader) {
	const bool was = describing;
	describing = true;
	const String description = mismatch(p_type, p_value, String(), p_decoding, p_reader);
	describing = was;
	return description;
}

String entry_mismatch(const TypeImage &p_type, const Variant &p_value) {
	return described(p_type, p_value, false, Reader::Diagnostic);
}

bool entry_check(const TypeImage &p_type, const Variant &p_value, uint8_t *p_slot, String &r_mismatch) {
	const uint64_t failures = defaults_failed;
	if (from_variant(p_type, p_value, p_slot, true)) {
		return true;
	}
	r_mismatch = defaults_failed == failures ? entry_mismatch(p_type, p_value) : String();
	return false;
}

bool entry_write(const TypeImage &p_type, const Variant &p_value, uint8_t *p_slot, String &r_mismatch) {
	// A struct is decoded field by field.
	ValueBuffer decoded(p_type);
	if (!entry_check(p_type, p_value, decoded.data, r_mismatch)) {
		return false;
	}
	copy_value(p_type, p_slot, decoded.data);
	return true;
}

OptionShape option_shape(const TypeImage &p_type) {
	OptionShape shape{ 0, false };
	const TypeImage *type = &p_type;
	for (; is_option(*type); type = type->element) {
		shape.layers++;
	}
	shape.variant_inside = type->storage == ValueType::Variant;
	return shape;
}

// A Variant enters another type by its entry check, where NIL is None.
bool adds_options(const OptionShape &p_from, const OptionShape &p_to) {
	return p_from.layers >= 0 && p_to.layers > p_from.layers && (!p_from.variant_inside || p_to.variant_inside);
}

bool entry_check_as(const TypeImage &p_type, const Variant &p_value, const OptionShape &p_from, uint8_t *p_slot, String &r_mismatch) {
	if (!adds_options(p_from, option_shape(p_type))) {
		return entry_check(p_type, p_value, p_slot, r_mismatch);
	}
	if (!entry_check_as(*p_type.element, p_value, p_from, p_slot + 8, r_mismatch)) {
		return false;
	}
	tag(p_slot) = 1;
	return true;
}

bool assign_value(const TypeImage &p_from, const uint8_t *p_src, const TypeImage &p_to, uint8_t *p_dst, String &r_mismatch) {
	if (p_from.type_id == p_to.type_id) {
		copy_value(p_to, p_dst, p_src);
		return true;
	}
	const OptionShape from = option_shape(p_from);
	const OptionShape to = option_shape(p_to);
	const bool wrapped = adds_options(from, to);
	// Of as many layers, None stays None and a Some's value goes in.
	const bool peeled = from.layers > 0 && from.layers == to.layers && (!from.variant_inside || to.variant_inside);
	if (!wrapped && !peeled) {
		return entry_check(p_to, to_variant(p_from, p_src), p_dst, r_mismatch);
	}
	if (peeled && !tag(p_src)) {
		tag(p_dst) = 0;
		return true;
	}
	if (!assign_value(wrapped ? p_from : *p_from.element, wrapped ? p_src : p_src + 8, *p_to.element, p_dst + 8, r_mismatch)) {
		return false;
	}
	tag(p_dst) = 1;
	return true;
}

Variant default_variant(const TypeImage &p_type) {
	if (is_struct(p_type)) {
		ValueBuffer slot(p_type);
		return to_variant(p_type, slot.data);
	}
	return is_option(p_type) ? Variant() : default_variant(p_type.storage);
}

Variant::Type variant_type(const TypeImage &p_type) {
	return is_struct(p_type) ? Variant::DICTIONARY : variant_type(p_type.storage);
}

template <typename Fn>
static bool all_leaves_match(const TypeImage &p_type, const uint8_t *p_a, const uint8_t *p_b, Fn &&p_fn) {
	if (is_option(p_type)) {
		return tag(p_a) == tag(p_b) && (!tag(p_a) || all_leaves_match(*p_type.element, p_a + 8, p_b + 8, p_fn));
	}
	if (is_struct(p_type)) {
		// A PayloadEnum's index of its variant first.
		return all_held_fields(p_type, p_a, [&](const FieldImage &p_field) { return all_leaves_match(*p_field.type, p_a + p_field.offset, p_b + p_field.offset, p_fn); });
	}
	return p_fn(p_type.storage, p_a, p_b);
}

static bool equal_leaf(ValueType p_type, const uint8_t *p_a, const uint8_t *p_b, bool p_hash_compare) {
	switch (p_type) {
		case ValueType::Bool:
		case ValueType::Int:
			return *reinterpret_cast<const uint64_t *>(p_a) == *reinterpret_cast<const uint64_t *>(p_b);
		case ValueType::Float: {
			const double a = *reinterpret_cast<const double *>(p_a);
			const double b = *reinterpret_cast<const double *>(p_b);
			return a == b || (p_hash_compare && std::isnan(a) && std::isnan(b));
		}
		case ValueType::Object:
			return object_data(p_a).id == object_data(p_b).id;
		case ValueType::Task:
			return task_at(p_a).get() == task_at(p_b).get();
		default:
			if (p_hash_compare) {
				return to_variant(p_type, p_a).hash_compare(to_variant(p_type, p_b));
			}
			if (p_type == ValueType::Variant) {
				Variant result;
				bool valid = false;
				Variant::evaluate(Variant::OP_EQUAL, variant_at(p_a), variant_at(p_b), result, valid);
				return valid && result.booleanize();
			}
			alignas(8) uint64_t result = 0;
			ops(p_type).equal(engine_value(p_type, const_cast<uint8_t *>(p_a)), engine_value(p_type, const_cast<uint8_t *>(p_b)), &result);
			return result != 0;
	}
}

bool equal_values(const TypeImage &p_type, const uint8_t *p_a, const uint8_t *p_b) {
	return all_leaves_match(p_type, p_a, p_b, [](ValueType p_storage, const uint8_t *p_x, const uint8_t *p_y) { return equal_leaf(p_storage, p_x, p_y, false); });
}

/* What boxes do */

namespace {

// As containers match keys and elements: no int to float, NaN matches NaN
// (spec §5.2, core/variant/variant.cpp:3138-3139).
bool same_values(const TypeImage &p_type, const uint8_t *p_a, const uint8_t *p_b) {
	return all_leaves_match(p_type, p_a, p_b, [](ValueType p_storage, const uint8_t *p_x, const uint8_t *p_y) { return equal_leaf(p_storage, p_x, p_y, true); });
}

uint32_t hash_contents(const Variant &p_value, int p_depth);

// Every field, containers by their contents (spec §3.6).
uint32_t hash_of(const TypeImage &p_type, const uint8_t *p_slot) {
	if (is_option(p_type)) {
		return tag(p_slot) ? hash_murmur3_one_32(hash_of(*p_type.element, p_slot + 8), 1) : 0;
	}
	if (is_struct(p_type)) {
		uint32_t hash = HASH_MURMUR3_SEED;
		all_held_fields(p_type, p_slot, [&](const FieldImage &p_field) {
			hash = hash_murmur3_one_32(hash_of(*p_field.type, p_slot + p_field.offset), hash);
			return true;
		});
		return hash_fmix32(hash);
	}
	if (p_type.storage == ValueType::Object) {
		return hash_one_uint64(object_data(p_slot).id);
	}
	if (p_type.storage == ValueType::Task) {
		return hash_one_uint64(uint64_t(uintptr_t(task_at(p_slot).get())));
	}
	return hash_contents(to_variant(p_type.storage, p_slot), 0);
}

// A Dictionary's entries in any order, as `==` compares them (spec §5.2).
uint32_t hash_contents(const Variant &p_value, int p_depth) {
	if (p_depth > MAX_DEPTH) {
		walked_past();
		return 0;
	}
	if (const Box *box = as_box(p_value)) {
		const BoxLevel level;
		return box->is_key ? box->hash_value : (level.too_deep ? 0 : hash_of(box->type->type(), box->value()));
	}
	if (type_of(p_value) == Variant::ARRAY) {
		const Array &array = *reinterpret_cast<const Array *>(data_of(p_value));
		uint32_t hash = hash_murmur3_one_32(Variant::ARRAY);
		for (int64_t i = 0; i < array.size(); i++) {
			hash = hash_murmur3_one_32(hash_contents(array[i], p_depth + 1), hash);
		}
		return hash_fmix32(hash);
	}
	if (type_of(p_value) == Variant::DICTIONARY) {
		const Dictionary &dictionary = *reinterpret_cast<const Dictionary *>(data_of(p_value));
		const Array keys = dictionary.keys();
		uint32_t sum = 0;
		for (int64_t i = 0; i < keys.size(); i++) {
			sum += hash_murmur3_one_32(hash_contents(dictionary[keys[i]], p_depth + 1), hash_contents(keys[i], p_depth + 1));
		}
		return hash_fmix32(hash_murmur3_one_32(sum, Variant::DICTIONARY));
	}
	return p_value.hash();
}

} // namespace

String value_text(const TypeImage &p_type, const uint8_t *p_slot, Reader p_reader) {
	if (is_option(p_type)) {
		if (!tag(p_slot)) {
			return "None";
		}
		const String inner = value_text(*p_type.element, p_slot + 8, p_reader);
		return inner == "None" ? String("Some(None)") : inner; // Of T?? (spec §3.4).
	}
	if (is_result(p_type)) {
		const FieldImage &field = p_type.fields[1 + tag(p_slot)];
		return vformat("%s(%s)", p_type.enum_declared[tag(p_slot)].first, value_text(*field.type, p_slot + field.offset, p_reader));
	}
	if (is_struct(p_type)) {
		String text = type_description(p_type, p_reader);
		String fields;
		all_held_fields(p_type, p_slot, [&](const FieldImage &p_field) {
			if (is_payload_enum(p_type) && &p_field == &p_type.fields[0]) {
				text += "." + p_type.enum_declared[tag(p_slot)].first;
			} else {
				fields += (fields.is_empty() ? "" : ", ") + p_field.name + " = " + value_text(*p_field.type, p_slot + p_field.offset, p_reader);
			}
			return true;
		});
		return is_payload_enum(p_type) && fields.is_empty() ? text : text + "(" + fields + ")";
	}
	const Variant value = outward_variant(p_type, p_slot);
	if (is_none(value)) {
		return "None";
	}
	return type_of(value) == Variant::STRING || type_of(value) == Variant::STRING_NAME ? vformat("\"%s\"", value) : String(value);
}

Variant make_box(const TypeImage &p_type, const uint8_t *p_value, bool p_key) {
	return Callable(memnew(Box(p_type.box, p_value, p_key)));
}

const uint8_t *opened(const TypeImage &p_type, const Variant &p_value) {
	const Box *box = p_type.box ? as_box(p_value) : nullptr;
	if (!box || box->type == p_type.box) {
		return box ? box->value() : nullptr;
	}
	// Task[T]? is Task[T] that may be None, as pop_back() gives it.
	const TypeImage &kept = box->type->type();
	return p_type.storage == ValueType::Task && p_type.check.nullable && kept.storage == ValueType::Task && kept.check.task_result == p_type.check.task_result ? box->value() : nullptr;
}

bool keeps_boxes(const Variant &p_container) {
	if (type_of(p_container) == Variant::ARRAY) {
		return reinterpret_cast<const Array *>(data_of(p_container))->get_typed_builtin() == Variant::CALLABLE;
	}
	if (type_of(p_container) == Variant::DICTIONARY) {
		const Dictionary &dictionary = *reinterpret_cast<const Dictionary *>(data_of(p_container));
		return dictionary.get_typed_key_builtin() == Variant::CALLABLE || dictionary.get_typed_value_builtin() == Variant::CALLABLE;
	}
	return false;
}

void clear_box_types() {
	std::lock_guard<std::recursive_mutex> lock(box_mutex);
	delete box_types;
	box_types = nullptr;
}

uint32_t content_hash(const Variant &p_value) {
	return hash_contents(p_value, 0);
}

// The copies of containers by their identity: an Array or a Dictionary is a
// pointer to its contents (core/variant/array.h:48, dictionary.h:47). Made
// at the first container, since most keys hold none.
using Copies = std::optional<std::unordered_map<uint64_t, Variant>>;

// Copies a value's containers level by level: for deep_copy() (`!p_freeze`,
// with `p_mode` for duplicate_deep()), or for frozen_copy() (`p_freeze`),
// since make_read_only() leaves inner containers alone and cannot be undone
// (core/variant/array.cpp:938-942, core/variant/dictionary.cpp:599-603).
// A frozen copy shares what the value shares, and holds itself where the
// value does. deep_copy() copies a container once for each place that holds
// it, as duplicate(true) does (core/variant/array.cpp:553-555); one that holds
// itself has no end to copy (spec §3.6).
static Variant copy_containers(const Variant &p_value, int64_t p_mode, bool p_freeze, Copies &r_copies) {
	if (const Box *box = as_box(p_value)) {
		const TypeImage &type = box->type->type();
		const BoxLevel level;
		if (level.too_deep || (!box->type->holds_containers && (p_freeze ? box->is_key : p_mode < 0))) {
			return p_value;
		}
		ValueBuffer copy(type);
		copy_value(type, copy.data, box->value());
		// An object as duplicate_deep() takes an element.
		const auto duplicated = [&](const Variant &p_object) {
			Array wrapped;
			wrapped.push_back(p_object);
			return wrapped.duplicate_deep(p_mode)[0];
		};
		// A Variant by what it holds.
		for_each_active_leaf(type, copy.data, [&](ValueType p_storage, uint8_t *p_leaf) {
			if (p_storage == ValueType::Array) {
				Array &array = *reinterpret_cast<Array *>(p_leaf);
				array = copy_containers(array, p_mode, p_freeze, r_copies);
			} else if (p_storage == ValueType::Dictionary) {
				Dictionary &dictionary = *reinterpret_cast<Dictionary *>(p_leaf);
				dictionary = copy_containers(dictionary, p_mode, p_freeze, r_copies);
			} else if (p_storage == ValueType::Variant && type_of(variant_at(p_leaf)) != Variant::OBJECT) {
				variant_at(p_leaf) = copy_containers(variant_at(p_leaf), p_mode, p_freeze, r_copies);
			} else if (p_storage == ValueType::Variant && p_mode >= 0) {
				variant_at(p_leaf) = duplicated(variant_at(p_leaf));
			} else if (p_storage == ValueType::Object && p_mode >= 0 && !is_none_object(p_leaf)) {
				ObjectView view(p_leaf);
				set_object(p_leaf, duplicated(view.get()));
			} else if (is_packed(p_storage)) {
				unshare(variant_at(p_leaf));
			}
		});
		return make_box(type, copy.data, p_freeze || box->is_key);
	}
	const bool array = type_of(p_value) == Variant::ARRAY;
	if (!array && type_of(p_value) != Variant::DICTIONARY) {
		// A packed array is copied too, as duplicate(true) copies it
		// (core/variant/variant_setget.cpp:2001-2020; ed1daf0).
		Variant copy = p_value;
		unshare(copy);
		return copy;
	}
	if (!p_freeze && !keeps_boxes(p_value)) {
		if (array) {
			return p_mode < 0 ? Array(p_value).duplicate(true) : Array(p_value).duplicate_deep(p_mode);
		}
		return p_mode < 0 ? Dictionary(p_value).duplicate(true) : Dictionary(p_value).duplicate_deep(p_mode);
	}
	auto &copies = r_copies ? *r_copies : r_copies.emplace();
	const uint64_t id = object_id_of(p_value);
	if (const auto found = copies.find(id); found != copies.end()) {
		if (!p_freeze) {
			walked_past();
		}
		return found->second;
	}
	Variant result;
	if (array) {
		const Array source = p_value;
		Array copy = source.duplicate(false);
		copies.emplace(id, copy);
		for (int64_t i = 0; i < source.size(); i++) {
			copy[i] = copy_containers(source[i], p_mode, p_freeze, r_copies);
		}
		if (p_freeze) {
			copy.make_read_only();
		}
		result = copy;
	} else {
		const Dictionary source = p_value;
		Dictionary copy = source.duplicate(false);
		copies.emplace(id, copy);
		const Array keys = source.keys();
		if (p_freeze) {
			copy.clear();
			for (int64_t i = 0; i < keys.size(); i++) {
				const Variant key = copy_containers(keys[i], -1, true, r_copies);
				copy[key] = copy_containers(source[keys[i]], -1, true, r_copies);
			}
			copy.make_read_only();
		} else {
			// Keys are read-only (spec §3.8), so the copy shares them.
			for (int64_t i = 0; i < keys.size(); i++) {
				copy[keys[i]] = copy_containers(source[keys[i]], p_mode, false, r_copies);
			}
		}
		result = copy;
	}
	if (!p_freeze) {
		copies.erase(id);
	}
	return result;
}

Variant deep_copy(const Variant &p_value, int64_t p_mode) {
	Copies copies;
	return copy_containers(p_value, p_mode, false, copies);
}

bool less_values(const TypeImage &p_type, const uint8_t *p_a, const uint8_t *p_b) {
	if (is_option(p_type)) {
		if (!tag(p_a) || !tag(p_b)) {
			return !tag(p_a) && tag(p_b);
		}
		return less_values(*p_type.element, p_a + 8, p_b + 8);
	}
	if (is_struct(p_type)) {
		// The first field in which one is less decides, as in Array's `<`
		// (core/variant/array.cpp:164-179); a PayloadEnum's index of its
		// variant first (spec §3.7).
		bool less = false;
		all_held_fields(p_type, p_a, [&](const FieldImage &p_field) {
			less = less_values(*p_field.type, p_a + p_field.offset, p_b + p_field.offset);
			return !less && !less_values(*p_field.type, p_b + p_field.offset, p_a + p_field.offset);
		});
		return less;
	}
	switch (p_type.storage) {
		case ValueType::Bool:
		case ValueType::Int:
			return *reinterpret_cast<const int64_t *>(p_a) < *reinterpret_cast<const int64_t *>(p_b);
		case ValueType::Float:
			return *reinterpret_cast<const double *>(p_a) < *reinterpret_cast<const double *>(p_b);
		default:
			return variant_less(to_variant(p_type.storage, p_a), to_variant(p_type.storage, p_b));
	}
}

bool variant_less(const Variant &p_a, const Variant &p_b) {
	const Box *a = as_box(p_a);
	const Box *b = as_box(p_b);
	if (a && b) {
		const BoxLevel level;
		return a->type == b->type && !level.too_deep && less_values(a->type->type(), a->value(), b->value());
	}
	if (type_of(p_a) == Variant::ARRAY && type_of(p_b) == Variant::ARRAY && (keeps_boxes(p_a) || keeps_boxes(p_b))) {
		const Array &x = *reinterpret_cast<const Array *>(data_of(p_a));
		const Array &y = *reinterpret_cast<const Array *>(data_of(p_b));
		for (int64_t i = 0; i < x.size() && i < y.size(); i++) {
			if (variant_less(x[i], y[i])) {
				return true;
			}
			if (variant_less(y[i], x[i])) {
				return false;
			}
		}
		return x.size() < y.size();
	}
	Variant result;
	bool valid = false;
	Variant::evaluate(Variant::OP_LESS, p_a, p_b, result, valid);
	return valid && result.booleanize();
}

namespace {

class LessCallable : public CallableCustom {
	static bool equal(const CallableCustom *p_a, const CallableCustom *p_b) { return p_a == p_b; }
	static bool less(const CallableCustom *p_a, const CallableCustom *p_b) { return p_a < p_b; }

public:
	uint32_t hash() const override { return uint32_t(uintptr_t(this) >> 4); }
	String get_as_text() const override { return "<"; }
	CompareEqualFunc get_compare_equal_func() const override { return equal; }
	CompareLessFunc get_compare_less_func() const override { return less; }
	bool is_valid() const override { return true; }
	ObjectID get_object() const override { return ObjectID(); }
	int get_argument_count(bool &r_is_valid) const override {
		r_is_valid = true;
		return 2;
	}
	void call(const Variant **p_arguments, int p_argcount, Variant &r_return_value, GDExtensionCallError &r_call_error) const override {
		if (p_argcount != 2) {
			r_call_error.error = p_argcount < 2 ? GDEXTENSION_CALL_ERROR_TOO_FEW_ARGUMENTS : GDEXTENSION_CALL_ERROR_TOO_MANY_ARGUMENTS;
			r_call_error.expected = 2;
			return;
		}
		r_return_value = variant_less(*p_arguments[0], *p_arguments[1]);
		r_call_error.error = GDEXTENSION_CALL_OK;
	}
};

} // namespace

Callable less_callable() {
	return Callable(memnew(LessCallable()));
}

void SlotLayout::construct(uint8_t *p_base) const {
	std::memset(p_base, 0, size);
	for (const auto &[offset, type] : constructed) {
		make_default(type, p_base + offset);
	}
	for (const bytecode::Preset &preset : presets) {
		std::memcpy(p_base + preset.offset, &preset.bits, sizeof(preset.bits));
	}
}

void SlotLayout::destroy(uint8_t *p_base) const {
	for (const auto &[offset, type] : destroyed) {
		destroy_value(type, p_base + offset);
	}
}

void SlotLayout::let_go(uint8_t *p_base, uint64_t p_id, std::vector<std::pair<uint32_t, ValueType>> &r_slots) const {
	for (const auto &[offset, type] : destroyed) {
		uint8_t *slot = p_base + offset;
		if (type == ValueType::Object && holds_reference(object_data(slot)) && object_data(slot).id == p_id) {
			destroy_value(type, slot);
			r_slots.emplace_back(offset, type);
		} else if (type == ValueType::Variant && type_of(variant_at(slot)) == Variant::OBJECT && object_data(slot + 8).id == p_id) {
			// An OBJECT Variant holds the object's ObjectID and pointer after its type.
			variant_at(slot) = Variant();
			r_slots.emplace_back(offset, type);
		}
	}
}

void SlotLayout::hold_again(uint8_t *p_base, const Variant &p_object, const std::vector<std::pair<uint32_t, ValueType>> &p_slots) {
	for (const auto &[offset, type] : p_slots) {
		if (type == ValueType::Object) {
			set_object(p_base + offset, p_object);
		} else {
			variant_at(p_base + offset) = p_object;
		}
	}
}

void copy_value(ValueType p_type, uint8_t *p_dst, const uint8_t *p_src) {
	if (p_dst == p_src) {
		return;
	}
	if (p_type == ValueType::Object) {
		copy_object(p_dst, p_src);
		return;
	}
	if (p_type == ValueType::Variant || is_packed(p_type)) {
		variant_at(p_dst) = variant_at(p_src);
		return;
	}
	if (p_type == ValueType::Task) {
		task_at(p_dst) = task_at(p_src);
		return;
	}
	const TypeOps &type = ops(p_type);
	if (!type.destroy) {
		std::memcpy(p_dst, p_src, type.size);
		return;
	}
	destroy_native(p_type, p_dst);
	const GDExtensionConstTypePtr args[] = { p_src };
	type.copy(p_dst, args);
}

void copy_new(ValueType p_type, uint8_t *p_dst, const uint8_t *p_src) {
	// All zero bytes are an empty Object, Variant and Task (destroy_value()).
	std::memset(p_dst, 0, bytecode::slot_size(p_type));
	if (p_type == ValueType::Object || p_type == ValueType::Variant || is_packed(p_type) || p_type == ValueType::Task || !ops(p_type).destroy) {
		copy_value(p_type, p_dst, p_src);
		return;
	}
	const GDExtensionConstTypePtr args[] = { p_src };
	ops(p_type).copy(p_dst, args);
}

void get_packed_element(ValueType p_type, const uint8_t *p_array, int64_t p_index, uint8_t *p_element) {
	if (is_packed(p_type) && !fast_paths.packed_elements) {
		// As a Variant is indexed, by the type its element has in a Variant.
		const ValueType element = bytecode::packed_element(p_type);
		GDExtensionBool valid = false;
		GDExtensionBool oob = false;
		Variant got;
		gdextension_interface::variant_get_indexed(p_array, p_index, got._native_ptr(), &valid, &oob);
		destroy_value(element, p_element);
		ops(element).from_variant(p_element, got._native_ptr());
		return;
	}
	ops(p_type).get_indexed(engine_value(p_type, const_cast<uint8_t *>(p_array)), p_index, p_element);
}

void set_packed_element(ValueType p_type, uint8_t *p_array, int64_t p_index, const uint8_t *p_element) {
	if (is_packed(p_type) && !fast_paths.packed_elements) {
		const Variant value = to_variant(bytecode::packed_element(p_type), p_element);
		GDExtensionBool valid = false;
		GDExtensionBool oob = false;
		gdextension_interface::variant_set_indexed(p_array, p_index, value._native_ptr(), &valid, &oob);
		return;
	}
	ops(p_type).set_indexed(engine_value(p_type, p_array), p_index, p_element);
}

void *packed_array(ValueType p_type, const uint8_t *p_slot) {
	return ops(p_type).internal(const_cast<uint8_t *>(p_slot));
}

PackedResult::PackedResult(ValueType p_type) :
		type(p_type) {
	// Constructed, since the engine assigns most results; a constructor's,
	// made over it, leaves nothing that an empty array would own.
	ops(type).construct(native, nullptr);
}

PackedResult::~PackedResult() {
	ops(type).destroy(native);
}

void PackedResult::take(uint8_t *p_slot) {
	destroy_value(type, p_slot);
	ops(type).to_variant(p_slot, native);
}

void unshare(Variant &r_value) {
	const ValueType held = ValueType(type_of(r_value));
	if (!is_packed(held)) {
		return;
	}
	alignas(16) uint8_t native[LARGEST_VALUE];
	ops(held).from_variant(native, r_value._native_ptr());
	r_value.~Variant();
	ops(held).to_variant(r_value._native_ptr(), native);
	ops(held).destroy(native);
}

void unshare(const TypeImage &p_type, uint8_t *p_slot) {
	for_each_active_leaf(p_type, p_slot, [](ValueType p_storage, uint8_t *p_leaf) {
		if (p_storage == ValueType::Variant || is_packed(p_storage)) {
			unshare(variant_at(p_leaf));
		}
	});
}

bool holds_packed(const TypeImage &p_type, const uint8_t *p_slot) {
	bool held = false;
	for_each_active_leaf(p_type, p_slot, [&](ValueType p_storage, const uint8_t *p_leaf) {
		held = held || is_packed(p_storage) || (p_storage == ValueType::Variant && is_packed(ValueType(type_of(variant_at(p_leaf)))));
	});
	return held;
}

int64_t fixed_size(ValueType p_type) {
	return ops(p_type).fixed_size;
}

// A value of a built-in type, by its one return as the named Variant.
static Variant builtin_variant(ValueType p_type, const uint8_t *p_slot) {
	Variant result;
	// Written into the still empty Variant, a scalar without the engine.
	if (is_scalar(p_type)) {
		make_scalar_variant(p_type, p_slot, reinterpret_cast<uint8_t *>(&result));
	} else if (p_type != ValueType::Void) {
		ops(p_type).to_variant(result._native_ptr(), const_cast<uint8_t *>(p_slot));
	}
	return result;
}

Variant to_variant(ValueType p_type, const uint8_t *p_slot) {
	if (p_type == ValueType::Object) {
		ObjectView view(p_slot);
		return view.get();
	}
	if (p_type == ValueType::Variant || is_packed(p_type)) {
		return variant_at(p_slot);
	}
	if (p_type == ValueType::Task) {
		const TaskRef &task = task_at(p_slot);
		return task ? Variant(task->object()) : Variant();
	}
	return builtin_variant(p_type, p_slot);
}

bool from_variant(ValueType p_type, const Variant &p_value, uint8_t *p_slot, const ValueCheck *p_check) {
	const Variant::Type have = type_of(p_value);
	switch (p_type) {
		case ValueType::Void:
			return true;
		case ValueType::Variant:
			variant_at(p_slot) = p_value;
			return true;
		case ValueType::Object:
			if (is_none(p_value)) {
				if (p_check && !p_check->nullable) {
					return false;
				}
				destroy_value(ValueType::Object, p_slot);
				return true;
			}
			if (have != Variant::OBJECT) {
				return false;
			}
			if (p_check && !p_check->class_name.is_empty() && p_value.booleanize()) {
				Object *object = p_value;
				if (!object || !object->is_class(p_check->class_name) || !has_script(object->get_script(), p_check->script) ||
						(!p_check->interface.is_empty() && !implements_interface(object, p_check->interface))) {
					return false;
				}
			}
			take_object(p_slot, p_value);
			return true;
		case ValueType::Task: {
			if (is_none(p_value)) {
				if (p_check && !p_check->nullable) {
					return false;
				}
				destroy_value(ValueType::Task, p_slot);
				return true;
			}
			TaskRef task = task_of(p_value);
			if (!task || (p_check && task->result_signature != p_check->task_result)) {
				return false;
			}
			task_at(p_slot) = std::move(task);
			return true;
		}
		case ValueType::Array:
			if (p_check && p_check->element != ValueType::Void && have == Variant::ARRAY) {
				const Array array = p_value;
				if (!exactly_typed(array.get_typed_builtin(), array.get_typed_class_name(), array.get_typed_script(), p_check->element, p_check->class_name, p_check->script)) {
					return false;
				}
				for (int64_t i = 0; !p_check->interface.is_empty() && i < array.size(); i++) {
					if (!implements(array[i], p_check->interface)) {
						return false;
					}
				}
			}
			break;
		case ValueType::Dictionary:
			if (p_check && p_check->key != ValueType::Void && have == Variant::DICTIONARY) {
				const Dictionary dictionary = p_value;
				if (!exactly_typed(dictionary.get_typed_key_builtin(), dictionary.get_typed_key_class_name(), dictionary.get_typed_key_script(), p_check->key, p_check->key_class_name, p_check->key_script) ||
						!exactly_typed(dictionary.get_typed_value_builtin(), dictionary.get_typed_value_class_name(), dictionary.get_typed_value_script(), p_check->element, p_check->class_name, p_check->script)) {
					return false;
				}
				if (!p_check->key_interface.is_empty() || !p_check->interface.is_empty()) {
					const Array keys = dictionary.keys();
					for (int64_t i = 0; i < keys.size(); i++) {
						if (!implements(keys[i], p_check->key_interface) || !implements(dictionary[keys[i]], p_check->interface)) {
							return false;
						}
					}
				}
			}
			break;
		case ValueType::Bool:
		case ValueType::Int:
		case ValueType::Float:
			return scalar_from_variant(p_type, p_value, p_slot);
		case ValueType::Callable:
			if (p_check && !p_check->nullable && have == Variant::CALLABLE && Callable(p_value).is_null()) {
				return false;
			}
			break;
		default:
			break;
	}
	if (is_packed(p_type) && have == variant_type(p_type)) {
		variant_at(p_slot) = p_value;
		return true;
	}
	if (have != variant_type(p_type) && !converts(have, variant_type(p_type))) {
		return false;
	}
	// The engine constructs into memory that holds no value, converting as
	// the Variant's operator to the type does (core/variant/variant_internal.h:1009-1012).
	const TypeOps &type = ops(p_type);
	if (type.destroy) {
		destroy_native(p_type, p_slot);
	}
	type.from_variant(p_slot, const_cast<GDExtensionVariantPtr>(p_value._native_ptr()));
	return true;
}

static String found_description(ValueType p_type, const Variant &p_value, const ValueCheck &p_check, Reader p_reader) {
	if (p_type == ValueType::Array && !p_check.interface.is_empty() && type_of(p_value) == Variant::ARRAY) {
		// Typed as the engine types it, with an element that does not implement
		// the interface.
		const Array array = p_value;
		for (int64_t i = 0; i < array.size(); i++) {
			const Variant element = array[i];
			if (element.booleanize() && !implements_interface(element, p_check.interface)) {
				return vformat("%s at index %d", describe_value(element, p_reader), i);
			}
		}
	}
	return describe_value(p_value, p_reader);
}

String entry_mismatch(ValueType p_type, const Variant &p_value, const ValueCheck &p_check, Reader p_reader) {
	return vformat("expected %s, found %s", type_description(p_type, p_check, p_reader), found_description(p_type, p_value, p_check, p_reader));
}

Variant default_variant(ValueType p_type) {
	if (is_variant_slot(p_type) || p_type == ValueType::Void) {
		return Variant();
	}
	alignas(16) uint8_t storage[LARGEST_VALUE];
	construct_value(p_type, storage);
	Variant result = to_variant(p_type, storage);
	destroy_value(p_type, storage);
	return result;
}

namespace {
InnerScriptResolver inner_script = nullptr;
ScriptPathResolver path_of_script = nullptr;
} // namespace

void set_inner_script_resolvers(InnerScriptResolver p_inner, ScriptPathResolver p_path) {
	inner_script = p_inner;
	path_of_script = p_path;
}

String script_path(const Ref<Script> &p_script) {
	return p_script.is_null() ? String() : (path_of_script ? path_of_script(p_script) : p_script->get_path());
}

Variant load_resource(const String &p_path, bool p_load) {
	set_refused_load(String());
	if (p_path.is_empty()) {
		return Variant();
	}
	const int64_t inner = p_path.find("::");
	const String file = inner < 0 ? p_path : p_path.substr(0, inner);
	// A load that would close a cycle is not started (spec §7.6).
	if (p_load) {
		const String cycle = load_cycle(file);
		if (!cycle.is_empty()) {
			set_refused_load(cycle);
			return Variant();
		}
	}
	Variant script = ResourceLoader::get_singleton()->call(p_load ? "load" : "get_cached_ref", file);
	if (inner < 0) {
		return script;
	}
	for (const String &name : p_path.substr(inner + 2).split("::")) {
		script = inner_script && type_of(script) == Variant::OBJECT ? inner_script(script, name) : Variant();
	}
	return script;
}

Variant class_script(const String &p_path, bool p_load) {
	const ClassHandle loading = loading_image(p_path);
	if (loading) {
		set_refused_load(String());
		return held_script(*loading);
	}
	return load_resource(p_path, p_load);
}

Variant object_variant(GDExtensionObjectPtr p_object) {
	static const GDExtensionVariantFromTypeConstructorFunc from_object = gdextension_interface::get_variant_from_type_constructor(GDEXTENSION_VARIANT_TYPE_OBJECT);
	Variant made;
	from_object(made._native_ptr(), &p_object);
	return made;
}

static bool element_script(const String &p_path, Variant &r_script, String &r_error) {
	if (p_path.is_empty()) {
		return true;
	}
	r_script = class_script(p_path);
	if (r_script.get_type() == Variant::OBJECT && r_script.booleanize()) {
		return true;
	}
	r_error = refused_load().is_empty() ? vformat("Cannot load %s, which types the container.", class_path_label(p_path)) : refused_load();
	return false;
}

bool typed_array(ValueType p_element, const StringName &p_class, const String &p_script, Array &r_array, String &r_error) {
	r_array = Array();
	Variant script;
	if (p_element == ValueType::Void) {
		return true;
	}
	if (!element_script(p_script, script, r_error)) {
		return false;
	}
	r_array.set_typed(uint32_t(variant_type(p_element)), p_class, script);
	return true;
}

bool typed_dictionary(const ValueCheck &p_check, Dictionary &r_dictionary, String &r_error) {
	// As godot-cpp's assignment of a new one, but also over a dead one, which
	// that would destroy (destroy_native()).
	alignas(Dictionary) uint8_t old[sizeof(Dictionary)];
	std::memcpy(old, &r_dictionary, sizeof(Dictionary));
	new (&r_dictionary) Dictionary();
	destroy_value(ValueType::Dictionary, old);
	Variant key_script;
	Variant script;
	if (p_check.key == ValueType::Void) {
		return true;
	}
	if (!element_script(p_check.key_script, key_script, r_error) || !element_script(p_check.script, script, r_error)) {
		return false;
	}
	r_dictionary.set_typed(uint32_t(variant_type(p_check.key)), p_check.key_class_name, key_script, uint32_t(variant_type(p_check.element)), p_check.class_name, script);
	return true;
}

Variant frozen_copy(const Variant &p_key) {
	Copies copies;
	return copy_containers(p_key, -1, true, copies);
}

// `r_frozen` holds the containers met, by identity, as Copies does.
static void freeze(const Variant &p_key, std::optional<std::unordered_set<uint64_t>> &r_frozen) {
	if (const Box *box = as_box(p_key)) {
		for_each_active_leaf(box->type->type(), box->value(), [&](ValueType p_storage, const uint8_t *p_leaf) {
			if (p_storage == ValueType::Array || p_storage == ValueType::Dictionary || p_storage == ValueType::Variant) {
				freeze(to_variant(p_storage, p_leaf), r_frozen);
			}
		});
		return;
	}
	if (type_of(p_key) != Variant::ARRAY && type_of(p_key) != Variant::DICTIONARY) {
		return;
	}
	auto &frozen = r_frozen ? *r_frozen : r_frozen.emplace();
	if (!frozen.insert(object_id_of(p_key)).second) {
		return;
	}
	if (type_of(p_key) == Variant::ARRAY) {
		Array array = p_key;
		for (int64_t i = 0; i < array.size(); i++) {
			freeze(array[i], r_frozen);
		}
		array.make_read_only();
	} else {
		Dictionary dictionary = p_key;
		const Array keys = dictionary.keys();
		for (int64_t i = 0; i < keys.size(); i++) {
			freeze(keys[i], r_frozen);
			freeze(dictionary[keys[i]], r_frozen);
		}
		dictionary.make_read_only();
	}
}

void freeze(const Variant &p_key) {
	std::optional<std::unordered_set<uint64_t>> frozen;
	freeze(p_key, frozen);
}

bool keys_hold_containers(const Dictionary &p_dictionary) {
	const int64_t key = p_dictionary.get_typed_key_builtin();
	return key == Variant::NIL || key == Variant::ARRAY || key == Variant::DICTIONARY || key == Variant::CALLABLE || is_packed(ValueType(key));
}

Variant::Type variant_type(ValueType p_type) {
	if (p_type == ValueType::Task) {
		return Variant::OBJECT;
	}
	if (p_type == ValueType::Variant || p_type >= ValueType::Count) {
		return Variant::NIL;
	}
	return Variant::Type(uint32_t(p_type));
}

bool has_script(const Variant &p_script, const String &p_path) {
	if (p_path.is_empty()) {
		return true;
	}
	for (Ref<Script> script = p_script; script.is_valid(); script = script->get_base_script()) {
		if (script_path(script) == p_path) {
			return true;
		}
	}
	return false;
}

bool extends_script(const Variant &p_script, const Variant &p_base) {
	const Object *base = p_base.get_validated_object();
	for (Ref<Script> script = p_script; script.is_valid(); script = script->get_base_script()) {
		if (script.ptr() == base) {
			return true;
		}
	}
	return false;
}

namespace {

// As a value is assigned to an element of the type: converted implicitly
// (spec §3.14); None to an object type, which the engine keeps alike for T and
// T?; a live object of the class and script (§3.3).
bool fits_typed(int64_t p_builtin, const StringName &p_class, const Variant &p_script, const Variant &p_value) {
	const Variant::Type want = Variant::Type(p_builtin);
	const Variant::Type have = type_of(p_value);
	if (want == Variant::NIL) {
		return true;
	}
	if (is_none(p_value)) {
		return want == Variant::OBJECT;
	}
	if (want == Variant::OBJECT) {
		const Object *object = have == Variant::OBJECT ? p_value.get_validated_object() : nullptr;
		return object && (p_class.is_empty() || object->is_class(p_class)) && (!p_script.booleanize() || extends_script(object->get_script(), p_script));
	}
	return have == want || converts(have, want);
}

} // namespace

bool is_exactly(const TypeImage &p_type, const Variant &p_value) {
	if (type_of(p_value) != variant_type(p_type.storage)) {
		return false;
	}
	const ValueCheck &check = p_type.check;
	if (p_type.storage == ValueType::Array && check.element != ValueType::Void) {
		const Array array = p_value;
		return exactly_typed(array.get_typed_builtin(), array.get_typed_class_name(), array.get_typed_script(), check.element, check.class_name, check.script);
	}
	if (p_type.storage == ValueType::Dictionary && check.key != ValueType::Void) {
		const Dictionary dictionary = p_value;
		return exactly_typed(dictionary.get_typed_key_builtin(), dictionary.get_typed_key_class_name(), dictionary.get_typed_key_script(), check.key, check.key_class_name, check.key_script) &&
				exactly_typed(dictionary.get_typed_value_builtin(), dictionary.get_typed_value_class_name(), dictionary.get_typed_value_script(), check.element, check.class_name, check.script);
	}
	return true;
}

String untyped_misfit(const Variant &p_container, ElementRole p_role, const Variant &p_value, const TypeImage *p_type) {
	const bool key = p_role == ElementRole::Key || p_role == ElementRole::Keys;
	const auto typed = [&]() {
		if (type_of(p_container) == Variant::ARRAY) {
			return Array(p_container).is_typed();
		}
		const Dictionary dictionary = p_container;
		return key ? dictionary.is_typed_key() : (p_role == ElementRole::Value ? dictionary.is_typed_value() : dictionary.is_typed());
	};
	// A container without types takes anything.
	if (!p_type && !typed()) {
		return String();
	}
	int64_t builtin = Variant::NIL;
	StringName class_name;
	Variant script;
	if (type_of(p_container) == Variant::ARRAY) {
		const Array array = p_container;
		builtin = array.get_typed_builtin();
		class_name = array.get_typed_class_name();
		script = array.get_typed_script();
	} else if (key) {
		const Dictionary dictionary = p_container;
		builtin = dictionary.get_typed_key_builtin();
		class_name = dictionary.get_typed_key_class_name();
		script = dictionary.get_typed_key_script();
	} else if (p_role != ElementRole::Entries) {
		const Dictionary dictionary = p_container;
		builtin = dictionary.get_typed_value_builtin();
		class_name = dictionary.get_typed_value_class_name();
		script = dictionary.get_typed_value_script();
	}
	const TypeImage *item = p_type ? (key ? p_type->key : p_type->item) : nullptr;
	// `p_index` in the Array given, or -1.
	const auto misfit = [&](const Variant &p_item, int64_t p_index) {
		// The whole type, and the engine's, which refuses a freed object (§3.3).
		if (fits_typed(builtin, class_name, script, p_item) && (!item || kept_fits(*item, p_item))) {
			return String();
		}
		const String holds = key ? String("has keys of type") : String("holds");
		// "Array[State] holds State, not 27".
		const String found = item && item->kind == bytecode::TypeKind::Enum && type_of(p_item) == Variant::INT ? String::num_int64(p_item) : describe_value(p_item);
		const String where = p_index < 0 ? String() : vformat(", which the Array given has at index %d", p_index);
		return vformat("%s %s %s, not %s%s.", p_type ? type_description(*p_type) : describe_value(p_container), holds, item ? type_description(*item) : typed_description(builtin, class_name, script, Reader::Diagnostic), found, where);
	};
	switch (p_role) {
		case ElementRole::Element:
		case ElementRole::Key:
		case ElementRole::Value:
			return misfit(p_value, -1);
		case ElementRole::Elements:
		case ElementRole::Keys: {
			const Array items = p_value;
			for (int64_t i = 0; i < items.size(); i++) {
				const String error = misfit(items[i], i);
				if (!error.is_empty()) {
					return error;
				}
			}
			return String();
		}
		case ElementRole::Entries: {
			const Dictionary entries = p_value;
			const Array keys = entries.keys();
			for (int64_t i = 0; i < keys.size(); i++) {
				String error = untyped_misfit(p_container, ElementRole::Key, keys[i], p_type);
				if (error.is_empty()) {
					error = untyped_misfit(p_container, ElementRole::Value, entries[keys[i]], p_type);
				}
				if (!error.is_empty()) {
					return error;
				}
			}
			return String();
		}
	}
	return String();
}

bool is_live_object(const uint8_t *p_slot) {
	const ObjectData &data = object_data(p_slot);
	// A reference keeps a RefCounted object alive; the engine finds any other
	// by its ObjectID only while it lives.
	return data.object && (holds_reference(data) || gdextension_interface::object_get_instance_from_id(data.id));
}

bool same_object(const uint8_t *p_a, bool p_a_optional, const uint8_t *p_b, bool p_b_optional) {
	const auto identity = [](const uint8_t *p_slot, bool p_optional) -> uint64_t {
		const ObjectData &data = object_data(p_slot);
		return !data.object || (p_optional && !is_live_object(p_slot)) ? 0 : data.id;
	};
	return identity(p_a, p_a_optional) == identity(p_b, p_b_optional);
}

Variant outward_variant(const TypeImage &p_type, const uint8_t *p_data) {
	if (p_type.storage == ValueType::Object && p_type.check.nullable && !is_live_object(p_data)) {
		return Variant();
	}
	return to_variant(p_type, p_data);
}

bool check_value_sizes(String &r_error) {
	// The engine's sizes for this build against the bytecode's size table.
	static const struct {
		ValueType type;
		size_t size;
	} sizes[] = {
		{ ValueType::String, sizeof(String) },
		{ ValueType::StringName, sizeof(StringName) },
		{ ValueType::Variant, sizeof(Variant) },
		{ ValueType::Vector3, sizeof(Vector3) },
		{ ValueType::Transform3D, sizeof(Transform3D) },
		{ ValueType::Projection, sizeof(Projection) },
		{ ValueType::Array, sizeof(Array) },
		{ ValueType::Callable, sizeof(Callable) },
		{ ValueType::PackedVector3Array, sizeof(Variant) },
	};
	for (const auto &entry : sizes) {
		if (entry.size > bytecode::value_size(entry.type)) {
			r_error = vformat("%s takes %d bytes in this build, more than the %d the bytecode assumes.", bytecode::value_type_name(entry.type), int64_t(entry.size), bytecode::value_size(entry.type));
			return false;
		}
	}
	return true;
}

} // namespace petrichor
