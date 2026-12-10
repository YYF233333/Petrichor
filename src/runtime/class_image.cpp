#include "runtime/class_image.h"

#include "bytecode/opcodes.h"
#include "runtime/method_callable.h"
#include "runtime/text.h"
#include "runtime/vm.h"

#include <godot_cpp/classes/script.hpp>
#include <godot_cpp/variant/utility_functions.hpp>

#include <algorithm>
#include <cstring>
#include <functional>
#include <iterator>
#include <mutex>
#include <unordered_map>

using namespace godot;

namespace petrichor {

using bytecode::ValueType;

static GDExtensionVariantType engine_type(ValueType p_type) {
	return GDExtensionVariantType(variant_type(p_type));
}

// A signature as a number that is the same for the same signature in every
// image, so that a call compares the one it was compiled against with the
// callee's by comparing two numbers.
static uint32_t signature_id(const std::string &p_key) {
	static std::mutex mutex;
	static std::unordered_map<std::string, uint32_t> ids;
	std::lock_guard<std::mutex> lock(mutex);
	return ids.emplace(p_key, uint32_t(ids.size())).first->second;
}

static uint32_t signature_id(const std::vector<bytecode::TypeDesc> &p_types, const std::vector<bytecode::Slot> &p_params, size_t p_defaults, const bytecode::Slot &p_result, bool p_async, bool p_vararg) {
	return signature_id(bytecode::signature_key(p_types, p_params, p_defaults, p_result, p_async, p_vararg));
}

static std::string signature_key(const bytecode::Module &p_module, const bytecode::Function &p_function) {
	return bytecode::signature_key(p_module.types, p_function.params, p_function.defaults.size(), p_function.result, p_function.is_async, p_function.is_vararg);
}

// A function's frame: its slots, of which those that start dead are not
// made (bytecode::starts_dead()), and the constants it starts with.
static SlotLayout frame_layout(const bytecode::Function &p_function, const std::vector<TypeImage> &p_types) {
	SlotLayout layout = SlotLayout::of(p_function.frame_size, p_function.slots, p_types);
	layout.constructed.erase(std::remove_if(layout.constructed.begin(), layout.constructed.end(), [](const auto &p_slot) { return bytecode::starts_dead(p_slot.second); }), layout.constructed.end());
	layout.presets = p_function.presets;
	return layout;
}

// Whether two slots of two modules have the same type.
static bool same_type(const bytecode::Module &p_a, uint32_t p_type_a, const bytecode::Module &p_b, uint32_t p_type_b) {
	return bytecode::type_key(p_a.types, p_type_a) == bytecode::type_key(p_b.types, p_type_b);
}

namespace {

// The file of a class's path: everything before "::", which an inner class's
// path continues with its names (spec §4.1).
std::string script_file(const std::string &p_path) {
	return p_path.substr(0, p_path.find("::"));
}

// A constant the compiler knows (bytecode/module.h).
Variant known_value(const TypeImage &p_type, const bytecode::Constant &p_constant) {
	if (!p_constant.builtin.empty()) {
		const StringName name = to_godot(p_constant.builtin);
		Variant value; // The engine writes over it.
		gdextension_interface::variant_get_constant_value(engine_type(p_type.storage), name._native_ptr(), value._native_ptr());
		return value;
	}
	if (p_type.kind == bytecode::TypeKind::PayloadEnum) {
		// The variant with its fields at their defaults, in the box that
		// CONST_VALUE copies it out of.
		ValueBuffer value(p_type);
		*reinterpret_cast<int64_t *>(value.data) = p_constant.i;
		return make_box(p_type, value.data, false);
	}
	switch (p_type.storage) {
		case ValueType::Bool:
			return p_constant.b;
		case ValueType::Int:
			return p_constant.i;
		case ValueType::Float:
			return p_constant.f;
		case ValueType::String:
			return to_godot(p_constant.s);
		case ValueType::StringName:
			return StringName(to_godot(p_constant.s));
		case ValueType::NodePath:
			return NodePath(to_godot(p_constant.s));
		default:
			return default_variant(p_type.storage); // None for Object and Variant.
	}
}

// Runs a constants function (bytecode/module.h); false after its program
// error, which it reported.
bool compute_constants(const std::shared_ptr<const ClassImage> &p_image, int32_t p_function) {
	GDExtensionCallError error;
	bool failed = false;
	vm::call(p_image, p_function, InstanceContext(), nullptr, 0, error, &failed);
	return !failed;
}

} // namespace

std::shared_ptr<ClassImage> ClassImage::load_class(bytecode::Module &&p_module, const String &p_path, String &r_error, const std::shared_ptr<const ClassImage> &p_base) {
	if (!check_value_sizes(r_error)) {
		return nullptr;
	}
	auto image = std::make_shared<ClassImage>();
	image->module = std::move(p_module);
	image->base = p_base;
	if (p_base) {
		image->lineage = p_base->lineage;
	}
	image->lineage.push_back(image.get());
	if (image->module.base_script.empty() != !p_base || (p_base && (p_base->path != to_godot(image->module.base_script) || p_base->module.base_class != image->module.base_class || image->module.inherited_members != p_base->module.members.size()))) {
		r_error = "Base script does not match this class. Rebuild the project.";
		return nullptr;
	}
	for (uint32_t i = 0; i < image->module.inherited_members; ++i) {
		const auto &a = image->module.members[i];
		const auto &b = p_base->module.members[i];
		if (a.name != b.name || a.offset != b.offset || !same_type(image->module, a.type, p_base->module, b.type) || a.is_pub != b.is_pub || a.is_export != b.is_export || a.is_onready != b.is_onready || a.must_assign != b.must_assign || a.is_late != b.is_late || a.setter != b.setter || a.getter != b.getter) {
			r_error = "Inherited member layout changed. Rebuild the project.";
			return nullptr;
		}
	}
	for (size_t i = 0; p_base && i < p_base->module.functions.size(); i++) {
		const std::string &name = p_base->module.functions[i].name;
		if (!p_base->module.functions[i].is_lambda && (name.empty() || name[0] != '@') && (i >= image->module.functions.size() || image->module.functions[i].name != name)) {
			r_error = "Base method declaration changed. Rebuild the project.";
			return nullptr;
		}
	}
	image->path = p_path;
	image->source = p_path;
	const bytecode::Module &module = image->module;
	image->global_name = to_godot(module.global_name);
	image->base_class = to_godot(module.base_class);
	image->types = type_images(module.types);
	const std::vector<TypeImage> &types = image->types;

	for (size_t i = 0; i < module.functions.size(); i++) {
		const bytecode::Function &function = module.functions[i];
		const StringName name = to_godot(function.name);
		image->function_names.push_back(name);
		// A lambda is no method of the class (spec §3.11).
		if (function.is_lambda) {
			image->function_origins.emplace_back();
			image->function_signatures.push_back(signature_id(module.types, function.params, function.defaults.size(), function.result, function.is_async, function.is_vararg));
			image->frames.push_back(frame_layout(function, types));
			continue;
		}
		image->function_lookup.insert(name, int(i));
		const int parent = p_base ? p_base->find_function(name) : -1;
		if (!function.name.empty() && function.name[0] != '@') {
			const std::string expected = parent < 0 ? std::string() : signature_key(p_base->module, p_base->module.functions[parent]);
			// Each class's _init() has its own visibility (spec §6.1).
			if (parent >= 0 && function.name != "_init" && (function.is_static != p_base->module.functions[parent].is_static || function.is_pub != p_base->module.functions[parent].is_pub)) {
				r_error = "Base method declaration changed. Rebuild the project.";
				return nullptr;
			}
			if (function.base_signature != expected || (function.is_inherited && (parent < 0 || signature_key(module, function) != expected))) {
				r_error = "Base method signature changed. Rebuild the project.";
				return nullptr;
			}
		}
		FunctionOrigin origin;
		if (function.is_inherited) {
			origin.image = p_base;
			origin.index = parent;
			resolve_function(origin.image, origin.index);
		}
		image->function_origins.push_back(origin);
		if (function.name == "_init") {
			image->user_init = int(i);
		}
		// The checker gave them the engine's signatures (spec §4.6).
		static const char *const virtual_names[] = { "_notification", "_to_string", "_get", "_set", "_get_property_list", "_validate_property", "_property_can_revert", "_property_get_revert" };
		static_assert(std::size(virtual_names) == size_t(Virtual::Count));
		for (size_t v = 0; v < std::size(virtual_names); v++) {
			if (function.name == virtual_names[v]) {
				image->virtuals[v] = int(i);
			}
		}
		image->function_signatures.push_back(signature_id(module.types, function.params, function.defaults.size(), function.result, function.is_async, function.is_vararg));
		for (const std::string &key : function.interface_signatures) {
			image->interface_signatures.push_back({ int(i), signature_id(key) });
		}
		image->frames.push_back(frame_layout(function, types));
	}
	for (size_t i = 0; i < module.members.size(); i++) {
		const StringName name = to_godot(module.members[i].name);
		image->member_names.push_back(name);
		image->member_lookup.insert(name, int(i));
	}
	image->members_layout = SlotLayout::of(std::max<uint32_t>(module.instance_size, 8), module.members, types);
	for (size_t i = 0; i < module.statics.size(); i++) {
		image->static_names.push_back(to_godot(module.statics[i].name));
		image->static_lookup.insert(image->static_names.back(), int(i));
	}
	image->statics = std::make_shared<Statics>(SlotLayout::of(std::max<uint32_t>(module.statics_size, 8), module.statics, types));

	for (const bytecode::EngineCall &call : module.engine_calls) {
		const StringName method = to_godot(call.method);
		image->engine_methods.push_back(method);
		image->engine_static_classes.push_back(call.static_class.empty() ? StringName() : StringName(to_godot(call.static_class)));
		ClassImage::NativeCall &native = image->native_calls.emplace_back();
		native.frees = call.method == "free";
		native.queues_free = call.method == "queue_free";
		if (call.owner.empty()) {
			continue;
		}
		const StringName owner = to_godot(call.owner);
		native.bind = gdextension_interface::classdb_get_method_bind(owner._native_ptr(), method._native_ptr(), call.hash);
		if (!native.bind) {
			r_error = vformat("the engine has no method %s.%s() with this signature", owner, method);
			return nullptr;
		}
		native.direct = std::find(call.params.begin(), call.params.end(), ValueType::Variant) == call.params.end();
		for (size_t d = 0; d < call.defaults.size(); d++) {
			const ValueType type = call.params[call.params.size() - call.defaults.size() + d];
			Variant value = UtilityFunctions::str_to_var(to_godot(call.defaults[d]));
			// The engine converts a default of another type, such as 0 for a float.
			if (type != ValueType::Variant && type != ValueType::Object) {
				value = UtilityFunctions::type_convert(value, variant_type(type));
			}
			const NativeValue &stored = image->natives.emplace_back(type);
			if (!from_variant(type, value, stored.data())) {
				r_error = vformat("a default value of %s.%s() does not fit its parameter", owner, method);
				return nullptr;
			}
			native.defaults.push_back(engine_value(type, stored.data()));
		}
		if (!fast_paths.engine_calls) {
			native.bind = nullptr; // Found all the same, and called by name.
		}
	}
	for (const bytecode::PropertyAccess &property : module.properties) {
		image->properties.push_back(to_godot(property.name));
	}
	for (const bytecode::UtilityCall &call : module.utility_calls) {
		const StringName name = to_godot(call.function);
		const GDExtensionPtrUtilityFunction pointer = gdextension_interface::variant_get_ptr_utility_function(name._native_ptr(), call.hash);
		if (!pointer) {
			r_error = "the engine has no utility function " + to_godot(call.function) + " with this signature";
			return nullptr;
		}
		// The engine's wrapi() overflows on spans beyond int64 and traps on
		// INT64_MIN % -1 (core/math/math_funcs.h:654-656), and its wrap() cuts
		// ints to 32 bits (core/variant/variant_utility.cpp:616); both run as
		// the compiler folds them.
		if (call.function == "wrapi") {
			image->utilities.push_back([](void *r_ret, const GDExtensionConstTypePtr *p_args, int) {
				*static_cast<int64_t *>(r_ret) = bytecode::int_wrapi(*static_cast<const int64_t *>(p_args[0]), *static_cast<const int64_t *>(p_args[1]), *static_cast<const int64_t *>(p_args[2]));
			});
			continue;
		}
		if (call.function == "wrap") {
			static const GDExtensionPtrUtilityFunction engine_wrap = pointer;
			image->utilities.push_back([](void *r_ret, const GDExtensionConstTypePtr *p_args, int p_count) {
				const Variant &v = *static_cast<const Variant *>(p_args[0]);
				const Variant &lo = *static_cast<const Variant *>(p_args[1]);
				const Variant &hi = *static_cast<const Variant *>(p_args[2]);
				if (type_of(v) == Variant::INT && type_of(lo) == Variant::INT && type_of(hi) == Variant::INT) {
					*static_cast<Variant *>(r_ret) = bytecode::int_wrapi(int64_t(v), int64_t(lo), int64_t(hi));
					return;
				}
				engine_wrap(r_ret, p_args, p_count);
			});
			continue;
		}
		image->utilities.push_back(pointer);
	}
	for (const bytecode::OperatorCall &call : module.operators) {
		const GDExtensionVariantType right = call.right == ValueType::Void ? GDEXTENSION_VARIANT_TYPE_NIL : engine_type(call.right);
		const GDExtensionPtrOperatorEvaluator pointer = gdextension_interface::variant_get_ptr_operator_evaluator(GDExtensionVariantOperator(call.op), engine_type(call.left), right);
		if (!pointer) {
			r_error = vformat("the engine has no operator %d for %s and %s", call.op, bytecode::value_type_name(call.left), bytecode::value_type_name(call.right));
			return nullptr;
		}
		image->evaluators.push_back(pointer);
	}
	for (const bytecode::FieldAccess &field : module.fields) {
		const StringName name = to_godot(field.name);
		const GDExtensionPtrGetter getter = gdextension_interface::variant_get_ptr_getter(engine_type(field.base), name._native_ptr());
		const GDExtensionPtrSetter setter = gdextension_interface::variant_get_ptr_setter(engine_type(field.base), name._native_ptr());
		if (!getter || !setter) {
			r_error = vformat("%s has no member %s", bytecode::value_type_name(field.base), name);
			return nullptr;
		}
		image->getters.push_back(getter);
		image->setters.push_back(setter);
	}
	for (const bytecode::ConstructorCall &call : module.constructors) {
		const GDExtensionPtrConstructor pointer = gdextension_interface::variant_get_ptr_constructor(engine_type(call.type), int32_t(call.index));
		if (!pointer) {
			r_error = vformat("%s has no constructor %d", bytecode::value_type_name(call.type), call.index);
			return nullptr;
		}
		image->constructors.push_back(pointer);
	}
	for (const bytecode::BuiltinMethodCall &call : module.builtin_methods) {
		const StringName name = to_godot(call.method);
		// The engine finds the method by its hash; the parameter types recorded
		// with it come from the compiler.
		const GDExtensionPtrBuiltInMethod pointer = gdextension_interface::variant_get_ptr_builtin_method(engine_type(call.base), name._native_ptr(), call.hash);
		if (!pointer) {
			r_error = vformat("%s has no method %s with this signature", bytecode::value_type_name(call.base), name);
			return nullptr;
		}
		ClassImage::BuiltinCall &entry = image->builtin_calls.emplace_back();
		entry.method = pointer;
		entry.container = bytecode::find_container_method(call.base, call.method);
		entry.calls_callable = call.base == ValueType::Callable && call.method == "call";
		entry.runs_callable = entry.calls_callable || (call.base == ValueType::Callable && call.method == "callv");
		// Every Callable an Array's method takes, it calls (core/variant/array.h:136-165; ed1daf0).
		const auto callback = std::find(call.params.begin(), call.params.end(), ValueType::Callable);
		entry.callback = call.base == ValueType::Array && callback != call.params.end() ? int8_t(callback - call.params.begin()) : -1;
		if (call.is_vararg) {
			entry.vararg = name;
		}
		entry.plain = fast_paths.builtin_calls && bytecode::is_plain(call) && entry.callback < 0;
		entry.quiet = !bytecode::runs_code(call);
	}
	for (const bytecode::ClassRef &ref : module.classes) {
		image->classes.push_back(to_godot(ref.name));
		image->class_scripts.push_back(to_godot(ref.script));
		image->class_interfaces.push_back(ref.interface_name.empty() ? String() : to_godot(ref.script + "::" + ref.interface_name));
	}
	for (const bytecode::MethodCall &call : module.method_calls) {
		image->method_names.push_back(to_godot(call.method));
		image->call_signatures.push_back(signature_id(module.types, call.params, call.defaults, call.result, call.is_async, call.is_vararg));
	}
	image->member_links.reset(new std::atomic<uint64_t>[module.properties.size()]());
	image->method_links.reset(new std::atomic<uint64_t>[module.method_calls.size()]());
	image->class_links.reset(new std::atomic<const ClassLink *>[module.classes.size()]());
	image->autoload_links.reset(new std::atomic<const ClassLink *>[module.constants.size()]());
	// Each constant once (spec §4.5), its containers read-only at every level,
	// as GDScript makes them (modules/gdscript/gdscript_analyzer.cpp:5318-5367).
	// What the compiler knows is set here, the rest by the constants functions,
	// which a module compiled for declarations only has none of: it loads no
	// resources (pub_constant()).
	for (const bytecode::Constant &constant : module.constants) {
		const TypeImage &type = types[constant.type];
		image->values.push_back(constant.computed ? Variant() : known_value(type, constant));
		if (!constant.builtin.empty() && image->values.back().get_type() != variant_type(type.storage)) {
			r_error = vformat("the engine has no %s constant %s", bytecode::value_type_name(type.storage), to_godot(constant.builtin));
			return nullptr;
		}
		freeze(image->values.back());
		const bool own_layout = type.kind == bytecode::TypeKind::Value || type.kind == bytecode::TypeKind::Array || type.kind == bytecode::TypeKind::Dictionary;
		if (!own_layout || type.storage == ValueType::Void || type.storage == ValueType::Object || type.storage == ValueType::Variant) {
			image->native_values.push_back(nullptr);
			continue;
		}
		uint8_t *stored = image->natives.emplace_back(type.storage).data();
		from_variant(type, image->values.back(), stored, false);
		image->native_values.push_back(stored);
	}
	if (module.constants_function >= 0 && !compute_constants(image, module.constants_function)) {
		r_error = "A constant could not be computed. Rebuild the project.";
		return nullptr;
	}
	return image;
}

std::shared_ptr<const ClassImage> ClassImage::load(bytecode::Module &&p_module, const String &p_path, String &r_error, const std::shared_ptr<const ClassImage> &p_base, const BaseLoader &p_bases) {
	// A base held through its file's image, which a class of that file extends.
	const std::shared_ptr<ClassImage> image = load_class(std::move(p_module), p_path, r_error, p_base && !p_base.use_count() ? p_base->self() : p_base);
	if (!image || image->module.inner_classes.empty()) {
		return image;
	}
	// The inner classes (spec §4.1), each after its base when that is a class
	// of this file; the base of any other comes from `p_bases`, or from the
	// current image of its script. A base of this file is not held, as this
	// image holds them all and those who hold any of them hold this image
	// (self()): an inner class extending the class around it would hold it,
	// which holds the inner class.
	const std::string file = to_utf8(p_path);
	std::unordered_map<std::string, std::shared_ptr<ClassImage>> loaded{ { file, image } };
	std::vector<std::string> loading;
	std::function<std::shared_ptr<ClassImage>(const std::string &)> at = [&](const std::string &p_inner) -> std::shared_ptr<ClassImage> {
		const auto found = loaded.find(p_inner);
		if (found != loaded.end()) {
			return found->second;
		}
		if (std::find(loading.begin(), loading.end(), p_inner) != loading.end()) {
			r_error = "Inheritance cycle in compiled scripts.";
			return nullptr;
		}
		const bytecode::Module *module = &image->module;
		for (size_t at_name = p_inner.find("::"); module && at_name != std::string::npos;) {
			const size_t next = p_inner.find("::", at_name + 2);
			const std::string name = p_inner.substr(at_name + 2, next == std::string::npos ? next : next - at_name - 2);
			const auto inner = std::find_if(module->inner_classes.begin(), module->inner_classes.end(), [&](const bytecode::Module &p_module) { return p_module.name == name; });
			module = inner == module->inner_classes.end() ? nullptr : &*inner;
			at_name = next;
		}
		if (!module || script_file(p_inner) != file) {
			r_error = "Base script " + to_godot(p_inner) + " is not in the compiled script. Rebuild the project.";
			return nullptr;
		}
		loading.push_back(p_inner);
		std::shared_ptr<const ClassImage> base;
		if (!module->base_script.empty()) {
			const String base_path = to_godot(module->base_script);
			base = script_file(module->base_script) == file ? std::shared_ptr<const ClassImage>(std::shared_ptr<const ClassImage>(), at(module->base_script).get()) : (p_bases ? p_bases(base_path) : script_image(base_path));
			if (!base) {
				if (r_error.is_empty()) {
					r_error = "Base script " + base_path + " could not be loaded. Rebuild the project.";
				}
				return nullptr;
			}
		}
		loading.pop_back();
		bytecode::Module copy = *module;
		copy.inner_classes.clear(); // Each inner class's own image has them.
		const std::shared_ptr<ClassImage> inner = load_class(std::move(copy), to_godot(p_inner), r_error, base);
		if (inner) {
			inner->source = image->source;
			inner->file_image = image.get();
			loaded[p_inner] = inner;
		}
		return inner;
	};
	const std::function<bool(ClassImage &, const bytecode::Module &, const std::string &)> attach = [&](ClassImage &r_outer, const bytecode::Module &p_module, const std::string &p_outer) {
		for (const bytecode::Module &module : p_module.inner_classes) {
			const std::string path = p_outer + "::" + module.name;
			const std::shared_ptr<ClassImage> inner = at(path);
			if (!inner || !attach(*inner, module, path)) {
				return false;
			}
			r_outer.inner_classes.push_back(inner);
		}
		return true;
	};
	return attach(*image, image->module, file) ? image : nullptr;
}

std::shared_ptr<const ClassImage> ClassImage::find_class(const String &p_path) const {
	if (p_path == path) {
		return self();
	}
	for (const std::shared_ptr<const ClassImage> &inner : inner_classes) {
		if (p_path == inner->path || p_path.begins_with(inner->path + String("::"))) {
			return inner->find_class(p_path);
		}
	}
	return nullptr;
}
bool pub_constant(const ClassImage &p_image, const StringName &p_name, Variant &r_value) {
	for (const bytecode::NamedConstant &constant : p_image.module.named_constants) {
		if (!constant.is_pub || to_godot(constant.name) != String(p_name)) {
			continue;
		}
		if (constant.reflected >= 0) {
			r_value = reflected_value(p_image, constant.reflected);
			freeze(r_value);
			return true;
		}
		// A value in a box crosses encoded (spec §10.1).
		const TypeImage &type = p_image.types[p_image.module.constants[constant.constant].type];
		const uint8_t *boxed = opened(type, p_image.values[constant.constant]);
		r_value = boxed ? to_variant(type, boxed) : p_image.values[constant.constant];
		unshare(r_value); // A packed array read from a constant is a copy (spec §3.8).
		return true;
	}
	return false;
}

Variant reflected_value(const ClassImage &p_image, int32_t p_index) {
	if (p_index < 0) {
		return Variant();
	}
	const Variant index = p_index;
	const Variant *args[] = { &index };
	GDExtensionCallError error;
	return vm::call(p_image.self(), p_image.module.reflected_function, InstanceContext(), args, 1, error);
}

bool ClassImage::fits_class(GDExtensionObjectPtr p_object, uint32_t p_index) const {
	const String &path = class_scripts[p_index];
	const bool scripted = !path.is_empty() && class_interfaces[p_index].is_empty();
	// Until the class is linked, its path finds it among the object's
	// classes, so that a class that is not loaded is not looked for: one named
	// only as a type is not loaded (spec §2.1).
	const bool linked = scripted && class_links[p_index].load(std::memory_order_relaxed);
	// An object of this language is of the class when its image has the
	// class's script at the depth of the class, which also makes it of the
	// engine class the script extends. Other objects, and the placeholders of
	// the editor, compare their scripts along their bases.
	if (const InstanceStorage *storage = scripted ? instance_storage(p_object) : nullptr) {
		const std::vector<const ClassImage *> &have = storage->layout().lineage;
		if (!linked && std::none_of(have.begin(), have.end(), [&](const ClassImage *p_image) { return p_image->path == path; })) {
			return false;
		}
		if (const ClassLink *link = link_class(p_index, false)) {
			const size_t depth = link->image->lineage.size() - 1;
			return depth < have.size() && have[depth]->script == link->image->script;
		}
	}
	Object *object = internal::get_object_instance_binding(p_object);
	if (!object->is_class(classes[p_index])) {
		return false;
	}
	if (!class_interfaces[p_index].is_empty()) {
		return implements_interface(object, class_interfaces[p_index]);
	}
	if (!scripted) {
		return true;
	}
	const Variant script = object->get_script();
	if (!linked && !has_script(script, path)) {
		return false;
	}
	const ClassLink *link = link_class(p_index, false);
	return link ? extends_script(script, link->object) : has_script(script, path);
}

namespace {
std::atomic<uint32_t> generation{ 1 }; // Links start at 0, made in no generation.

std::mutex autoloads_mutex;
HashMap<StringName, Variant> *autoloads = nullptr; // Made at the first registration.
} // namespace

uint32_t link_generation() {
	return generation.load(std::memory_order_acquire);
}

void next_link_generation() {
	generation.fetch_add(1, std::memory_order_release);
}

void register_autoload(const StringName &p_name, const Variant &p_node) {
	{
		std::lock_guard<std::mutex> lock(autoloads_mutex);
		if (!autoloads) {
			autoloads = new HashMap<StringName, Variant>();
		}
		(*autoloads)[p_name] = p_node;
	}
	next_link_generation();
}

void clear_autoloads() {
	std::lock_guard<std::mutex> lock(autoloads_mutex);
	delete autoloads;
	autoloads = nullptr;
}

const ClassImage::ClassLink *ClassImage::keep_link(std::atomic<const ClassLink *> &r_link, uint32_t p_generation, const ClassImage *p_image, const Variant &p_object) const {
	std::lock_guard<std::mutex> lock(link_mutex);
	const ClassLink *link = class_link_records.emplace_back(new ClassLink{ p_generation, p_image, p_object }).get();
	r_link.store(link, std::memory_order_release);
	return link;
}

const ClassImage::ClassLink *ClassImage::link_class(uint32_t p_class, bool p_load) const {
	// Read before the image: a script that gets a new image meanwhile counts
	// it after, and the link is of a generation before it.
	const uint32_t now = link_generation();
	const ClassLink *link = class_links[p_class].load(std::memory_order_acquire);
	if (link && link->generation == now) {
		return link;
	}
	// The script is loaded outside the lock, as it may run code that loads more.
	const Variant script = link ? link->object : class_script(class_scripts[p_class], p_load);
	const std::shared_ptr<const ClassImage> current = linked_image(script);
	return current ? keep_link(class_links[p_class], now, current.get(), script) : nullptr;
}

const ClassImage::ClassLink *ClassImage::link_singleton(uint32_t p_class) const {
	const uint32_t now = link_generation();
	const ClassLink *link = class_links[p_class].load(std::memory_order_acquire);
	if (link && link->generation == now) {
		return link;
	}
	const GDExtensionObjectPtr singleton = gdextension_interface::global_get_singleton(classes[p_class]._native_ptr());
	return singleton ? keep_link(class_links[p_class], now, nullptr, object_variant(singleton)) : nullptr;
}

const ClassImage::ClassLink *ClassImage::link_autoload(uint32_t p_constant) const {
	const uint32_t now = link_generation();
	const ClassLink *link = autoload_links[p_constant].load(std::memory_order_acquire);
	if (link && link->generation == now) {
		return link;
	}
	Variant node;
	{
		std::lock_guard<std::mutex> lock(autoloads_mutex);
		const StringName name = values[p_constant];
		const Variant *found = autoloads ? autoloads->getptr(name) : nullptr;
		node = found ? *found : Variant();
	}
	return is_none(node) || type_of(node) != Variant::OBJECT ? nullptr : keep_link(autoload_links[p_constant], now, nullptr, node);
}

std::shared_ptr<const ClassImage> ClassImage::self() const {
	return file_image ? std::shared_ptr<const ClassImage>(file_image->shared_from_this(), this) : shared_from_this();
}

void ClassImage::retire() const {
	retired->store(true, std::memory_order_relaxed);
	for (const std::shared_ptr<const ClassImage> &inner : inner_classes) {
		inner->retire();
	}
}

void ClassImage::resolve_function(std::shared_ptr<const ClassImage> &r_image, int &r_index) {
	const FunctionOrigin origin = r_image->function_origins[r_index];
	if (origin.image) {
		r_image = origin.image;
		r_index = origin.index;
	}
}

bool ClassImage::has_signature(const StringName &p_name, uint32_t p_signature) const {
	for (const ClassImage *image = this; image; image = image->base.get()) {
		const int index = image->find_function(p_name);
		const auto &others = image->interface_signatures;
		if (index >= 0 && (image->function_signatures[index] == p_signature || std::find(others.begin(), others.end(), std::pair(index, p_signature)) != others.end())) {
			return true;
		}
	}
	return false;
}

int ClassImage::find_function(const StringName &p_name) const {
	const int *index = function_lookup.getptr(p_name);
	return index ? *index : -1;
}

int ClassImage::find_member(const StringName &p_name) const {
	const int *index = member_lookup.getptr(p_name);
	return index ? *index : -1;
}

int ClassImage::find_static(const StringName &p_name) const {
	const int *index = static_lookup.getptr(p_name);
	return index ? *index : -1;
}

void ClassImage::finish_constants() const {
	// Once, though the image is set again.
	std::call_once(finished, [&] {
		if (module.waiting_function >= 0) {
			compute_constants(self(), module.waiting_function);
		}
	});
	for (const std::shared_ptr<const ClassImage> &inner : inner_classes) {
		inner->finish_constants();
	}
}

void ClassImage::set_constant(uint32_t p_index, const uint8_t *p_value) const {
	// One that waits keeps what it took from the image before (adopt_constants()).
	if (values[p_index].get_type() != Variant::NIL) {
		return;
	}
	const TypeImage &type = types[module.constants[p_index].type];
	values[p_index] = to_variant(type, p_value);
	freeze(values[p_index]);
	if (native_values[p_index]) {
		copy_value(type, native_values[p_index], p_value);
	}
}

bool ClassImage::waits() const {
	return module.waiting_function >= 0 || std::any_of(inner_classes.begin(), inner_classes.end(), [](const std::shared_ptr<const ClassImage> &p_inner) { return p_inner->waits(); });
}

void ClassImage::adopt_statics(const ClassImage &p_previous, bool p_same_text) const {
	if (!p_same_text || module.static_text == p_previous.module.static_text) {
		statics = p_previous.statics;
	}
	for (const std::shared_ptr<const ClassImage> &inner : inner_classes) {
		if (const std::shared_ptr<const ClassImage> previous = p_previous.find_class(inner->path)) {
			inner->adopt_statics(*previous, p_same_text);
		}
	}
}

void ClassImage::adopt_constants(const ClassImage &p_previous) const {
	for (size_t i = 0; i < module.named_constants.size(); i++) {
		const uint32_t at = module.named_constants[i].constant;
		const uint32_t from = p_previous.module.named_constants[i].constant;
		values[at] = p_previous.values[from];
		if (native_values[at]) {
			copy_value(types[module.constants[at].type], native_values[at], p_previous.native_values[from]);
		}
	}
	for (const std::shared_ptr<const ClassImage> &inner : inner_classes) {
		if (const std::shared_ptr<const ClassImage> previous = p_previous.find_class(inner->path)) {
			inner->adopt_constants(*previous);
		}
	}
}

void ClassImage::clear_values() const {
	// The values go once the variables and constants hold defaults, in case
	// releasing one runs code that reads them.
	if (statics) {
		Statics cleared(statics->layout);
		std::swap(cleared.data, statics->data);
	}
	std::vector<Variant> released(values.size());
	std::swap(released, values);
	HashMap<uint32_t, Variant> unloaded;
	{
		std::lock_guard<std::mutex> lock(loading);
		unloaded = loaded;
		loaded.clear();
	}
	// The scripts of the classes it links, which may link it in turn.
	std::vector<std::unique_ptr<const ClassLink>> unlinked;
	{
		std::lock_guard<std::mutex> lock(link_mutex);
		for (size_t i = 0; i < module.classes.size(); i++) {
			class_links[i].store(nullptr, std::memory_order_relaxed);
		}
		for (size_t i = 0; i < module.constants.size(); i++) {
			autoload_links[i].store(nullptr, std::memory_order_relaxed);
		}
		std::swap(unlinked, class_link_records);
	}
	for (uint32_t index = 0; index < native_values.size(); index++) {
		if (native_values[index]) {
			clear_value(types[module.constants[index].type], native_values[index], false);
		}
	}
	for (const std::shared_ptr<const ClassImage> &inner : inner_classes) {
		inner->clear_values();
	}
}

Statics::Statics(const SlotLayout &p_layout) :
		layout(p_layout), data(new uint64_t[p_layout.size / 8 + 1]()) {
	layout.construct(at(0));
}

Statics::~Statics() {
	layout.destroy(at(0));
}

/* Hot reload */

namespace {

// Two modules compared with each other, so that their types are compared by
// what they are rather than by index.
struct ModulePair {
	const bytecode::Module &a;
	const bytecode::Module &b;

	bool same_type(uint32_t p_a, uint32_t p_b) const { return ::petrichor::same_type(a, p_a, b, p_b); }

	// Floats by their bits: NAN is no change, and -0.0 is one; a value the
	// engine computes by what it is computed from.
	bool same_constant(const bytecode::Constant &p_a, const bytecode::Constant &p_b) const {
		return same_type(p_a.type, p_b.type) && p_a.b == p_b.b && p_a.i == p_b.i && std::memcmp(&p_a.f, &p_b.f, sizeof(p_a.f)) == 0 && p_a.s == p_b.s && p_a.builtin == p_b.builtin && p_a.computed == p_b.computed;
	}

	bool same_slot(const bytecode::Slot &p_a, const bytecode::Slot &p_b) const {
		return p_a.name == p_b.name && same_type(p_a.type, p_b.type);
	}
};

template <typename T, typename Same>
bool same_prefix(const std::vector<T> &p_a, const std::vector<T> &p_b, uint32_t p_count, Same p_same) {
	for (uint32_t i = 0; i < p_count; i++) {
		if (!p_same(p_a[i], p_b[i])) {
			return false;
		}
	}
	return true;
}

// The same instructions and constants, apart from the lines LINE records,
// which change when a line is added above the members.
bool same_code(const bytecode::Module &p_a, int32_t p_function_a, const bytecode::Module &p_b, int32_t p_function_b) {
	if ((p_function_a < 0) != (p_function_b < 0)) {
		return false;
	}
	if (p_function_a < 0) {
		return true;
	}
	const std::vector<uint32_t> &a = p_a.functions[p_function_a].code;
	const std::vector<uint32_t> &b = p_b.functions[p_function_b].code;
	if (a.size() != b.size() || p_a.functions[p_function_a].presets != p_b.functions[p_function_b].presets || p_a.functions[p_function_a].other_members != p_b.functions[p_function_b].other_members) {
		return false;
	}
	for (size_t pc = 0; pc < a.size();) {
		const size_t length = bytecode::instruction_length(a.data() + pc);
		if (a[pc] != b[pc] || (bytecode::Op(a[pc]) != bytecode::Op::LINE && !std::equal(a.begin() + pc, a.begin() + pc + length, b.begin() + pc))) {
			return false;
		}
		pc += length;
	}
	return true;
}

// The init and ready functions and the table entries they use.
bool same_initializers(const bytecode::Module &p_a, const bytecode::Module &p_b) {
	if (!same_code(p_a, p_a.init_function, p_b, p_b.init_function) || !same_code(p_a, p_a.ready_function, p_b, p_b.ready_function)) {
		return false;
	}
	const bytecode::TablePrefix &x = p_a.init_tables;
	const bytecode::TablePrefix &y = p_b.init_tables;
	if (x.types != y.types || x.constants != y.constants || x.engine_calls != y.engine_calls || x.properties != y.properties || x.utility_calls != y.utility_calls || x.operators != y.operators ||
			x.fields != y.fields || x.constructors != y.constructors || x.builtin_methods != y.builtin_methods || x.classes != y.classes || x.method_calls != y.method_calls) {
		return false;
	}
	// The code refers to the same types by the same indices.
	const ModulePair pair{ p_a, p_b };
	return same_prefix(p_a.types, p_b.types, x.types, [](const auto &a, const auto &b) { return a == b; }) &&
			same_prefix(p_a.constants, p_b.constants, x.constants, [&](const auto &a, const auto &b) { return pair.same_constant(a, b); }) &&
			same_prefix(p_a.engine_calls, p_b.engine_calls, x.engine_calls, [](const auto &a, const auto &b) { return a == b; }) &&
			same_prefix(p_a.properties, p_b.properties, x.properties, [](const auto &a, const auto &b) { return a.name == b.name && a.type == b.type; }) &&
			same_prefix(p_a.utility_calls, p_b.utility_calls, x.utility_calls, [](const auto &a, const auto &b) { return a.function == b.function && a.hash == b.hash && a.is_vararg == b.is_vararg && a.params == b.params && a.return_type == b.return_type && a.result_type == b.result_type; }) &&
			same_prefix(p_a.operators, p_b.operators, x.operators, [](const auto &a, const auto &b) { return a.op == b.op && a.left == b.left && a.right == b.right && a.result == b.result; }) &&
			same_prefix(p_a.fields, p_b.fields, x.fields, [](const auto &a, const auto &b) { return a.base == b.base && a.name == b.name && a.type == b.type; }) &&
			same_prefix(p_a.constructors, p_b.constructors, x.constructors, [](const auto &a, const auto &b) { return a.type == b.type && a.index == b.index && a.params == b.params; }) &&
			same_prefix(p_a.builtin_methods, p_b.builtin_methods, x.builtin_methods, [](const auto &a, const auto &b) { return a.base == b.base && a.method == b.method && a.hash == b.hash && a.is_vararg == b.is_vararg && a.is_const == b.is_const && a.is_static == b.is_static && a.params == b.params && a.return_type == b.return_type && a.result_type == b.result_type; }) &&
			same_prefix(p_a.classes, p_b.classes, x.classes, [](const auto &a, const auto &b) { return a == b; }) &&
			same_prefix(p_a.method_calls, p_b.method_calls, x.method_calls, [&](const auto &a, const auto &b) { return a.method == b.method && a.static_class == b.static_class && bytecode::signature_key(p_a.types, a.params, a.defaults, a.result, a.is_async, a.is_vararg) == bytecode::signature_key(p_b.types, b.params, b.defaults, b.result, b.is_async, b.is_vararg); });
}

} // namespace

bool ClassImage::same_declarations(const ClassImage &p_other) const {
	const bytecode::Module &a = module;
	const bytecode::Module &b = p_other.module;
	// Those the class declares, which come first; lambdas belong to the bodies
	// they are in (spec §3.11, §12.4).
	const auto declared = [](const bytecode::Module &p_module) {
		const std::initializer_list<int32_t> generated = { p_module.init_function, p_module.ready_function, p_module.static_init_function, p_module.constants_function, p_module.waiting_function, p_module.reflected_function };
		size_t count = 0;
		while (count < p_module.functions.size() && !p_module.functions[count].is_lambda && std::find(generated.begin(), generated.end(), int32_t(count)) == generated.end()) {
			count++;
		}
		return count;
	};
	// A base of the same file is compared with the file's classes.
	if (a.base_script != b.base_script || bool(base) != bool(p_other.base) || (base && script_file(to_utf8(base->path)) != script_file(to_utf8(path)) && !base->same_declarations(*p_other.base))) {
		return false;
	}
	if (a.declarations_only || b.declarations_only) {
		return false;
	}
	if (a.global_name != b.global_name || a.base_class != b.base_class || a.is_abstract != b.is_abstract || a.is_tool != b.is_tool || a.instance_size != b.instance_size || a.members.size() != b.members.size() || declared(a) != declared(b)) {
		return false;
	}
	// @parent, without the line it is reported at.
	const auto parent = [](const bytecode::Module &p_module) { return p_module.parent_class < 0 ? bytecode::ClassRef() : p_module.classes[p_module.parent_class]; };
	if (!(parent(a) == parent(b))) {
		return false;
	}
	const ModulePair pair{ a, b };
	for (size_t i = 0; i < a.members.size(); i++) {
		const bytecode::Member &x = a.members[i];
		const bytecode::Member &y = b.members[i];
		if (!pair.same_slot(x, y) || x.offset != y.offset || x.is_onready != y.is_onready || x.is_late != y.is_late || x.setter != y.setter || x.getter != y.getter ||
				x.is_pub != y.is_pub || x.is_export != y.is_export || x.hint != y.hint || x.hint_string != y.hint_string || x.usage != y.usage || x.has_initial != y.has_initial) {
			return false;
		}
	}
	// Their initializers belong to a body, which does not run again (spec §4.8).
	if (a.statics.size() != b.statics.size() || a.statics_size != b.statics_size || a.static_unload != b.static_unload) {
		return false;
	}
	for (size_t i = 0; i < a.statics.size(); i++) {
		const bytecode::Member &x = a.statics[i];
		const bytecode::Member &y = b.statics[i];
		if (x.name != y.name || !pair.same_slot(x, y) || x.offset != y.offset || x.is_pub != y.is_pub || x.is_late != y.is_late || x.setter != y.setter || x.getter != y.getter || x.has_initial != y.has_initial) {
			return false;
		}
	}
	if (a.groups.size() != b.groups.size() || a.signals.size() != b.signals.size()) {
		return false;
	}
	for (size_t i = 0; i < a.signals.size(); i++) {
		const bytecode::SignalInfo &x = a.signals[i];
		const bytecode::SignalInfo &y = b.signals[i];
		if (x.name != y.name || x.is_pub != y.is_pub || x.params.size() != y.params.size()) {
			return false;
		}
		for (size_t p = 0; p < x.params.size(); p++) {
			if (!pair.same_slot(x.params[p], y.params[p])) {
				return false;
			}
		}
	}
	for (size_t i = 0; i < a.groups.size(); i++) {
		const bytecode::ExportGroup &x = a.groups[i];
		const bytecode::ExportGroup &y = b.groups[i];
		if (x.name != y.name || x.prefix != y.prefix || x.level != y.level || x.before_member != y.before_member) {
			return false;
		}
	}
	if (a.interfaces != b.interfaces || a.named_constants.size() != b.named_constants.size()) {
		return false;
	}
	// Other classes may have been compiled with a constant's value (spec §4.5).
	for (size_t i = 0; i < a.named_constants.size(); i++) {
		const bytecode::NamedConstant &x = a.named_constants[i];
		const bytecode::NamedConstant &y = b.named_constants[i];
		if (x.name != y.name || x.is_pub != y.is_pub || !pair.same_constant(a.constants[x.constant], b.constants[y.constant])) {
			return false;
		}
	}
	// Initializers belong to the declarations, not to a body.
	if (!same_initializers(a, b)) {
		return false;
	}
	// Signatures; the line, the frame and the code belong to the body.
	for (size_t i = 0; i < declared(a); i++) {
		const bytecode::Function &x = a.functions[i];
		const bytecode::Function &y = b.functions[i];
		if (x.is_inherited != y.is_inherited || x.base_signature != y.base_signature || x.interface_signatures != y.interface_signatures || x.name != y.name || !pair.same_slot(x.result, y.result) || x.is_pub != y.is_pub || x.is_override != y.is_override ||
				x.is_async != y.is_async || x.is_static != y.is_static || !(x.rpc == y.rpc) || x.is_abstract != y.is_abstract || x.params.size() != y.params.size() || x.defaults.size() != y.defaults.size() || x.is_vararg != y.is_vararg) {
			return false;
		}
		// Default values are code, which belongs to the body (spec §4.6).
		for (size_t p = 0; p < x.params.size(); p++) {
			if (!pair.same_slot(x.params[p], y.params[p])) {
				return false;
			}
		}
	}
	if (inner_classes.size() != p_other.inner_classes.size()) {
		return false;
	}
	for (size_t i = 0; i < inner_classes.size(); i++) {
		const bytecode::Module &x = inner_classes[i]->module;
		const bytecode::Module &y = p_other.inner_classes[i]->module;
		if (x.name != y.name || x.is_pub != y.is_pub || !inner_classes[i]->same_declarations(*p_other.inner_classes[i])) {
			return false;
		}
	}
	return true;
}

} // namespace petrichor
