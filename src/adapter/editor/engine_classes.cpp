#include "adapter/editor/engine_classes.h"

#ifdef TOOLS_ENABLED
#include "adapter/text.h"
#include "compiler/builtin_api.h"

#include <godot_cpp/classes/class_db_singleton.hpp>
#include <godot_cpp/classes/engine.hpp>
#include <godot_cpp/classes/global_constants.hpp>
#include <godot_cpp/classes/worker_thread_pool.hpp>
#include <godot_cpp/variant/typed_array.hpp>
#include <godot_cpp/variant/utility_functions.hpp>

#include <mutex>
#include <set>
#include <string>
#include <vector>

using namespace godot;

namespace petrichor {

namespace snapshot = compiler::snapshot;

namespace {

int64_t number(const Dictionary &p_info, const char *p_key) {
	return p_info.get(p_key, 0);
}

std::string text(const Dictionary &p_info, const char *p_key) {
	return utf8_of(p_info.get(p_key, String()));
}

// The fields of a PropertyInfo that tell its type, as core/extension/extension_api_dump.cpp
// reads them (get_property_info_type_name(); 6b1d992).
snapshot::EngineType type_of(const Dictionary &p_info) {
	snapshot::EngineType type;
	type.variant = uint8_t(number(p_info, "type"));
	type.class_name = text(p_info, "class_name");
	type.hint = uint32_t(number(p_info, "hint"));
	type.hint_string = text(p_info, "hint_string");
	type.usage = uint32_t(number(p_info, "usage"));
	if (type.variant == Variant::INT && type.hint == PROPERTY_HINT_INT_IS_POINTER) {
		// A pointer has no type that a script could write.
		return { Variant::NIL, "", 0, "", PROPERTY_USAGE_NIL_IS_VARIANT };
	}
	if (type.variant == Variant::INT && type.usage & PROPERTY_USAGE_ARRAY) {
		type.class_name.clear(); // It names the elements of a list in the inspector.
	}
	if (type.variant == Variant::OBJECT && type.class_name.empty()) {
		type.class_name = type.hint == PROPERTY_HINT_RESOURCE_TYPE ? type.hint_string : "Object";
	}
	return type;
}

std::vector<snapshot::EngineParam> params_of(const Dictionary &p_info) {
	std::vector<snapshot::EngineParam> params;
	for (const Variant &argument : Array(p_info.get("args", Array()))) {
		params.push_back({ text(argument, "name"), type_of(argument), "" });
	}
	return params;
}

snapshot::EngineMethod method_of(const Dictionary &p_info, const std::string &p_owner) {
	const int64_t flags = number(p_info, "flags");
	const Array defaults = p_info.get("default_args", Array());
	snapshot::EngineMethod method;
	method.name = text(p_info, "name");
	method.owner = p_owner;
	method.params = params_of(p_info);
	method.default_count = uint32_t(defaults.size());
	for (int64_t i = 0; i < defaults.size() && defaults.size() <= int64_t(method.params.size()); i++) {
		method.params[method.params.size() - size_t(defaults.size()) + size_t(i)].default_value = utf8_of(UtilityFunctions::var_to_str(defaults[i]));
	}
	method.return_type = type_of(p_info.get("return", Dictionary()));
	method.is_vararg = flags & METHOD_FLAG_VARARG;
	method.is_static = flags & METHOD_FLAG_STATIC;
	method.is_virtual = flags & METHOD_FLAG_VIRTUAL;
	method.hash = uint32_t(number(p_info, "hash"));
	return method;
}

snapshot::EngineClass class_of(ClassDBSingleton &r_db, const String &p_name) {
	snapshot::EngineClass cls;
	cls.name = utf8_of(p_name);
	cls.parent = utf8_of(r_db.get_parent_class(p_name));
	cls.can_instantiate = r_db.can_instantiate(p_name);
	const ClassDBSingleton::APIType api = r_db.class_get_api_type(p_name);
	cls.is_extension = api == ClassDBSingleton::API_EXTENSION || api == ClassDBSingleton::API_EDITOR_EXTENSION;
	for (const Variant &info : Array(r_db.class_get_method_list(p_name, true))) {
		cls.methods.push_back(method_of(info, cls.name));
	}
	for (const Variant &each : Array(r_db.class_get_property_list(p_name, true))) {
		const Dictionary info = each;
		const int64_t usage = number(info, "usage");
		const bool list = number(info, "type") == Variant::NIL && usage & PROPERTY_USAGE_ARRAY;
		if (list || usage & (PROPERTY_USAGE_CATEGORY | PROPERTY_USAGE_GROUP | PROPERTY_USAGE_SUBGROUP)) {
			continue;
		}
		snapshot::EngineProperty property;
		property.name = text(info, "name");
		property.type = type_of(info);
		property.owner = cls.name;
		property.getter = utf8_of(r_db.class_get_property_getter(p_name, info["name"]));
		property.setter = utf8_of(r_db.class_get_property_setter(p_name, info["name"]));
		property.writable = !property.setter.empty();
		// ClassDB does not tell it. That of an extension's class is not known.
		property.index = compiler::builtin::property_index(cls.name, property.name);
		cls.properties.push_back(std::move(property));
	}
	for (const Variant &info : Array(r_db.class_get_signal_list(p_name, true))) {
		cls.signals.push_back({ text(info, "name"), cls.name, params_of(info) });
	}
	std::set<String> in_enums;
	for (const String &name : r_db.class_get_enum_list(p_name, true)) {
		snapshot::EngineEnum of;
		of.name = utf8_of(name);
		of.is_bitfield = r_db.is_class_enum_bitfield(p_name, name, true);
		for (const String &value : r_db.class_get_enum_constants(p_name, name, true)) {
			in_enums.insert(value);
			of.values.emplace_back(utf8_of(value), r_db.class_get_integer_constant(p_name, value));
		}
		cls.enums.push_back(std::move(of));
	}
	for (const String &name : r_db.class_get_integer_constant_list(p_name, true)) {
		if (!in_enums.count(name)) {
			cls.constants.push_back({ utf8_of(name), r_db.class_get_integer_constant(p_name, name), "" });
		}
	}
	return cls;
}

std::shared_ptr<const snapshot::EngineApiTable> read_engine_classes() {
	ClassDBSingleton &db = *ClassDBSingleton::get_singleton();
	std::set<std::string> singletons;
	// Each has the name of its class. Not from the object itself: whoever asks for it here
	// ties it to this library, and the engine frees some of them after the library is gone.
	for (const String &name : Engine::get_singleton()->get_singleton_list()) {
		singletons.insert(utf8_of(name));
	}
	std::vector<snapshot::EngineClass> classes;
	for (const String &name : db.get_class_list()) {
		classes.push_back(class_of(db, name));
		classes.back().is_singleton = singletons.count(classes.back().name) != 0;
	}
	return std::make_shared<const snapshot::EngineApiTable>(std::move(classes));
}

std::mutex mutex;
std::shared_ptr<const snapshot::EngineApiTable> known;

void prepare() {
	engine_classes();
}

} // namespace

std::shared_ptr<const snapshot::EngineApiTable> engine_classes() {
	std::lock_guard<std::mutex> lock(mutex);
	if (!known) {
		known = read_engine_classes();
	}
	return known;
}

void prepare_engine_classes() {
	WorkerThreadPool::get_singleton()->add_task(callable_mp_static(&prepare), false, "Reading the engine's classes");
}

void forget_engine_classes() {
	std::lock_guard<std::mutex> lock(mutex);
	known.reset();
}

} // namespace petrichor
#endif
