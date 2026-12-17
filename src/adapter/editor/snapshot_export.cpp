#include "adapter/editor/snapshot_export.h"

#include "adapter/editor/class_db_api.h"
#include "adapter/editor/project_files.h"
#include "adapter/editor/scene_index.h"
#include "adapter/editor/script_compiler.h"
#include "adapter/editor/snapshot_facts.h"
#include "adapter/editor/snapshot_format.h"
#include "adapter/editor/snapshot_json.h"
#include "build_id.gen.h"
#include "compiler/builtin_api.h"
#include "compiler/compiler.h"
#include "runtime/text.h"
#include "runtime/values.h"

#include <godot_cpp/classes/class_db_singleton.hpp>
#include <godot_cpp/classes/editor_file_system.hpp>
#include <godot_cpp/classes/editor_interface.hpp>
#include <godot_cpp/classes/engine.hpp>
#include <godot_cpp/classes/file_access.hpp>
#include <godot_cpp/classes/packed_scene.hpp>
#include <godot_cpp/classes/project_settings.hpp>
#include <godot_cpp/classes/resource_loader.hpp>
#include <godot_cpp/classes/resource_uid.hpp>
#include <godot_cpp/classes/scene_state.hpp>
#include <godot_cpp/classes/script.hpp>
#include <godot_cpp/classes/time.hpp>
#include <godot_cpp/variant/utility_functions.hpp>

#include <algorithm>
#include <filesystem>
#include <map>
#include <set>
#include <string_view>
#include <system_error>
#include <utility>
#include <vector>

using namespace godot;

namespace petrichor {

using snapshot_io::JsonWriter;

namespace {

std::string utf8(const Variant &p_text) {
	return to_utf8(String(p_text));
}

// As tests/compare/format.md §1 asks, an object that stands for a structure
// has its members in the order the format's tables list them (§5), and each
// writer below writes them so; one that maps paths to values has its keys in
// byte order. A member equal to the default of the structure that reads it (B1's
// snapshot/engine_api.h, snapshot/foreign.h, snapshot/snapshot.h,
// scene/scene_model.h) is left out: empty text, a zero, false, an empty list.
// The members those structures default otherwise, and those that name what
// an entry is, are always written.
void text(JsonWriter &r_json, const char *p_key, const std::string &p_value) {
	if (!p_value.empty()) {
		r_json.key(p_key);
		r_json.string(p_value);
	}
}

void number(JsonWriter &r_json, const char *p_key, int64_t p_value) {
	if (p_value != 0) {
		r_json.key(p_key);
		r_json.integer(p_value);
	}
}

void flag(JsonWriter &r_json, const char *p_key, bool p_value) {
	if (p_value) {
		r_json.key(p_key);
		r_json.boolean(true);
	}
}

void named(JsonWriter &r_json, const char *p_key, const std::string &p_value) {
	r_json.key(p_key);
	r_json.string(p_value);
}

void texts(JsonWriter &r_json, const char *p_key, const PackedStringArray &p_values) {
	if (p_values.is_empty()) {
		return;
	}
	r_json.key(p_key);
	r_json.begin_array();
	for (const String &each : p_values) {
		r_json.string(to_utf8(each));
	}
	r_json.end_array();
}

bool write_document(const std::string &p_path, JsonWriter &r_json, std::string &r_error) {
	return snapshot_io::write_file(p_path, r_json.take(), r_error);
}

// The dictionary of a PropertyInfo, field for field (core/object/property_info.cpp:36-45;
// 6b1d992): B1's EngineType, which S4 interprets.
void engine_type(JsonWriter &r_json, const char *p_key, const Dictionary &p_info) {
	r_json.key(p_key);
	r_json.begin_object();
	number(r_json, "variant", int64_t(p_info.get("type", 0)));
	text(r_json, "class_name", utf8(p_info.get("class_name", String())));
	number(r_json, "hint", int64_t(p_info.get("hint", 0)));
	text(r_json, "hint_string", utf8(p_info.get("hint_string", String())));
	number(r_json, "usage", int64_t(uint32_t(int64_t(p_info.get("usage", 0)))));
	r_json.end_object();
}

// The parameters of the dictionary of a MethodInfo: "args", and
// "default_args" for the last of them (core/object/method_info.cpp:37-53;
// 6b1d992), each default as var_to_str() writes it, as method_of() reads them
// (class_db_api.cpp:72-81).
void engine_params(JsonWriter &r_json, const Dictionary &p_info, bool p_defaults) {
	const Array args = p_info.get("args", Array());
	const Array defaults = p_info.get("default_args", Array());
	if (args.is_empty()) {
		return;
	}
	r_json.key("params");
	r_json.begin_array();
	for (int64_t a = 0; a < args.size(); a++) {
		const Dictionary arg = args[a];
		const int64_t d = a - (args.size() - defaults.size());
		r_json.begin_object();
		named(r_json, "name", utf8(arg.get("name", String())));
		engine_type(r_json, "type", arg);
		if (p_defaults && d >= 0) {
			text(r_json, "default_value", to_utf8(UtilityFunctions::var_to_str(defaults[d])));
		}
		flag(r_json, "has_default", !p_defaults && d >= 0);
		r_json.end_object();
	}
	r_json.end_array();
}

uint32_t method_flags(const Dictionary &p_info) {
	return uint32_t(int64_t(p_info.get("flags", 0)));
}

// Of ClassDB with no_inheritance, which lists a class's virtual methods too
// in a build with DEBUG_ENABLED, as the editor is (core/object/class_db.cpp:926-949;
// 6b1d992). A method's hash is the one ClassDBApi computes, which the old
// compiler writes into the bytecode.
void engine_method(JsonWriter &r_json, const std::string &p_class, const Dictionary &p_info) {
	const std::string name = utf8(p_info.get("name", String()));
	const uint32_t flags = method_flags(p_info);
	const std::optional<compiler::EngineMethod> found = ClassDBApi::get().find_method(p_class, name);
	r_json.begin_object();
	named(r_json, "name", name);
	named(r_json, "owner", p_class);
	engine_params(r_json, p_info, true);
	number(r_json, "default_count", Array(p_info.get("default_args", Array())).size());
	engine_type(r_json, "return_type", p_info.get("return", Dictionary()));
	// core/object/method_info.h:36-46 (6b1d992).
	flag(r_json, "is_vararg", (flags & METHOD_FLAG_VARARG) != 0);
	flag(r_json, "is_static", (flags & METHOD_FLAG_STATIC) != 0);
	flag(r_json, "is_virtual", (flags & (METHOD_FLAG_VIRTUAL | METHOD_FLAG_VIRTUAL_REQUIRED)) != 0);
	number(r_json, "hash", found ? found->hash : 0);
	r_json.end_object();
}

// Its type as the property list gives it, not as its getter returns it, which
// is the old adapter's reading (class_db_api.cpp:168-183) and S4's now. Its
// accessors by name, and writable when the class or an ancestor has the
// setter (core/core_bind.cpp:1678-1684, 1713-1715; 6b1d992).
void engine_property(JsonWriter &r_json, const std::string &p_class, const Dictionary &p_info) {
	ClassDBSingleton *db = ClassDBSingleton::get_singleton();
	const StringName cls = to_godot(p_class);
	const String name = p_info.get("name", String());
	const String setter = db->class_get_property_setter(cls, name);
	r_json.begin_object();
	named(r_json, "name", to_utf8(name));
	engine_type(r_json, "type", p_info);
	named(r_json, "owner", p_class);
	r_json.key("writable");
	r_json.boolean(!setter.is_empty() && db->class_has_method(cls, setter, false));
	text(r_json, "getter", utf8(db->class_get_property_getter(cls, name)));
	text(r_json, "setter", to_utf8(setter));
	r_json.key("index");
	r_json.integer(compiler::builtin::property_index(p_class, to_utf8(name)));
	r_json.end_object();
}

// What a class declares itself, as ClassDB lists it with no_inheritance
// (core/core_bind.cpp:1655-1676, 1721-1731, 1768-1833, bound at 1884-1912;
// 6b1d992), in ClassDB's order; its properties without the groups,
// subgroups and categories, as ClassDBApi takes them (class_db_api.cpp:157-163).
struct Declared {
	std::vector<Dictionary> methods;
	std::vector<Dictionary> properties;
	std::vector<Dictionary> signals;
	PackedStringArray constants;
	PackedStringArray enums;
};

Declared declared(const String &p_class) {
	ClassDBSingleton *db = ClassDBSingleton::get_singleton();
	Declared own;
	const TypedArray<Dictionary> methods = db->class_get_method_list(p_class, true);
	for (int64_t i = 0; i < methods.size(); i++) {
		own.methods.push_back(methods[i]);
	}
	const TypedArray<Dictionary> properties = db->class_get_property_list(p_class, true);
	for (int64_t i = 0; i < properties.size(); i++) {
		const Dictionary info = properties[i];
		if (!(uint32_t(int64_t(info.get("usage", 0))) & (PROPERTY_USAGE_GROUP | PROPERTY_USAGE_SUBGROUP | PROPERTY_USAGE_CATEGORY))) {
			own.properties.push_back(info);
		}
	}
	const TypedArray<Dictionary> signals = db->class_get_signal_list(p_class, true);
	for (int64_t i = 0; i < signals.size(); i++) {
		own.signals.push_back(signals[i]);
	}
	own.constants = db->class_get_integer_constant_list(p_class, true);
	own.enums = db->class_get_enum_list(p_class, true);
	return own;
}

// ClassDB's classes, by byte order of their names.
std::vector<std::string> engine_classes() {
	std::vector<std::string> names;
	for (const String &name : ClassDBSingleton::get_singleton()->get_class_list()) {
		names.push_back(to_utf8(name));
	}
	std::sort(names.begin(), names.end());
	return names;
}

snapshot_io::EngineDomain engine_domain() {
	snapshot_io::EngineDomain domain;
	const auto names = [](const std::vector<Dictionary> &p_list) {
		std::vector<std::string> found;
		for (const Dictionary &info : p_list) {
			found.push_back(utf8(info.get("name", String())));
		}
		return found;
	};
	const auto strings = [](const PackedStringArray &p_list) {
		std::vector<std::string> found;
		for (const String &each : p_list) {
			found.push_back(to_utf8(each));
		}
		return found;
	};
	for (const std::string &name : engine_classes()) {
		const Declared own = declared(to_godot(name));
		domain.classes[name] = { names(own.methods), names(own.properties), names(own.signals), strings(own.constants), strings(own.enums) };
	}
	// core/core_bind.cpp:2051-2059, 2170 (6b1d992).
	for (const String &name : Engine::get_singleton()->get_singleton_list()) {
		domain.singletons.push_back(to_utf8(name));
	}
	return domain;
}

// inputs/engine.json (tests/compare/format.md §5): B1's EngineClass of each
// class, by name.
std::string engine_inputs() {
	ClassDBSingleton *db = ClassDBSingleton::get_singleton();
	JsonWriter json;
	json.begin_object();
	json.key("classes");
	json.begin_array();
	for (const std::string &name : engine_classes()) {
		const StringName cls = to_godot(name);
		const Declared own = declared(cls);
		json.begin_object();
		named(json, "name", name);
		text(json, "parent", utf8(db->get_parent_class(cls)));
		flag(json, "can_instantiate", db->can_instantiate(cls));
		// core/core_bind.cpp:2165 (6b1d992), as ClassDBApi::is_singleton() asks.
		flag(json, "is_singleton", Engine::get_singleton()->has_singleton(cls));
		if (!own.methods.empty()) {
			json.key("methods");
			json.begin_array();
			for (const Dictionary &method : own.methods) {
				engine_method(json, name, method);
			}
			json.end_array();
		}
		if (!own.properties.empty()) {
			json.key("properties");
			json.begin_array();
			for (const Dictionary &property : own.properties) {
				engine_property(json, name, property);
			}
			json.end_array();
		}
		if (!own.signals.empty()) {
			json.key("signals");
			json.begin_array();
			for (const Dictionary &signal : own.signals) {
				json.begin_object();
				named(json, "name", utf8(signal.get("name", String())));
				named(json, "owner", name);
				engine_params(json, signal, true);
				json.end_object();
			}
			json.end_array();
		}
		if (!own.constants.is_empty()) {
			json.key("constants");
			json.begin_array();
			for (const String &constant : own.constants) {
				json.begin_object();
				named(json, "name", to_utf8(constant));
				number(json, "value", db->class_get_integer_constant(cls, constant));
				text(json, "enum_name", utf8(db->class_get_integer_constant_enum(cls, constant, true)));
				json.end_object();
			}
			json.end_array();
		}
		if (!own.enums.is_empty()) {
			json.key("enums");
			json.begin_array();
			for (const String &enumeration : own.enums) {
				json.begin_object();
				named(json, "name", to_utf8(enumeration));
				flag(json, "is_bitfield", db->is_class_enum_bitfield(cls, enumeration, true));
				const PackedStringArray values = db->class_get_enum_constants(cls, enumeration, true);
				if (!values.is_empty()) {
					json.key("values");
					json.begin_array();
					for (const String &value : values) {
						json.begin_array();
						json.string(to_utf8(value));
						json.integer(db->class_get_integer_constant(cls, value));
						json.end_array();
					}
					json.end_array();
				}
				json.end_object();
			}
			json.end_array();
		}
		json.end_object();
	}
	json.end_array();
	json.end_object();
	return json.take();
}

// A file of the editor's file system, as the snapshot treats it
// (tests/compare/format.md §1, §5).
struct Listed {
	std::string path;
	// EditorFileSystem::get_file_type(), the class its importer or loader
	// gives (editor/file_system/editor_file_system.cpp:1976-1985; 6b1d992).
	std::string type;
	// Lower case, as the engine's loaders take an extension in any case
	// (core/io/resource_loader.cpp:75-80; 6b1d992), and as the reader of the
	// snapshot kinds a file.
	std::string extension;
	bool script = false; // Of a script language, or .pet.
	bool copied = false;

	// A PackedScene without text: a .scn, or a file the editor's file system
	// types so, as an imported model.
	bool model() const { return !copied && (extension == "scn" || type == "PackedScene"); }
};

std::vector<Listed> listed_files() {
	EditorFileSystem *file_system = EditorInterface::get_singleton()->get_resource_filesystem();
	ClassDBSingleton *db = ClassDBSingleton::get_singleton();
	std::vector<Listed> files;
	for (const std::string &path : SceneIndex::get().resource_files()) {
		Listed file;
		file.path = path;
		const String type = file_system->get_file_type(to_godot(path));
		file.type = to_utf8(type);
		file.extension = to_utf8(to_godot(path).get_extension().to_lower());
		file.script = file.extension == "pet" || file.extension == "gd" || file.extension == "cs" || (!type.is_empty() && db->is_parent_class(type, "Script"));
		file.copied = file.script || file.extension == "tscn" || file.extension == "tres";
		files.push_back(file);
	}
	std::sort(files.begin(), files.end(), [](const Listed &p_a, const Listed &p_b) { return p_a.path < p_b.path; });
	files.erase(std::unique(files.begin(), files.end(), [](const Listed &p_a, const Listed &p_b) { return p_a.path == p_b.path; }), files.end());
	return files;
}

std::string_view bytes_of(const PackedByteArray &p_bytes) {
	return std::string_view(reinterpret_cast<const char *>(p_bytes.ptr()), size_t(p_bytes.size()));
}

// Each "uid://…" that a text names. The old compiler asks for the path of a
// uid as a script writes it (checker_scenes.cpp:620-624,
// script_classes.cpp:610-613); the engine writes a uid with a–y and 0–8
// (core/io/resource_uid.cpp:42-53; 6b1d992), and anything alike is
// asked too.
void add_written_uids(std::string_view p_text, std::set<std::string> &r_uids) {
	constexpr std::string_view SCHEME = "uid://";
	for (size_t at = p_text.find(SCHEME); at != std::string_view::npos; at = p_text.find(SCHEME, at + SCHEME.size())) {
		size_t end = at + SCHEME.size();
		while (end < p_text.size() && ((p_text[end] >= 'a' && p_text[end] <= 'z') || (p_text[end] >= 'A' && p_text[end] <= 'Z') || (p_text[end] >= '0' && p_text[end] <= '9') || p_text[end] == '_')) {
			end++;
		}
		if (end > at + SCHEME.size()) {
			r_uids.emplace(p_text.substr(at, end - at));
		}
	}
}

// The autoloads of the project's settings, in the order of the settings: the
// list of the settings is sorted by the order each was added in, which for
// those read from project.godot is the file's (core/config/project_settings.cpp:345-349,
// 446-452, 455-470; 6b1d992). Each name with its setting.
std::vector<std::pair<std::string, String>> autoload_settings() {
	std::vector<std::pair<std::string, String>> autoloads;
	ProjectSettings *settings = ProjectSettings::get_singleton();
	const TypedArray<Dictionary> properties = settings->get_property_list();
	for (int64_t i = 0; i < properties.size(); i++) {
		const String name = Dictionary(properties[i]).get("name", String());
		if (name.begins_with("autoload/")) {
			autoloads.emplace_back(to_utf8(name.trim_prefix("autoload/")), String(settings->get_setting(name)));
		}
	}
	return autoloads;
}

// inputs/settings.json: each autoload with its path as SceneIndex::autoload_path()
// takes it, without the "*" and with a uid resolved (scene_index.cpp:866-877;
// core/io/resource_uid.cpp:252-257; 6b1d992).
std::string settings_inputs() {
	JsonWriter json;
	json.begin_object();
	json.key("autoloads");
	json.begin_array();
	for (const auto &[name, setting] : autoload_settings()) {
		const bool singleton = setting.begins_with("*");
		json.begin_object();
		named(json, "name", name);
		named(json, "path", to_utf8(ResourceUID::ensure_path(singleton ? setting.substr(1) : setting)));
		flag(json, "singleton", singleton);
		json.end_object();
	}
	json.end_array();
	json.end_object();
	return json.take();
}

// inputs/global_classes.json: the engine's global class list, whose entries
// have these keys (core/object/script_language.cpp:553-559; 6b1d992), by class.
std::string global_class_inputs() {
	const TypedArray<Dictionary> list = ProjectSettings::get_singleton()->get_global_class_list();
	std::vector<Dictionary> classes;
	for (int64_t i = 0; i < list.size(); i++) {
		classes.push_back(list[i]);
	}
	std::stable_sort(classes.begin(), classes.end(), [](const Dictionary &p_a, const Dictionary &p_b) { return utf8(p_a.get("class", String())) < utf8(p_b.get("class", String())); });
	JsonWriter json;
	json.begin_object();
	json.key("classes");
	json.begin_array();
	for (const Dictionary &entry : classes) {
		json.begin_object();
		named(json, "class", utf8(entry.get("class", String())));
		named(json, "path", utf8(entry.get("path", String())));
		text(json, "language", utf8(entry.get("language", String())));
		text(json, "base", utf8(entry.get("base", String())));
		text(json, "icon", utf8(entry.get("icon", String())));
		flag(json, "is_abstract", bool(entry.get("is_abstract", false)));
		flag(json, "is_tool", bool(entry.get("is_tool", false)));
		json.end_object();
	}
	json.end_array();
	json.end_object();
	return json.take();
}

// The members of a script that are variables, as SceneIndex::foreign_class()
// takes them: the list also has the categories of a script and the groups of
// its exports.
TypedArray<Dictionary> script_variables(const Ref<Script> &p_script) {
	TypedArray<Dictionary> variables;
	const TypedArray<Dictionary> all = p_script.is_valid() ? p_script->get_script_property_list() : TypedArray<Dictionary>();
	for (int64_t i = 0; i < all.size(); i++) {
		const Dictionary info = all[i];
		if (uint32_t(int64_t(info.get("usage", 0))) & PROPERTY_USAGE_SCRIPT_VARIABLE) {
			variables.push_back(info);
		}
	}
	return variables;
}

// A script lists its own properties, methods and signals before those of its
// base, and its own constants only (modules/gdscript/gdscript.cpp:297-314,
// 316-357, 915-921, 1304-1325; modules/mono/csharp_script.cpp:2710-2723,
// 2931-2933, 2960-2985; 6b1d992), so its own are the first entries beyond
// those of its base: the cut of SceneIndex::foreign_class()
// (scene_index.cpp:1008-1036).
std::vector<Dictionary> own_entries(const TypedArray<Dictionary> &p_list, const TypedArray<Dictionary> &p_base) {
	std::vector<Dictionary> own;
	for (int64_t i = 0; i < p_list.size() - p_base.size(); i++) {
		own.push_back(p_list[i]);
	}
	return own;
}

// As GDScript names a container's element type in a hint
// (modules/gdscript/gdscript_parser.cpp:5400-5426; 6b1d992).
String element_name(int64_t p_builtin, const StringName &p_class, const Variant &p_script) {
	if (p_builtin == Variant::NIL) {
		return "Variant";
	}
	if (p_builtin != Variant::OBJECT) {
		return Variant::get_type_name(Variant::Type(p_builtin));
	}
	const Ref<Script> script = p_script;
	const String global = script.is_valid() ? String(script->get_global_name()) : String();
	return global.is_empty() ? String(p_class) : global;
}

// The type of a constant's value (tests/compare/format.md §5): its Variant
// type; for an object, the global name of its script's class, else its engine
// class, as SceneIndex types a constant (scene_index.cpp:520-544); for a
// typed Array or Dictionary, the hint a PropertyInfo of that type has
// (modules/gdscript/gdscript_parser.cpp:5429-5461; 6b1d992).
void value_type(JsonWriter &r_json, const Variant &p_value) {
	String class_name;
	int64_t hint = 0;
	String hint_string;
	switch (p_value.get_type()) {
		case Variant::OBJECT: {
			const Object *object = p_value.get_validated_object();
			const Ref<Script> script = object ? Ref<Script>(object->get_script()) : Ref<Script>();
			const String global = script.is_valid() ? String(script->get_global_name()) : String();
			class_name = !global.is_empty() || !object ? global : object->get_class();
			break;
		}
		case Variant::ARRAY: {
			const Array array = p_value;
			if (array.is_typed()) {
				hint = PROPERTY_HINT_ARRAY_TYPE;
				hint_string = element_name(array.get_typed_builtin(), array.get_typed_class_name(), array.get_typed_script());
			}
			break;
		}
		case Variant::DICTIONARY: {
			const Dictionary dictionary = p_value;
			if (dictionary.is_typed()) {
				hint = PROPERTY_HINT_DICTIONARY_TYPE;
				hint_string = element_name(dictionary.get_typed_key_builtin(), dictionary.get_typed_key_class_name(), dictionary.get_typed_key_script()) + ";" +
						element_name(dictionary.get_typed_value_builtin(), dictionary.get_typed_value_class_name(), dictionary.get_typed_value_script());
			}
			break;
		}
		default:
			break;
	}
	r_json.key("type");
	r_json.begin_object();
	number(r_json, "variant", int64_t(p_value.get_type()));
	text(r_json, "class_name", to_utf8(class_name));
	number(r_json, "hint", hint);
	text(r_json, "hint_string", to_utf8(hint_string));
	r_json.end_object();
}

// One script of another language in inputs/foreign.json: B1's ForeignMembers
// without its keys, as the reader takes them from the path and the text.
void foreign_members(JsonWriter &r_json, const Ref<Script> &p_script, bool p_compiled) {
	r_json.begin_object();
	r_json.key("compiled");
	r_json.boolean(p_compiled);
	if (p_compiled && p_script.is_valid()) {
		const Ref<Script> base = p_script->get_base_script();
		const std::vector<Dictionary> properties = own_entries(script_variables(p_script), script_variables(base));
		if (!properties.empty()) {
			r_json.key("properties");
			r_json.begin_array();
			for (const Dictionary &property : properties) {
				r_json.begin_object();
				named(r_json, "name", utf8(property.get("name", String())));
				engine_type(r_json, "type", property);
				r_json.end_object();
			}
			r_json.end_array();
		}
		const std::vector<Dictionary> methods = own_entries(p_script->get_script_method_list(), base.is_valid() ? base->get_script_method_list() : TypedArray<Dictionary>());
		if (!methods.empty()) {
			r_json.key("methods");
			r_json.begin_array();
			for (const Dictionary &method : methods) {
				const uint32_t flags = method_flags(method);
				r_json.begin_object();
				named(r_json, "name", utf8(method.get("name", String())));
				engine_params(r_json, method, false);
				engine_type(r_json, "return_type", method.get("return", Dictionary()));
				flag(r_json, "is_static", (flags & METHOD_FLAG_STATIC) != 0);
				flag(r_json, "is_vararg", (flags & METHOD_FLAG_VARARG) != 0);
				r_json.end_object();
			}
			r_json.end_array();
		}
		const std::vector<Dictionary> signals = own_entries(p_script->get_script_signal_list(), base.is_valid() ? base->get_script_signal_list() : TypedArray<Dictionary>());
		if (!signals.empty()) {
			r_json.key("signals");
			r_json.begin_array();
			for (const Dictionary &signal : signals) {
				r_json.begin_object();
				named(r_json, "name", utf8(signal.get("name", String())));
				engine_params(r_json, signal, false);
				r_json.end_object();
			}
			r_json.end_array();
		}
		const Dictionary constants = p_script->get_script_constant_map();
		const Array names = constants.keys();
		if (!names.is_empty()) {
			r_json.key("constants");
			r_json.begin_array();
			for (int64_t i = 0; i < names.size(); i++) {
				const Variant value = constants[names[i]];
				r_json.begin_object();
				named(r_json, "name", utf8(names[i]));
				value_type(r_json, value);
				text(r_json, "value_text", to_utf8(UtilityFunctions::var_to_str(value)));
				r_json.end_object();
			}
			r_json.end_array();
		}
	}
	r_json.end_object();
}

// A node's script as the scene stores it: the node property "script", which
// sets the script, or with null takes the node's away
// (scene/resources/packed_scene.cpp:473-499; 6b1d992); none leaves it as the
// instanced or inherited scene has it.
void node_script(JsonWriter &r_json, const Ref<SceneState> &p_state, int32_t p_node) {
	const char *state = "inherited";
	Ref<Script> script;
	for (int32_t p = 0; p < p_state->get_node_property_count(p_node); p++) {
		if (p_state->get_node_property_name(p_node, p) == StringName("script")) {
			script = p_state->get_node_property_value(p_node, p);
			state = script.is_valid() ? "set" : "cleared";
		}
	}
	r_json.key("script");
	r_json.begin_object();
	named(r_json, "state", state);
	if (script.is_valid()) {
		named(r_json, "path", to_utf8(script->get_path()));
	}
	r_json.end_object();
}

// inputs/models/<n>.json: what the engine's SceneState of a scene without
// text tells (scene/resources/packed_scene.cpp:2508-2530; 6b1d992): its nodes,
// a node's parent by its path, empty for the root's (:2095-2104), and its
// connections. False when the engine loads no scene from the file.
bool scene_model(const std::string &p_path, JsonWriter &r_json) {
	const Ref<PackedScene> packed = ResourceLoader::get_singleton()->load(to_godot(p_path), "PackedScene", ResourceLoader::CACHE_MODE_IGNORE);
	const Ref<SceneState> state = packed.is_valid() ? packed->get_state() : Ref<SceneState>();
	if (state.is_null()) {
		return false;
	}
	r_json.begin_object();
	r_json.key("nodes");
	r_json.begin_array();
	for (int32_t i = 0; i < state->get_node_count(); i++) {
		const Ref<PackedScene> instance = state->get_node_instance(i);
		r_json.begin_object();
		named(r_json, "name", utf8(state->get_node_name(i)));
		text(r_json, "parent", utf8(state->get_node_path(i, true)));
		text(r_json, "type", utf8(state->get_node_type(i)));
		text(r_json, "instance", instance.is_valid() ? to_utf8(instance->get_path()) : std::string());
		text(r_json, "instance_placeholder", to_utf8(state->get_node_instance_placeholder(i)));
		node_script(r_json, state, i);
		texts(r_json, "groups", state->get_node_groups(i));
		r_json.key("index");
		r_json.integer(state->get_node_index(i));
		r_json.end_object();
	}
	r_json.end_array();
	if (state->get_connection_count() > 0) {
		r_json.key("connections");
		r_json.begin_array();
		for (int32_t i = 0; i < state->get_connection_count(); i++) {
			r_json.begin_object();
			named(r_json, "signal", utf8(state->get_connection_signal(i)));
			named(r_json, "from", utf8(state->get_connection_source(i)));
			named(r_json, "to", utf8(state->get_connection_target(i)));
			named(r_json, "method", utf8(state->get_connection_method(i)));
			number(r_json, "flags", state->get_connection_flags(i));
			number(r_json, "unbinds", state->get_connection_unbinds(i));
			r_json.end_object();
		}
		r_json.end_array();
	}
	r_json.end_object();
	return true;
}

// What the raw inputs leave out (tests/compare/format.md §5).
const char *const LIMITS[] = {
	"inputs/models: nodes, groups and connections only; no other stored value, no connection binds, no unique_id (SceneState binds no method that reads it)",
	"inputs/: no model of a binary resource (.res)",
};

bool fresh(const std::string &p_dir, std::string &r_error) {
	std::error_code error;
	const std::filesystem::path dir = std::filesystem::u8path(p_dir);
	if (!dir.is_absolute()) {
		r_error = p_dir + " is not an absolute path; the editor runs in the project's directory.";
		return false;
	}
	if (!std::filesystem::exists(dir, error) && !error) {
		return true;
	}
	if (!std::filesystem::is_directory(dir, error) || !std::filesystem::is_empty(dir, error) || error) {
		r_error = p_dir + " is there and is not an empty directory.";
		return false;
	}
	return true;
}

// How long each step took, which the log of tools/snapshot_export.py keeps
// beside the run's peak memory.
class Steps {
	uint64_t started = Time::get_singleton()->get_ticks_msec();
	uint64_t last = started;

public:
	void done(const char *p_step) {
		const uint64_t now = Time::get_singleton()->get_ticks_msec();
		UtilityFunctions::print(vformat("petrichor snapshot: %s in %d ms", p_step, int64_t(now - last)));
		last = now;
	}
	uint64_t total() const { return Time::get_singleton()->get_ticks_msec() - started; }
};

} // namespace

bool export_snapshot(const std::string &p_dir, std::string &r_error) {
	std::string dir = p_dir;
	while (dir.size() > 1 && (dir.back() == '/' || dir.back() == '\\')) {
		dir.pop_back();
	}
	if (!fresh(dir, r_error)) {
		return false;
	}
	const auto at = [&](const std::string &p_name) { return dir + "/" + p_name; };
	const std::string inputs = at(snapshot_io::INPUTS_DIR) + "/";
	Steps steps;

	const ProjectReport report = build_project(false, true);
	snapshot_io::GodotCheck check;
	check.scripts = report.scripts;
	check.scenes = report.scenes;
	check.resources = report.resources;
	check.failed = report.failed;
	const char *const SEVERITIES[] = { "error", "warning", "hint" };
	for (const compiler::Diagnostic &each : report.diagnostics) {
		check.diagnostics.push_back({ each.file, each.begin, each.end, each.line, each.column, SEVERITIES[size_t(each.severity)], each.warning, each.message, each.scene, each.node, each.runs });
	}
	if (!snapshot_io::write_file(at(snapshot_io::CHECK_FILE), snapshot_io::write_check(check), r_error)) {
		return false;
	}
	steps.done("pet check");

	const SceneIndex &project = SceneIndex::get();
	const std::vector<Listed> files = listed_files();
	snapshot_io::ProjectDomain domain;
	std::set<std::string> uids;
	for (const Listed &file : files) {
		const String path = to_godot(file.path);
		domain.files.push_back(file.path);
		const std::vector<std::string> embedded = project.embedded_scenes(file.path);
		domain.embedded_scenes.insert(domain.embedded_scenes.end(), embedded.begin(), embedded.end());
		if (file.script) {
			domain.scripts.push_back(file.path);
		}
		if (file.script && file.extension != "pet") {
			domain.foreign_scripts.push_back(file.path);
		}
		// core/core_bind.cpp:163; a file's own uid or its .uid file's
		// (core/io/resource_loader.cpp:118-129, 1412-1426; 6b1d992).
		const int64_t uid = ResourceLoader::get_singleton()->get_resource_uid(path);
		if (uid != ResourceUID::INVALID_ID) {
			uids.insert(to_utf8(ResourceUID::get_singleton()->id_to_text(uid)));
		}
		if (file.copied) {
			add_written_uids(bytes_of(FileAccess::get_file_as_bytes(path)), uids);
		}
	}
	domain.uids.assign(uids.begin(), uids.end());
	for (const auto &[name, setting] : autoload_settings()) {
		domain.autoloads.push_back(name);
	}
	steps.done("listing and the scenes read");

	// Loaded until both their views are written, so that each is compiled once
	// and both come from the same script.
	std::vector<Ref<Script>> foreign;
	for (const std::string &path : domain.foreign_scripts) {
		foreign.push_back(load_resource(to_godot(path)));
	}
	steps.done("scripts of other languages loaded");
	if (!snapshot_io::write_project_facts(project, domain, dir, r_error)) {
		return false;
	}
	steps.done("project_api/");
	if (!snapshot_io::write_engine_facts(ClassDBApi::get(), engine_domain(), dir, r_error)) {
		return false;
	}
	steps.done("engine_api/");

	JsonWriter json;
	json.begin_object();
	for (size_t i = 0; i < foreign.size(); i++) {
		json.key(domain.foreign_scripts[i]);
		foreign_members(json, foreign[i], project.foreign_class(domain.foreign_scripts[i], true).has_value());
	}
	json.end_object();
	foreign.clear();
	if (!write_document(inputs + "foreign.json", json, r_error) || !snapshot_io::write_file(inputs + "settings.json", settings_inputs(), r_error) ||
			!snapshot_io::write_file(inputs + "global_classes.json", global_class_inputs(), r_error) || !snapshot_io::write_file(inputs + "engine.json", engine_inputs(), r_error)) {
		return false;
	}
	JsonWriter models;
	models.begin_object();
	int models_written = 0;
	for (const Listed &file : files) {
		JsonWriter model;
		if (!file.model() || !scene_model(file.path, model)) {
			continue;
		}
		const std::string name = "models/" + std::to_string(models_written++) + ".json";
		models.key(file.path);
		models.string(std::string(snapshot_io::INPUTS_DIR) + "/" + name);
		if (!write_document(inputs + name, model, r_error)) {
			return false;
		}
	}
	models.end_object();
	if (!write_document(inputs + "models.json", models, r_error)) {
		return false;
	}
	steps.done("inputs/");

	snapshot_io::Manifest manifest;
	manifest.build = PETRICHOR_BUILD_ID;
	manifest.compiler_id = compiler::compiler_id();
	// core/config/engine.cpp:177 (6b1d992).
	manifest.godot = utf8(Engine::get_singleton()->get_version_info().get("string", String()));
	manifest.project = to_utf8(ProjectSettings::get_singleton()->globalize_path("res://"));
	// "YYYY-MM-DDTHH:MM:SS" (core/os/time.cpp:355-359; 6b1d992).
	manifest.exported_at = to_utf8(Time::get_singleton()->get_datetime_string_from_system(true, false)) + "Z";
	size_t copied = 0;
	for (const Listed &file : files) {
		const String path = to_godot(file.path);
		snapshot_io::SnapshotFile entry;
		entry.path = file.path;
		entry.type = file.type;
		// Lower-case hex (core/io/file_access.cpp:988-1013; 6b1d992).
		entry.sha256 = to_utf8(FileAccess::get_sha256(path));
		const String import = path + String(".import");
		if (FileAccess::file_exists(import)) {
			entry.import_sha256 = to_utf8(FileAccess::get_sha256(import));
		}
		if (file.copied) {
			entry.copy = snapshot_io::copy_path(file.path);
			if (!snapshot_io::write_file(at(entry.copy), bytes_of(FileAccess::get_file_as_bytes(path)), r_error)) {
				return false;
			}
			copied++;
		}
		manifest.files.push_back(entry);
	}
	for (const String &path : project_files(PackedStringArray({ "pet" }))) {
		manifest.pet_order.push_back(to_utf8(path));
	}
	manifest.limits.assign(std::begin(LIMITS), std::end(LIMITS));
	steps.done("files/");
	if (!snapshot_io::write_file(at(snapshot_io::MANIFEST_FILE), snapshot_io::write_manifest(manifest), r_error)) {
		return false;
	}
	UtilityFunctions::print(vformat("petrichor snapshot: %d file(s), %d copied, %d scene model(s), %d s in all", int64_t(files.size()), int64_t(copied), models_written, int64_t(steps.total() / 1000)));
	return true;
}

} // namespace petrichor
