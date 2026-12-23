#include "adapter/build.h"

#ifdef TOOLS_ENABLED
#include "adapter/admit.h"
#include "adapter/runtime.h"
#include "compiler/first_step.h"

#include <godot_cpp/classes/class_db_singleton.hpp>
#include <godot_cpp/classes/dir_access.hpp>
#include <godot_cpp/classes/file_access.hpp>
#include <godot_cpp/classes/global_constants.hpp>
#include <godot_cpp/variant/utility_functions.hpp>

#include <cstring>
#include <memory>
#endif

using namespace godot;

namespace petrichor {

String artifact_path(const String &p_script) {
	return "res://.godot/petrichor/" + p_script.trim_prefix("res://").get_basename() + ".petk";
}

#ifdef TOOLS_ENABLED

namespace snapshot = compiler::snapshot;

namespace {

std::string utf8(const String &p_text) {
	const CharString text = p_text.utf8();
	return std::string(text.get_data(), size_t(text.length()));
}

// A PropertyInfo's fields as ClassDB gives them.
snapshot::EngineType engine_type(const Dictionary &p_info) {
	snapshot::EngineType type;
	type.variant = uint8_t(int64_t(p_info.get("type", 0)));
	type.class_name = utf8(p_info.get("class_name", String()));
	type.hint = uint32_t(int64_t(p_info.get("hint", 0)));
	type.hint_string = utf8(p_info.get("hint_string", String()));
	type.usage = uint32_t(int64_t(p_info.get("usage", 0)));
	return type;
}

std::vector<snapshot::EngineParam> params(const Array &p_args) {
	std::vector<snapshot::EngineParam> out;
	for (const Variant &arg : p_args) {
		out.push_back({ utf8(Dictionary(arg).get("name", String())), engine_type(arg), "" });
	}
	return out;
}

// What the front end reads of the engine's classes, from this process's
// ClassDB once: their bases, methods, properties and signals. Classes that an
// extension registers later are not in it.
std::shared_ptr<const snapshot::EngineApiTable> engine_table() {
	static const std::shared_ptr<const snapshot::EngineApiTable> table = [] {
		ClassDBSingleton *db = ClassDBSingleton::get_singleton();
		std::vector<snapshot::EngineClass> classes;
		for (const String &name : db->get_class_list()) {
			snapshot::EngineClass cls;
			cls.name = utf8(name);
			cls.parent = utf8(db->get_parent_class(name));
			cls.can_instantiate = db->can_instantiate(name);
			const ClassDBSingleton::APIType api = db->class_get_api_type(name);
			cls.is_extension = api == ClassDBSingleton::API_EXTENSION || api == ClassDBSingleton::API_EDITOR_EXTENSION;
			for (const Variant &m : db->class_get_method_list(name, true)) {
				const Dictionary info = m;
				const int64_t flags = info.get("flags", 0);
				snapshot::EngineMethod method;
				method.name = utf8(info.get("name", String()));
				method.owner = cls.name;
				method.params = params(info.get("args", Array()));
				method.default_count = uint32_t(Array(info.get("default_args", Array())).size());
				method.return_type = engine_type(info.get("return", Dictionary()));
				method.is_vararg = flags & GDEXTENSION_METHOD_FLAG_VARARG;
				method.is_static = flags & GDEXTENSION_METHOD_FLAG_STATIC;
				method.is_virtual = flags & GDEXTENSION_METHOD_FLAG_VIRTUAL;
				method.hash = uint32_t(int64_t(info.get("hash", 0)));
				cls.methods.push_back(std::move(method));
			}
			for (const Variant &p : db->class_get_property_list(name, true)) {
				const Dictionary info = p;
				if (int64_t(info.get("usage", 0)) & (PROPERTY_USAGE_CATEGORY | PROPERTY_USAGE_GROUP | PROPERTY_USAGE_SUBGROUP)) {
					continue;
				}
				snapshot::EngineProperty property;
				property.name = utf8(info.get("name", String()));
				property.type = engine_type(info);
				property.owner = cls.name;
				cls.properties.push_back(std::move(property));
			}
			for (const Variant &s : db->class_get_signal_list(name, true)) {
				const Dictionary info = s;
				cls.signals.push_back({ utf8(info.get("name", String())), cls.name, params(info.get("args", Array())) });
			}
			classes.push_back(std::move(cls));
		}
		return std::make_shared<const snapshot::EngineApiTable>(std::move(classes));
	}();
	return table;
}

// The .pet files under `p_dir`, but in hidden directories and those with a
// .gdignore, as the editor's file system leaves them out.
void find_scripts(const String &p_dir, std::vector<String> &r_found) {
	if (FileAccess::file_exists(p_dir.path_join(".gdignore"))) {
		return;
	}
	for (const String &name : DirAccess::get_files_at(p_dir)) {
		if (name.get_extension() == "pet") {
			r_found.push_back(p_dir.path_join(name));
		}
	}
	for (const String &name : DirAccess::get_directories_at(p_dir)) {
		if (!name.begins_with(".")) {
			find_scripts(p_dir.path_join(name), r_found);
		}
	}
}

} // namespace

std::vector<Built> build_scripts(const String &p_only) {
	std::vector<String> paths;
	find_scripts("res://", paths);
	std::vector<compiler::ScriptSource> sources;
	for (const String &path : paths) {
		const PackedByteArray bytes = FileAccess::get_file_as_bytes(path);
		sources.push_back({ utf8(path), std::string(reinterpret_cast<const char *>(bytes.ptr()), size_t(bytes.size())) });
	}
	std::vector<Built> built;
	const std::vector<compiler::ScriptCoreE> checked = compiler::core_e_of(engine_table(), sources);
	for (size_t i = 0; i < checked.size(); i++) {
		if (!p_only.is_empty() && paths[i] != p_only) {
			continue;
		}
		Built script{ paths[i], {}, checked[i].errors };
		std::string why;
		if (script.errors.empty() && !admit_core_e(reinterpret_cast<const uint8_t *>(checked[i].core_e.data()), checked[i].core_e.size(), script.artifact, why)) {
			script.errors.push_back(checked[i].path + ": " + why);
		}
		built.push_back(std::move(script));
	}
	return built;
}

bool PetBuild::_build() {
	bool ok = true;
	for (const Built &script : build_scripts()) {
		for (const std::string &error : script.errors) {
			UtilityFunctions::push_error(godot_string(error));
		}
		ok = ok && script.errors.empty();
		if (!script.errors.empty()) {
			continue;
		}
		const String path = artifact_path(script.path);
		DirAccess::make_dir_recursive_absolute(path.get_base_dir());
		PackedByteArray bytes;
		bytes.resize(int64_t(script.artifact.size()));
		std::memcpy(bytes.ptrw(), script.artifact.data(), script.artifact.size());
		const Ref<FileAccess> file = FileAccess::open(path, FileAccess::WRITE);
		if (file.is_null() || !file->store_buffer(bytes)) {
			UtilityFunctions::push_error(vformat("%s: cannot write %s", script.path, path));
			ok = false;
		}
	}
	return ok;
}

#endif

} // namespace petrichor
