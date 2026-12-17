#include "runtime/load_cycles.h"

#include "runtime/text.h"

#include <godot_cpp/classes/engine.hpp>
#include <godot_cpp/classes/file_access.hpp>
#include <godot_cpp/classes/project_settings.hpp>
#include <godot_cpp/classes/resource_loader.hpp>
#include <godot_cpp/classes/resource_uid.hpp>
#include <godot_cpp/classes/script.hpp>
#include <godot_cpp/core/version.hpp>
#include <godot_cpp/templates/hash_set.hpp>
#include <godot_cpp/variant/dictionary.hpp>
#include <godot_cpp/variant/packed_string_array.hpp>
#include <godot_cpp/variant/utility_functions.hpp>

#include <algorithm>
#include <mutex>

using namespace godot;

namespace petrichor {

const char *const ENGINE_LOADS_PATH = "res://.godot/petrichor/engine_loads";

namespace {

thread_local std::vector<String> loading;

String &refusal() {
	thread_local String *why = nullptr;
	if (!why) {
		why = new String();
	}
	return *why;
}

// Read once, the first time a load is checked; kept to the end of the process,
// as the engine is gone by the time statics are destroyed.
const Dictionary &engine_loads() {
	static std::once_flag read;
	static Dictionary *loads = nullptr;
	std::call_once(read, [] {
		const Variant table = FileAccess::file_exists(ENGINE_LOADS_PATH) ? UtilityFunctions::bytes_to_var(FileAccess::get_file_as_bytes(ENGINE_LOADS_PATH)) : Variant();
		loads = new Dictionary(table.get_type() == Variant::DICTIONARY ? Dictionary(table) : Dictionary());
	});
	return *loads;
}

// The path as the engine takes it (core/io/resource_loader.cpp:689-698;
// 6b1d992).
String local_path(const String &p_path) {
	const int64_t uid = ResourceUID::get_singleton()->text_to_id(p_path);
	if (uid != ResourceUID::INVALID_ID) {
		return ResourceUID::get_singleton()->get_id_path(uid);
	}
	return p_path.is_relative_path() ? ("res://" + p_path).simplify_path() : ProjectSettings::get_singleton()->localize_path(p_path);
}

bool cached(const String &p_path) {
	ResourceLoader *loader = ResourceLoader::get_singleton();
	if (!loader->has_cached(p_path)) {
		return false;
	}
#if GODOT_VERSION_MINOR < 6
	// Before 4.6 a GDScript is cached from when it starts compiling, and
	// becomes valid when the compile ends (docs/engine-facts.md). This build
	// also loads in later engines.
	static const bool compiling_cached = int64_t(Engine::get_singleton()->get_version_info()["hex"]) < 0x040600;
	if (compiling_cached) {
		const Ref<Script> script = loader->get_cached_ref(p_path);
		return script.is_null() || !script->is_class("GDScript") || script->can_instantiate();
	}
#endif
	return true;
}

// Whether loading the file reaches a script still loading, through the
// files not loaded yet, with the chain from it to that script. A script of
// this language leads on to what its loader loads before its code runs, such
// as its base: the code checks its own loads as it runs.
bool reaches(const String &p_path, std::vector<String> &r_chain, HashSet<String> &r_seen) {
	r_chain.push_back(p_path);
	if (std::find(loading.begin(), loading.end(), p_path) != loading.end()) {
		return true;
	}
	if (!r_seen.has(p_path) && !cached(p_path)) {
		r_seen.insert(p_path);
		const Variant loads = engine_loads().get(p_path, Variant());
		const PackedStringArray next = loads.get_type() == Variant::PACKED_STRING_ARRAY ? PackedStringArray(loads) : PackedStringArray();
		for (const String &file : next) {
			if (reaches(file, r_chain, r_seen)) {
				return true;
			}
		}
	}
	r_chain.pop_back();
	return false;
}

} // namespace

void begin_file_load(const String &p_path) {
	loading.push_back(p_path);
}

void end_file_load() {
	loading.pop_back();
}

String load_cycle(const String &p_path) {
	if (loading.empty() || p_path.is_empty()) {
		return String();
	}
	const String path = local_path(p_path);
	std::vector<String> chain;
	HashSet<String> seen;
	if (!reaches(path, chain, seen)) {
		return String();
	}
	if (chain.size() == 1) {
		return vformat("%s is still loading on this thread, so it cannot be loaded here.", path);
	}
	String links;
	for (const String &file : chain) {
		links += (links.is_empty() ? String() : String::utf8(" → ")) + file;
	}
	return vformat("Loading %s here could load %s again before its load ends: %s.", path, chain.back(), links);
}

const String &refused_load() {
	return refusal();
}

void set_refused_load(const String &p_why) {
	refusal() = p_why;
}

PackedByteArray engine_loads_bytes(const std::map<std::string, std::vector<std::string>> &p_loads) {
	Dictionary loads;
	for (const auto &[path, files] : p_loads) {
		PackedStringArray next;
		for (const std::string &file : files) {
			next.push_back(to_godot(file));
		}
		loads[to_godot(path)] = next;
	}
	return UtilityFunctions::var_to_bytes(loads);
}

} // namespace petrichor
