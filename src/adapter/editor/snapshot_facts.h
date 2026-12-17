#pragma once

// What the old compiler asks through ProjectApi and EngineApi
// (src/compiler/project_api.h, src/compiler/engine_api.h), written once from
// the editor's answers and read back by the comparison tool, so that the old
// compiler runs outside Godot on the answers the editor gave (rewrite plan B0;
// tests/compare/format.md §3, §4).
//
// The writer only asks the two interfaces: in the editor they are SceneIndex
// and ClassDBApi, whose code computes every answer, so no rule of the
// adapter is written a second time; in the compiler tests they are
// FakeProject and fake_engine(), which is how the round trip is tested
// without Godot. Uses nothing of the engine. Deleted with the old compiler
// (B9).

#include "adapter/editor/snapshot_json.h"
#include "compiler/engine_api.h"
#include "compiler/project_api.h"
#include "compiler/types.h"

#include <cstdint>
#include <map>
#include <memory>
#include <optional>
#include <set>
#include <string>
#include <utility>
#include <vector>

namespace petrichor::snapshot_io {

// The keys a snapshot asks about. Every query with another key has an answer
// known without asking, which the replay gives and counts
// (tests/compare/format.md §4).
struct ProjectDomain {
	// Every path of the editor's file system (SceneIndex::resource_files()):
	// scene(), resource(), dependencies() of each.
	std::vector<std::string> files;
	// "file::id" of each scene a file embeds (SceneIndex::embedded_scenes()):
	// scene() of each.
	std::vector<std::string> embedded_scenes;
	// script_source() of each: every file of a script language and every
	// .pet; foreign_class(path, false) of each too.
	std::vector<std::string> scripts;
	// foreign_class(path, true) of each: the scripts of other languages.
	// Asking loads each one (SceneIndex::foreign_class()), so the editor asks
	// outside any load.
	std::vector<std::string> foreign_scripts;
	// uid_path() of each: the uid of every file that has one, and every
	// "uid://…" written in a copied text file.
	std::vector<std::string> uids;
	// autoload_path() of each: every `autoload/<name>` of the settings, with
	// or without "*".
	std::vector<std::string> autoloads;
};

struct EngineDomain {
	// What a class declares itself (ClassDB with no_inheritance), by name.
	struct Own {
		std::vector<std::string> methods;
		std::vector<std::string> properties; // without groups, subgroups and categories
		std::vector<std::string> signals;
		std::vector<std::string> constants; // integer constants
		std::vector<std::string> enums;
	};
	// Every class ClassDB has, by name.
	std::map<std::string, Own> classes;
	// Engine::get_singleton_list(): is_singleton() of each.
	std::vector<std::string> singletons;
};

// Writes "<p_dir>/project_api/": the lists ProjectApi gives and its answer
// for every key of `p_domain`. `p_project` must be safe to ask from this
// thread; in the editor, the main thread outside any load.
bool write_project_facts(const compiler::ProjectApi &p_project, const ProjectDomain &p_domain, const std::string &p_dir, std::string &r_error);
// Writes "<p_dir>/engine_api/": for each class its parent, can_instantiate(),
// and EngineApi's answer for each name it declares itself: find_method(),
// find_property(), find_signal(), find_constant() with constant_type(),
// find_enum().
bool write_engine_facts(const compiler::EngineApi &p_engine, const EngineDomain &p_domain, const std::string &p_dir, std::string &r_error);

// What write_project_facts() wrote. Every map has an entry for every key of
// the domain, with the answer as given (nullopt as given too).
struct ProjectFacts {
	std::set<std::string> files; // the domain's files
	std::vector<std::string> scene_paths;
	std::string main_scene;
	std::map<std::string, std::string> global_class_paths;
	std::vector<std::string> autoload_names;
	std::vector<std::string> resource_files;
	std::vector<std::string> input_actions;
	std::vector<std::string> script_paths;
	std::map<std::string, std::optional<compiler::Scene>> scenes; // files and embedded scenes
	std::map<std::string, std::optional<compiler::ResourceInfo>> resources;
	std::map<std::string, std::vector<std::string>> dependencies;
	std::map<std::string, std::string> uid_paths;
	std::map<std::string, std::string> autoload_paths;
	std::map<std::string, std::optional<std::string>> sources;
	std::map<std::string, std::optional<compiler::ForeignClass>> foreign_plain; // foreign_class(path, false)
	std::map<std::string, std::optional<compiler::ForeignClass>> foreign_members; // foreign_class(path, true)
};

struct EngineFacts {
	struct Class {
		std::string parent;
		bool can_instantiate = false;
		std::map<std::string, compiler::EngineMethod> methods;
		std::map<std::string, compiler::EngineProperty> properties;
		std::map<std::string, compiler::EngineMethod> signals;
		// find_constant() and constant_type() of the class that declares it.
		std::map<std::string, std::pair<int64_t, compiler::Type>> constants;
		// find_enum() of the class that declares it: nullopt for a bitfield.
		std::map<std::string, std::optional<compiler::Type>> enums;
	};
	std::map<std::string, Class> classes;
	std::set<std::string> singletons;
};

bool read_project_facts(const std::string &p_dir, ProjectFacts &r_facts, JsonErrors &r_errors);
bool read_engine_facts(const std::string &p_dir, EngineFacts &r_facts, JsonErrors &r_errors);

// The encodings of single values (tests/compare/format.md §3.3), for the round-trip
// tests. A decoder appends to `r_errors` and returns false on any field it
// does not know or that has the wrong kind.
void write_value(JsonWriter &r_writer, const compiler::Type &p_type);
void write_value(JsonWriter &r_writer, const compiler::EngineMethod &p_method);
void write_value(JsonWriter &r_writer, const compiler::EngineProperty &p_property);
void write_value(JsonWriter &r_writer, const compiler::Scene &p_scene);
void write_value(JsonWriter &r_writer, const compiler::ForeignClass &p_class);
void write_value(JsonWriter &r_writer, const compiler::ResourceInfo &p_info);
bool read_value(const JsonValue &p_value, const std::string &p_where, compiler::Type &r_type, JsonErrors &r_errors);
bool read_value(const JsonValue &p_value, const std::string &p_where, compiler::EngineMethod &r_method, JsonErrors &r_errors);
bool read_value(const JsonValue &p_value, const std::string &p_where, compiler::EngineProperty &r_property, JsonErrors &r_errors);
bool read_value(const JsonValue &p_value, const std::string &p_where, compiler::Scene &r_scene, JsonErrors &r_errors);
bool read_value(const JsonValue &p_value, const std::string &p_where, compiler::ForeignClass &r_class, JsonErrors &r_errors);
bool read_value(const JsonValue &p_value, const std::string &p_where, compiler::ResourceInfo &r_info, JsonErrors &r_errors);

} // namespace petrichor::snapshot_io
