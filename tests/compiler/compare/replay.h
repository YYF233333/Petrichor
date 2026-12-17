#pragma once

// The old compiler's ProjectApi and EngineApi over a snapshot's facts
// (snapshot_facts.h): the editor's answers given back, so that the old
// compiler runs outside Godot as it ran in the editor that exported them.
// They interpret nothing: every answer is one the editor's SceneIndex or
// ClassDBApi gave, or one known without asking (tests/compare/format.md §4).

#include "adapter/editor/snapshot_facts.h"
#include "compiler/engine_api.h"
#include "compiler/project_api.h"

#include <cstdint>
#include <map>
#include <memory>
#include <mutex>
#include <string>
#include <vector>

namespace petrichor::compare {

// Queries outside a snapshot's domain, which the replay answers as for a file
// that is not there (nullopt, "", empty), as SceneIndex does when
// FileAccess::file_exists() is false. In the editor such a path may still
// have existed (a case-insensitive match on Windows, a file below a
// .gdignore), so a run reports them.
struct Misses {
	std::map<std::string, uint64_t> counts; // by method name, as "scene"
	std::map<std::string, std::vector<std::string>> examples; // by method, the first 20 keys in the order asked

	uint64_t total() const;
};

class ReplayProject final : public compiler::ProjectApi {
public:
	explicit ReplayProject(std::shared_ptr<const snapshot_io::ProjectFacts> p_facts);

	std::vector<std::string> scene_paths() const override;
	std::optional<compiler::Scene> scene(const std::string &p_path) const override;
	std::string main_scene() const override;
	std::optional<compiler::ResourceInfo> resource(const std::string &p_path) const override;
	std::string uid_path(const std::string &p_uid) const override;
	std::vector<std::string> dependencies(const std::string &p_path) const override;
	std::string global_class_path(const std::string &p_name) const override;
	std::string autoload_path(const std::string &p_name) const override;
	std::map<std::string, std::string> global_class_paths() const override;
	std::vector<std::string> autoload_names() const override;
	std::vector<std::string> resource_files() const override;
	std::vector<std::string> input_actions() const override;
	std::vector<std::string> script_paths() const override;
	std::optional<std::string> script_source(const std::string &p_path) const override;
	std::optional<compiler::ForeignClass> foreign_class(const std::string &p_path, bool p_members) const override;
	// literal_loads(), declares_functions() and hold() are ProjectApi's own:
	// SceneIndex's literal_loads() caches ProjectApi::literal_loads()
	// (scene_index.cpp:1058-1076), and the others it does not override or
	// only keeps loads alive with.

	Misses misses() const;

private:
	void missed(const char *p_method, const std::string &p_key) const;

	std::shared_ptr<const snapshot_io::ProjectFacts> facts_;
	mutable std::mutex mutex_;
	mutable Misses misses_;
};

// Each query walks the classes as ClassDBApi does (class_db_api.cpp:209-342)
// over the answers the editor gave for each class's own names. Only the
// completion lists differ: class_list() is sorted by name, member_names()
// and enum_names() list own names class by class up the parents, which
// ClassDB orders otherwise; completion is not compared.
class ReplayEngine final : public compiler::EngineApi {
public:
	explicit ReplayEngine(std::shared_ptr<const snapshot_io::EngineFacts> p_facts);

	bool class_exists(const std::string &p_class) const override;
	std::string parent_class(const std::string &p_class) const override;
	bool can_instantiate(const std::string &p_class) const override;
	bool is_singleton(const std::string &p_class) const override;
	std::optional<compiler::EngineMethod> find_method(const std::string &p_class, const std::string &p_method) const override;
	std::optional<compiler::EngineProperty> find_property(const std::string &p_class, const std::string &p_property) const override;
	std::optional<compiler::EngineMethod> find_signal(const std::string &p_class, const std::string &p_signal) const override;
	std::optional<int64_t> find_constant(const std::string &p_class, const std::string &p_constant) const override;
	std::optional<compiler::Type> find_enum(const std::string &p_class, const std::string &p_enum) const override;
	compiler::Type constant_type(const std::string &p_class, const std::string &p_constant) const override;
	std::vector<std::string> class_list() const override;
	std::vector<std::string> member_names(const std::string &p_class) const override;
	std::vector<std::string> enum_names(const std::string &p_class) const override;

private:
	std::shared_ptr<const snapshot_io::EngineFacts> facts_;
};

} // namespace petrichor::compare
