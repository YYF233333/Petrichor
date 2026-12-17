#include "compare/replay.h"

#include <algorithm>
#include <utility>

namespace petrichor::compare {

using compiler::EngineMethod;
using compiler::EngineProperty;
using compiler::Type;
using snapshot_io::EngineFacts;

namespace {

// The answer the snapshot holds for a key of its domain; null for another key.
template <typename Answers>
const typename Answers::mapped_type *given(const Answers &p_answers, const std::string &p_key) {
	const auto found = p_answers.find(p_key);
	return found == p_answers.end() ? nullptr : &found->second;
}

const EngineFacts::Class *class_named(const EngineFacts &p_facts, const std::string &p_name) {
	const auto found = p_facts.classes.find(p_name);
	return found == p_facts.classes.end() ? nullptr : &found->second;
}

// The answer for the first class from `p_class` up the parents that declares
// `p_name` itself, which is where ClassDBApi finds it.
template <typename Answer>
const Answer *inherited(const EngineFacts &p_facts, const std::string &p_class, std::map<std::string, Answer> EngineFacts::Class::*p_own, const std::string &p_name) {
	for (const EngineFacts::Class *cls = class_named(p_facts, p_class); cls; cls = class_named(p_facts, cls->parent)) {
		const std::map<std::string, Answer> &own = cls->*p_own;
		const auto found = own.find(p_name);
		if (found != own.end()) {
			return &found->second;
		}
	}
	return nullptr;
}

template <typename Answer>
void add_names(const std::map<std::string, Answer> &p_own, std::vector<std::string> &r_names) {
	for (const auto &entry : p_own) {
		r_names.push_back(entry.first);
	}
}

} // namespace

uint64_t Misses::total() const {
	uint64_t total = 0;
	for (const auto &entry : counts) {
		total += entry.second;
	}
	return total;
}

ReplayProject::ReplayProject(std::shared_ptr<const snapshot_io::ProjectFacts> p_facts) :
		facts_(std::move(p_facts)) {}

void ReplayProject::missed(const char *p_method, const std::string &p_key) const {
	std::lock_guard<std::mutex> lock(mutex_);
	misses_.counts[p_method]++;
	std::vector<std::string> &examples = misses_.examples[p_method];
	if (examples.size() < 20 && std::find(examples.begin(), examples.end(), p_key) == examples.end()) {
		examples.push_back(p_key);
	}
}

Misses ReplayProject::misses() const {
	std::lock_guard<std::mutex> lock(mutex_);
	return misses_;
}

std::vector<std::string> ReplayProject::scene_paths() const {
	return facts_->scene_paths;
}

std::optional<compiler::Scene> ReplayProject::scene(const std::string &p_path) const {
	if (const std::optional<compiler::Scene> *answer = given(facts_->scenes, p_path)) {
		return *answer;
	}
	missed("scene", p_path);
	return std::nullopt;
}

std::string ReplayProject::main_scene() const {
	return facts_->main_scene;
}

std::optional<compiler::ResourceInfo> ReplayProject::resource(const std::string &p_path) const {
	if (const std::optional<compiler::ResourceInfo> *answer = given(facts_->resources, p_path)) {
		return *answer;
	}
	missed("resource", p_path);
	return std::nullopt;
}

std::string ReplayProject::uid_path(const std::string &p_uid) const {
	if (const std::string *answer = given(facts_->uid_paths, p_uid)) {
		return *answer;
	}
	missed("uid_path", p_uid);
	return std::string();
}

std::vector<std::string> ReplayProject::dependencies(const std::string &p_path) const {
	if (const std::vector<std::string> *answer = given(facts_->dependencies, p_path)) {
		return *answer;
	}
	missed("dependencies", p_path);
	return {};
}

// Outside the domain, a name is no global class: the domain is the whole list.
std::string ReplayProject::global_class_path(const std::string &p_name) const {
	const std::string *answer = given(facts_->global_class_paths, p_name);
	return answer ? *answer : std::string();
}

// Outside the domain, a name has no setting, and so no autoload.
std::string ReplayProject::autoload_path(const std::string &p_name) const {
	const std::string *answer = given(facts_->autoload_paths, p_name);
	return answer ? *answer : std::string();
}

std::map<std::string, std::string> ReplayProject::global_class_paths() const {
	return facts_->global_class_paths;
}

std::vector<std::string> ReplayProject::autoload_names() const {
	return facts_->autoload_names;
}

std::vector<std::string> ReplayProject::resource_files() const {
	return facts_->resource_files;
}

std::vector<std::string> ReplayProject::input_actions() const {
	return facts_->input_actions;
}

std::vector<std::string> ReplayProject::script_paths() const {
	return facts_->script_paths;
}

std::optional<std::string> ReplayProject::script_source(const std::string &p_path) const {
	if (const std::optional<std::string> *answer = given(facts_->sources, p_path)) {
		return *answer;
	}
	missed("script_source", p_path);
	return std::nullopt;
}

std::optional<compiler::ForeignClass> ReplayProject::foreign_class(const std::string &p_path, bool p_members) const {
	if (const std::optional<compiler::ForeignClass> *answer = given(p_members ? facts_->foreign_members : facts_->foreign_plain, p_path)) {
		return *answer;
	}
	// Apart, as their domains differ (tests/compare/format.md §4).
	missed(p_members ? "foreign_class(members)" : "foreign_class", p_path);
	return std::nullopt;
}

ReplayEngine::ReplayEngine(std::shared_ptr<const EngineFacts> p_facts) :
		facts_(std::move(p_facts)) {}

bool ReplayEngine::class_exists(const std::string &p_class) const {
	return class_named(*facts_, p_class) != nullptr;
}

std::string ReplayEngine::parent_class(const std::string &p_class) const {
	const EngineFacts::Class *cls = class_named(*facts_, p_class);
	return cls ? cls->parent : std::string();
}

bool ReplayEngine::can_instantiate(const std::string &p_class) const {
	const EngineFacts::Class *cls = class_named(*facts_, p_class);
	return cls && cls->can_instantiate;
}

bool ReplayEngine::is_singleton(const std::string &p_class) const {
	return facts_->singletons.count(p_class) > 0;
}

std::optional<EngineMethod> ReplayEngine::find_method(const std::string &p_class, const std::string &p_method) const {
	const EngineMethod *found = inherited(*facts_, p_class, &EngineFacts::Class::methods, p_method);
	return found ? std::optional<EngineMethod>(*found) : std::nullopt;
}

std::optional<EngineProperty> ReplayEngine::find_property(const std::string &p_class, const std::string &p_property) const {
	const EngineProperty *found = inherited(*facts_, p_class, &EngineFacts::Class::properties, p_property);
	return found ? std::optional<EngineProperty>(*found) : std::nullopt;
}

// ClassDBApi takes the signal from the nearest class that declares it
// (class_db_api.cpp:227), whose recorded answer has the owner it found above.
std::optional<EngineMethod> ReplayEngine::find_signal(const std::string &p_class, const std::string &p_signal) const {
	const EngineMethod *found = inherited(*facts_, p_class, &EngineFacts::Class::signals, p_signal);
	return found ? std::optional<EngineMethod>(*found) : std::nullopt;
}

std::optional<int64_t> ReplayEngine::find_constant(const std::string &p_class, const std::string &p_constant) const {
	const std::pair<int64_t, Type> *found = inherited(*facts_, p_class, &EngineFacts::Class::constants, p_constant);
	return found ? std::optional<int64_t>(found->first) : std::nullopt;
}

std::optional<Type> ReplayEngine::find_enum(const std::string &p_class, const std::string &p_enum) const {
	const std::optional<Type> *found = inherited(*facts_, p_class, &EngineFacts::Class::enums, p_enum);
	return found ? *found : std::nullopt;
}

// The answer of the class that declares the constant, which differs from the
// editor's only where a class between the two declares an enum of the same
// name (tests/compare/format.md §4).
Type ReplayEngine::constant_type(const std::string &p_class, const std::string &p_constant) const {
	const std::pair<int64_t, Type> *found = inherited(*facts_, p_class, &EngineFacts::Class::constants, p_constant);
	return found ? found->second : Type::of(compiler::TypeKind::Int);
}

std::vector<std::string> ReplayEngine::class_list() const {
	std::vector<std::string> names;
	add_names(facts_->classes, names);
	return names;
}

std::vector<std::string> ReplayEngine::member_names(const std::string &p_class) const {
	std::vector<std::string> names;
	for (const EngineFacts::Class *cls = class_named(*facts_, p_class); cls; cls = class_named(*facts_, cls->parent)) {
		add_names(cls->methods, names);
		add_names(cls->properties, names);
		add_names(cls->signals, names);
		add_names(cls->constants, names);
	}
	return names;
}

std::vector<std::string> ReplayEngine::enum_names(const std::string &p_class) const {
	std::vector<std::string> names;
	for (const EngineFacts::Class *cls = class_named(*facts_, p_class); cls; cls = class_named(*facts_, cls->parent)) {
		add_names(cls->enums, names);
	}
	return names;
}

} // namespace petrichor::compare
