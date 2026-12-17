#include "compare/test_support.h"

#include "adapter/editor/snapshot_format.h"
#include "adapter/editor/snapshot_json.h"
#include "compiler/compiler.h"

#include <algorithm>
#include <filesystem>
#include <set>
#include <system_error>

namespace petrichor::compare::testing {

namespace {

// A sub-resource's or an embedded scene's path is its file's, "::" and its id.
std::string file_of(const std::string &p_path) {
	return p_path.substr(0, p_path.find("::"));
}

void add_paths(const compiler::SceneValue &p_value, std::set<std::string> &r_paths) {
	for (const std::string *path : { &p_value.script, &p_value.path }) {
		if (!path->empty()) {
			r_paths.insert(file_of(*path));
		}
	}
	for (const compiler::SceneValue &item : p_value.items) {
		add_paths(item, r_paths);
	}
	for (const compiler::SceneValue &item : p_value.typed) {
		add_paths(item, r_paths);
	}
}

void add_paths(const std::vector<std::pair<std::string, compiler::SceneValue>> &p_values, std::set<std::string> &r_paths) {
	for (const auto &entry : p_values) {
		add_paths(entry.second, r_paths);
	}
}

// Empties `p_dir`, which must be below the working directory's build/.
bool made_empty(const std::string &p_dir, std::string &r_error) {
	namespace fs = std::filesystem;
	std::error_code here_error;
	std::error_code dir_error;
	const fs::path build = fs::current_path(here_error) / "build";
	const fs::path dir = fs::absolute(fs::u8path(p_dir), dir_error).lexically_normal();
	const auto [in_build, below] = std::mismatch(build.begin(), build.end(), dir.begin(), dir.end());
	if (here_error || dir_error || in_build != build.end() || below == dir.end()) {
		r_error = p_dir + " is not below the working directory's build/";
		return false;
	}
	std::error_code error;
	fs::remove_all(dir, error);
	if (!error) {
		fs::create_directories(dir, error);
	}
	if (error) {
		r_error = p_dir + " could not be made empty (system error " + std::to_string(error.value()) + ")";
		return false;
	}
	return true;
}

} // namespace

snapshot_io::ProjectDomain domain_of(const tests::FakeProject &p_project) {
	std::set<std::string> files;
	std::set<std::string> embedded;
	std::set<std::string> scripts;
	std::set<std::string> foreign;
	const auto add = [&](const std::string &p_path) {
		if (!p_path.empty()) {
			files.insert(file_of(p_path));
		}
	};
	for (const compiler::Scene &scene : p_project.scenes) {
		if (scene.path.find("::") != std::string::npos) {
			embedded.insert(scene.path);
		}
		add(scene.path);
		add(scene.base);
		for (const compiler::SceneNode &node : scene.nodes) {
			add(node.script);
			add(node.instance_script);
			add(node.instance);
			add_paths(node.properties, files);
		}
		for (const compiler::SceneConnection &connection : scene.connections) {
			add(connection.file);
			for (const compiler::SceneValue &bind : connection.binds) {
				add_paths(bind, files);
			}
		}
		for (const compiler::SceneNamedMember &member : scene.named_members) {
			for (const compiler::ScenePlace &place : member.places) {
				add(place.resource);
			}
		}
		for (const compiler::SceneResource &resource : scene.resources) {
			add(resource.path);
			add(resource.script);
			add_paths(resource.properties, files);
		}
	}
	for (const auto &[path, source] : p_project.sources) {
		add(path);
		scripts.insert(path);
	}
	for (const auto &[path, foreign_class] : p_project.foreign) {
		add(path);
		scripts.insert(path);
		foreign.insert(path);
	}
	for (const std::string &path : p_project.unloadable) {
		add(path);
		scripts.insert(path);
		foreign.insert(path);
	}
	for (const auto &[name, path] : p_project.global_classes) {
		add(path);
	}
	for (const auto &[name, path] : p_project.autoloads) {
		add(path);
	}
	for (const auto &[path, info] : p_project.resources) {
		add(path);
	}
	for (const auto &[uid, path] : p_project.uids) {
		add(path);
	}
	for (const auto &[path, loads] : p_project.loads) {
		add(path);
		for (const std::string &load : loads) {
			add(load);
		}
	}
	for (const std::string &path : p_project.files) {
		add(path);
	}
	add(p_project.main);

	snapshot_io::ProjectDomain domain;
	domain.files.assign(files.begin(), files.end());
	domain.embedded_scenes.assign(embedded.begin(), embedded.end());
	domain.scripts.assign(scripts.begin(), scripts.end());
	domain.foreign_scripts.assign(foreign.begin(), foreign.end());
	for (const auto &[uid, path] : p_project.uids) {
		domain.uids.push_back(uid);
	}
	for (const auto &[name, path] : p_project.autoloads) {
		domain.autoloads.push_back(name);
	}
	return domain;
}

snapshot_io::EngineDomain domain_of(const compiler::EngineApi &p_engine) {
	snapshot_io::EngineDomain domain;
	for (const std::string &name : p_engine.class_list()) {
		snapshot_io::EngineDomain::Own &own = domain.classes[name];
		const std::string parent = p_engine.parent_class(name);
		const std::vector<std::string> members = p_engine.member_names(name);
		for (const std::string &member : std::set<std::string>(members.begin(), members.end())) {
			const std::optional<compiler::EngineMethod> method = p_engine.find_method(name, member);
			if (method && method->owner == name) {
				own.methods.push_back(member);
			}
			const std::optional<compiler::EngineProperty> property = p_engine.find_property(name, member);
			if (property && property->owner == name) {
				own.properties.push_back(member);
			}
			const std::optional<compiler::EngineMethod> signal = p_engine.find_signal(name, member);
			if (signal && signal->owner == name) {
				own.signals.push_back(member);
			}
			if (p_engine.find_constant(name, member) && (parent.empty() || !p_engine.find_constant(parent, member))) {
				own.constants.push_back(member);
			}
		}
		const std::vector<std::string> enums = p_engine.enum_names(name);
		for (const std::string &enum_name : std::set<std::string>(enums.begin(), enums.end())) {
			if (parent.empty() || !p_engine.find_enum(parent, enum_name)) {
				own.enums.push_back(enum_name);
			}
		}
		if (p_engine.is_singleton(name)) {
			domain.singletons.push_back(name);
		}
	}
	return domain;
}

bool write_fake_snapshot(const tests::FakeProject &p_project, const std::string &p_dir, std::string &r_error) {
	if (!made_empty(p_dir, r_error)) {
		return false;
	}
	const snapshot_io::ProjectDomain domain = domain_of(p_project);
	if (!snapshot_io::write_project_facts(p_project, domain, p_dir, r_error) || !snapshot_io::write_engine_facts(tests::fake_engine(), domain_of(tests::fake_engine()), p_dir, r_error)) {
		return false;
	}
	if (!snapshot_io::write_file(p_dir + "/" + snapshot_io::CHECK_FILE, snapshot_io::write_check(snapshot_io::GodotCheck()), r_error)) {
		return false;
	}
	snapshot_io::Manifest manifest;
	manifest.compiler_id = compiler::compiler_id();
	// No hashes: nothing reads them from a fake snapshot, which has no
	// inputs/ for the new pipeline.
	for (const std::string &path : domain.files) {
		snapshot_io::SnapshotFile file;
		file.path = path;
		const auto source = p_project.sources.find(path);
		if (source != p_project.sources.end()) {
			file.copy = snapshot_io::copy_path(path);
			if (!snapshot_io::write_file(p_dir + "/" + file.copy, source->second, r_error)) {
				return false;
			}
		}
		manifest.files.push_back(std::move(file));
	}
	for (const auto &[path, source] : p_project.sources) {
		if (path.size() > 4 && path.compare(path.size() - 4, 4, ".pet") == 0) {
			manifest.pet_order.push_back(path);
		}
	}
	return snapshot_io::write_file(p_dir + "/" + snapshot_io::MANIFEST_FILE, snapshot_io::write_manifest(manifest), r_error);
}

std::string scratch_dir(const std::string &p_name) {
	const std::string dir = "build/compare-tests/" + p_name;
	std::string error;
	CHECK_MESSAGE(made_empty(dir, error), error);
	return dir;
}

} // namespace petrichor::compare::testing
