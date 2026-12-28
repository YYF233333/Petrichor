#include "front/project_files.h"

#include "front/engine_table.h"
#include "front/gdscript_members.h"

#include <algorithm>
#include <cstdlib>
#include <map>
#include <sstream>

namespace petrichor::tests {

namespace base = compiler::base;
namespace project = compiler::project;
namespace snapshot = compiler::snapshot;
using snapshot::FileKind;

namespace {

// What the engine and its importers make of a file.
const std::map<std::string, std::pair<FileKind, const char *>> KINDS = {
	{ ".pet", { FileKind::Script, "PetScript" } },
	{ ".gd", { FileKind::GDScript, "GDScript" } },
	{ ".cs", { FileKind::CSharp, "CSharpScript" } },
	{ ".tscn", { FileKind::TextScene, "PackedScene" } },
	{ ".scn", { FileKind::BinaryScene, "PackedScene" } },
	{ ".glb", { FileKind::BinaryScene, "PackedScene" } },
	{ ".tres", { FileKind::TextResource, "Resource" } },
	{ ".res", { FileKind::BinaryResource, "Resource" } },
	{ ".png", { FileKind::Other, "CompressedTexture2D" } },
	{ ".svg", { FileKind::Other, "CompressedTexture2D" } },
	{ ".webp", { FileKind::Other, "CompressedTexture2D" } },
	{ ".wav", { FileKind::Other, "AudioStreamWAV" } },
	{ ".ogg", { FileKind::Other, "AudioStreamOggVorbis" } },
	{ ".mp3", { FileKind::Other, "AudioStreamMP3" } },
	{ ".ttf", { FileKind::Other, "FontFile" } },
	{ ".gdshader", { FileKind::Other, "Shader" } },
};

std::string extension_of(const std::string &p_path) {
	const size_t dot = p_path.rfind('.');
	return dot == std::string::npos ? std::string() : p_path.substr(dot);
}

// The value of `type` in the header of a `.tres` file.
std::string type_in(const std::string &p_text) {
	const size_t at = p_text.find(" type=\"");
	return at == std::string::npos || at > p_text.find('\n') ? "Resource" : p_text.substr(at + 7, p_text.find('"', at + 7) - at - 7);
}

// The two sections of project.godot that the front end asks about.
snapshot::ProjectSettings settings_of(const std::string &p_text, const std::map<std::string, std::string> &p_uids, base::ProjectTables &r_tables) {
	const auto file = [&](const std::string &p_path) {
		const auto uid = p_uids.find(p_path);
		return r_tables.paths.intern(uid == p_uids.end() ? p_path : uid->second);
	};
	snapshot::ProjectSettings settings;
	std::string section;
	for (size_t at = 0; at < p_text.size();) {
		const size_t end = std::min(p_text.find('\n', at), p_text.size());
		const std::string line = p_text.substr(at, end - at);
		at = end + 1;
		const size_t equals = line.find("=\"");
		if (!line.empty() && line[0] == '[') {
			section = line.substr(1, line.find(']') - 1);
		} else if (equals != std::string::npos) {
			const std::string key = line.substr(0, equals);
			std::string value = line.substr(equals + 2, line.rfind('"') - equals - 2);
			if (section == "application" && key == "run/main_scene") {
				settings.main_scene = file(value);
			} else if (section == "autoload") {
				const bool singleton = value[0] == '*';
				value = value.substr(singleton);
				settings.autoloads.push_back({ r_tables.names.intern(key), file(value), singleton, extension_of(value) == ".tscn" });
			}
		}
	}
	return settings;
}

} // namespace

FileBytes files_in(const std::filesystem::path &p_folder) {
	FileBytes files;
	for (const auto &entry : std::filesystem::recursive_directory_iterator(p_folder)) {
		if (!entry.is_regular_file()) {
			continue;
		}
		const std::string path = entry.path().lexically_relative(p_folder).generic_string();
		const auto kind = KINDS.find(extension_of(path));
		wire::Bytes bytes;
		if (path == "project.godot" || extension_of(path) == ".uid" || (kind != KINDS.end() && (kind->second.first == FileKind::Script || kind->second.first == FileKind::GDScript || kind->second.first == FileKind::TextScene || kind->second.first == FileKind::TextResource))) {
			bytes = file_bytes(entry.path());
		}
		files.emplace(path, std::string(bytes.begin(), bytes.end()));
	}
	return files;
}

std::vector<RealProject> real_projects() {
	const char *named = std::getenv("PETRICHOR_FRONT_PROJECTS");
	std::vector<RealProject> projects;
	std::istringstream list(named ? named : "");
	for (std::string entry; std::getline(list, entry, ';');) {
		const std::filesystem::path folder = entry;
		RealProject project{ folder.filename().string(), std::filesystem::is_directory(folder) ? files_in(folder) : FileBytes() };
		if (std::none_of(project.files.begin(), project.files.end(), [](const auto &p_file) { return extension_of(p_file.first) == ".pet"; })) {
			project.files.clear();
		}
		projects.push_back(std::move(project));
	}
	return projects;
}

namespace {

// By their texts, as `uid://…`.
std::map<std::string, std::string> uids_in(const FileBytes &p_files) {
	std::map<std::string, std::string> uids;
	for (const auto &[path, bytes] : p_files) {
		const std::string extension = extension_of(path);
		if (extension == ".uid") {
			uids[bytes.substr(0, bytes.find_first_of("\r\n"))] = "res://" + path.substr(0, path.size() - 4);
		} else if (extension == ".tscn" || extension == ".tres") {
			const std::string header = bytes.substr(0, bytes.find('\n'));
			const size_t at = header.find(" uid=\"");
			if (at != std::string::npos) {
				uids[header.substr(at + 6, header.find('"', at + 6) - at - 6)] = "res://" + path;
			}
		}
	}
	return uids;
}

// The classes of the GDScript files, as the engine's file system has them from their first
// lines (engine 6b1d992 modules/gdscript/gdscript.cpp, get_global_class_name).
void add_gdscripts(const FileBytes &p_files, base::ProjectTables &r_tables, snapshot::SnapshotBuilder &r_builder) {
	struct Header {
		std::string name;
		std::string base = "RefCounted";
	};
	std::map<std::string, Header> headers;
	std::map<std::string, std::string> named; // The file of each class_name.
	for (const auto &[path, bytes] : p_files) {
		if (extension_of(path) != ".gd") {
			continue;
		}
		Header &header = headers["res://" + path];
		std::istringstream lines(bytes);
		for (std::string line; std::getline(lines, line);) {
			std::istringstream words(line);
			for (std::string word; words >> word && (word == "class_name" || word == "extends");) {
				words >> (word == "extends" ? header.base : header.name);
			}
		}
		if (!header.name.empty()) {
			named[header.name] = "res://" + path;
		}
	}
	// Of what stands after `extends`, or empty.
	const auto script_of = [&](const std::string &p_within, const std::string &p_base) {
		if (p_base.front() != '"') {
			const auto found = named.find(p_base);
			return found == named.end() ? std::string() : found->second;
		}
		const std::string path = p_base.substr(1, p_base.find('"', 1) - 1);
		const std::string whole = path.rfind("res://", 0) == 0 ? path : p_within.substr(0, p_within.rfind('/') + 1) + path;
		return headers.count(whole) ? whole : std::string();
	};
	std::vector<snapshot::GlobalClass> classes;
	for (const auto &[path, header] : headers) {
		snapshot::ScriptClassInfo info;
		info.path = r_tables.paths.intern(path);
		std::string at = path;
		for (size_t steps = 0; steps <= headers.size(); steps++) {
			const std::string &base = headers.at(at).base;
			const std::string above = script_of(at, base);
			if (above.empty()) {
				info.native_base = base;
				break;
			}
			if (at == path) {
				info.base_script = r_tables.paths.intern(above);
			}
			at = above;
		}
		if (!header.name.empty()) {
			info.global_name = r_tables.names.intern(header.name);
			snapshot::GlobalClass cls;
			cls.name = info.global_name;
			cls.path = info.path;
			cls.language = "GDScript";
			cls.base = header.base;
			classes.push_back(std::move(cls));
		}
		r_builder.set_script_class(std::move(info));
	}
	r_builder.set_global_classes(std::move(classes));
}

} // namespace

std::shared_ptr<const snapshot::Snapshot> snapshot_of(const FileBytes &p_files, base::ProjectTables &r_tables) {
	snapshot::SnapshotBuilder builder(r_tables.paths, 1, snapshot::Snapshot::View::Disk, engine_table());
	const auto add_file = [&](const std::string &p_path, FileKind p_kind, const std::string &p_type, std::shared_ptr<const base::SourceText> p_text) {
		snapshot::FileEntry file;
		file.path = r_tables.paths.intern(p_path);
		file.kind = p_kind;
		file.text = std::move(p_text);
		builder.set_resource(file.path, { p_type, "" });
		if (p_kind == FileKind::BinaryScene || p_kind == FileKind::BinaryResource) {
			// Without an engine nothing reads a binary file.
			const auto model = std::make_shared<compiler::scene::SceneModel>();
			model->key.path = file.path;
			model->content = file.fingerprint();
			model->origin = compiler::scene::Origin::Engine;
			model->diagnostics.push_back({ base::Severity::Error, { file.path, file.fingerprint(), {} }, "Not read.", "", "", {} });
			builder.set_scene_model(model);
		}
		builder.set_file(std::move(file));
	};
	const std::map<std::string, std::string> uids = uids_in(p_files);
	for (const auto &[uid, path] : uids) {
		builder.set_uid(uid, r_tables.paths.intern(path));
	}
	add_gdscripts(p_files, r_tables, builder);
	for (const auto &[name, bytes] : p_files) {
		const std::string path = "res://" + name;
		if (name == "project.godot") {
			builder.set_settings(settings_of(bytes, uids, r_tables));
		}
		const auto kind = KINDS.find(extension_of(path));
		if (kind == KINDS.end()) {
			continue;
		}
		const auto [file_kind, type] = kind->second;
		if (file_kind == FileKind::Script || file_kind == FileKind::GDScript) {
			add_file(path, file_kind, type, base::SourceText::make(bytes));
		} else if (file_kind == FileKind::TextScene || file_kind == FileKind::TextResource) {
			add_file(path, file_kind, file_kind == FileKind::TextResource ? type_in(bytes) : type, base::SourceText::make(bytes));
		} else {
			add_file(path, file_kind, type, nullptr);
		}
	}
	return builder.build();
}

ProjectFiles::ProjectFiles(const std::filesystem::path &p_folder, const Transcript *p_numbers) :
		tables_(std::make_shared<base::ProjectTables>()) {
	numbered_ = !p_numbers || number(*p_numbers, *tables_);
	const FileBytes files = files_in(p_folder);
	state_ = std::make_unique<project::State>(project::State::Shared{ tables_.get(), &inputs_ }, snapshot_of(files, *tables_), nullptr);
	read_members(files);
}

ProjectFiles::ProjectFiles(const FileBytes &p_files, const ProjectFiles *p_before) :
		tables_(p_before ? p_before->tables_ : std::make_shared<base::ProjectTables>()),
		state_(std::make_unique<project::State>(project::State::Shared{ tables_.get(), &inputs_ }, snapshot_of(p_files, *tables_), p_before ? p_before->state_.get() : nullptr)) {
	read_members(p_files);
}

void ProjectFiles::read_members(const FileBytes &p_files) {
	const auto kind_of = [&](const std::string &p_name) {
		const auto found = facts().parts().names->global(tables_->names.intern(p_name).index());
		const std::vector<wire::Global> &meanings = std::get<0>(found);
		const wire::Global::Host *host = meanings.empty() ? nullptr : meanings[0].if_is<wire::Global::Host>();
		return host && host->c.if_is<wire::ClassRef::Engine>() ? NameKind::Engine : (host || (!meanings.empty() && meanings[0].if_is<wire::Global::Decl>()) ? NameKind::Script : NameKind::None);
	};
	for (const base::FileId file : state().snapshot().files()) {
		if (compiler::engine::is_foreign_script(state().snapshot().file(file)->kind)) {
			const std::string path(tables_->paths.text(file).substr(6));
			const auto text = p_files.find(path);
			auto members = std::make_shared<snapshot::ForeignMembers>(extension_of(path) == ".gd" && text != p_files.end() ? read_gdscript(text->second, kind_of) : snapshot::ForeignMembers());
			members->script = file;
			members->source = facts().parts().host->foreign_version();
			inputs_.put_foreign_members(std::move(members));
		}
	}
}

const snapshot::ForeignMembers &ProjectFiles::members(base::FileId p_script) const {
	return *inputs_.foreign_members(p_script, facts().parts().host->foreign_version());
}

} // namespace petrichor::tests
