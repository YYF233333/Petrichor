#include "adapter/editor/editor_project.h"

#ifdef TOOLS_ENABLED
#include "adapter/admit.h"
#include "adapter/editor/engine_classes.h"
#include "adapter/editor/scene_reader.h"
#include "adapter/load.h"
#include "adapter/text.h"
#include "compiler/front/reports.h"
#include "compiler/scene/scene_model.h"
#include "compiler/syntax/parser.h"

#include <godot_cpp/classes/class_db_singleton.hpp>
#include <godot_cpp/classes/code_edit.hpp>
#include <godot_cpp/classes/editor_file_system.hpp>
#include <godot_cpp/classes/editor_file_system_directory.hpp>
#include <godot_cpp/classes/editor_interface.hpp>
#include <godot_cpp/classes/file_access.hpp>
#include <godot_cpp/classes/packed_scene.hpp>
#include <godot_cpp/classes/project_settings.hpp>
#include <godot_cpp/classes/resource_loader.hpp>
#include <godot_cpp/classes/resource_uid.hpp>
#include <godot_cpp/classes/script.hpp>
#include <godot_cpp/classes/script_editor.hpp>
#include <godot_cpp/classes/script_editor_base.hpp>
#include <godot_cpp/variant/utility_functions.hpp>

#include <algorithm>
#include <chrono>
#include <set>
#include <thread>

using namespace godot;

namespace petrichor {

namespace base = compiler::base;
namespace front = compiler::front;
namespace outline = compiler::outline;
namespace project = compiler::project;
namespace snapshot = compiler::snapshot;
namespace syntax = compiler::syntax;
using snapshot::FileKind;

namespace {

std::unique_ptr<EditorProject> opened;
bool tried = false;

FileKind kind_of(const std::string &p_path) {
	static const std::map<std::string, FileKind> KINDS = {
		{ "pet", FileKind::Script },
		{ "gd", FileKind::GDScript },
		{ "cs", FileKind::CSharp },
		{ "tscn", FileKind::TextScene },
		{ "scn", FileKind::BinaryScene },
		{ "tres", FileKind::TextResource },
		{ "res", FileKind::BinaryResource },
	};
	const auto found = KINDS.find(utf8_of(godot_string(p_path).get_extension().to_lower()));
	return found == KINDS.end() ? FileKind::Other : found->second;
}

std::shared_ptr<const base::SourceText> read_text(const std::string &p_path) {
	const PackedByteArray bytes = FileAccess::get_file_as_bytes(godot_string(p_path));
	return base::SourceText::make(std::string(reinterpret_cast<const char *>(bytes.ptr()), size_t(bytes.size())));
}

// A path in the project's settings, which may be a uid.
std::string settled(const String &p_path) {
	return utf8_of(ResourceUID::ensure_path(p_path));
}

snapshot::ProjectSettings read_settings(base::ProjectTables &r_tables) {
	snapshot::ProjectSettings settings;
	ProjectSettings &from = *ProjectSettings::get_singleton();
	if (const String main = from.get_setting("application/run/main_scene", String()); !main.is_empty()) {
		settings.main_scene = r_tables.paths.intern(settled(main));
	}
	for (const Variant &property : Array(from.get_property_list())) {
		const String name = Dictionary(property).get("name", String());
		if (name.begins_with("input/")) {
			settings.input_actions.push_back(utf8_of(name.trim_prefix("input/")));
		} else if (name.begins_with("autoload/")) {
			const String value = from.get_setting(name);
			// Loading resolves the uid (main/main.cpp:4524; ed1daf0).
			const std::string path = settled(value.trim_prefix("*"));
			const FileKind kind = kind_of(path);
			settings.autoloads.push_back({ r_tables.names.intern(utf8_of(name.trim_prefix("autoload/"))), r_tables.paths.intern(path), value.begins_with("*"), kind == FileKind::TextScene || kind == FileKind::BinaryScene });
		}
	}
	return settings;
}

std::vector<snapshot::GlobalClass> read_global_classes(base::ProjectTables &r_tables) {
	std::vector<snapshot::GlobalClass> classes;
	for (const Variant &each : Array(ProjectSettings::get_singleton()->get_global_class_list())) {
		const Dictionary entry = each;
		const auto text = [&](const char *p_key) { return utf8_of(entry.get(p_key, String())); };
		snapshot::GlobalClass cls;
		cls.name = r_tables.names.intern(text("class"));
		cls.path = r_tables.paths.intern(text("path"));
		cls.language = text("language");
		cls.base = text("base");
		cls.icon = text("icon");
		cls.is_abstract = entry.get("is_abstract", false);
		cls.is_tool = entry.get("is_tool", false);
		classes.push_back(std::move(cls));
	}
	return classes;
}

// The uids that a text writes. The engine does not list all that it knows.
std::vector<std::string> uids_in(std::string_view p_text) {
	std::vector<std::string> uids;
	const std::string_view scheme = "uid://";
	for (size_t at = p_text.find(scheme); at != std::string_view::npos; at = p_text.find(scheme, at + 1)) {
		size_t end = at + scheme.size();
		while (end < p_text.size() && std::isalnum(static_cast<unsigned char>(p_text[end]))) {
			end++;
		}
		uids.emplace_back(p_text.substr(at, end - at));
	}
	return uids;
}

// What the class of a script of another language stands on. The editor's file system reads
// it from the file without compiling it: the name of a class, the project's or the engine's
// (editor/file_system/editor_file_system.cpp:2095-2105; 6b1d992).
snapshot::ScriptClassInfo class_info(base::ProjectTables &r_tables, EditorFileSystem &r_system, const String &p_path, const Array &p_global_classes) {
	snapshot::ScriptClassInfo info;
	info.path = r_tables.paths.intern(utf8_of(p_path));
	EditorFileSystemDirectory *folder = r_system.get_filesystem_path(p_path.get_base_dir());
	const int32_t index = folder ? folder->find_file_index(p_path.get_file()) : -1;
	if (index < 0) {
		return info;
	}
	if (const String name = folder->get_file_script_class_name(index); !name.is_empty()) {
		info.global_name = r_tables.names.intern(utf8_of(name));
	}
	String above = folder->get_file_script_class_extends(index);
	for (int64_t steps = 0; steps <= p_global_classes.size() && !ClassDBSingleton::get_singleton()->class_exists(above); steps++) {
		for (const Variant &each : p_global_classes) {
			const Dictionary entry = each;
			if (entry.get("class", String()) == Variant(above)) {
				if (!info.base_script.is_valid()) {
					info.base_script = r_tables.paths.intern(utf8_of(entry.get("path", String())));
				}
				above = entry.get("base", String());
				break;
			}
		}
	}
	info.native_base = ClassDBSingleton::get_singleton()->class_exists(above) ? utf8_of(above) : std::string();
	return info;
}

// Stands for a scene or resource that the engine does not load: what is in it counts as
// unknown.
std::shared_ptr<const compiler::scene::SceneModel> unread(const snapshot::SceneModelRequest &p_request) {
	const auto model = std::make_shared<compiler::scene::SceneModel>();
	model->key = { p_request.path, p_request.embedded };
	model->content = p_request.content;
	model->origin = compiler::scene::Origin::Engine;
	model->diagnostics.push_back({ base::Severity::Error, { p_request.path, p_request.content, {} }, "Not read.", "", "", {} });
	return model;
}

// The code editor that shows the script, if it is the one in front.
CodeEdit *shown(const String &p_path) {
	ScriptEditor *editor = EditorInterface::get_singleton()->get_script_editor();
	const Ref<Script> script = editor ? editor->get_current_script() : Ref<Script>();
	ScriptEditorBase *current = script.is_valid() && script->get_path() == p_path ? editor->get_current_editor() : nullptr;
	return current ? Object::cast_to<CodeEdit>(current->get_base_editor()) : nullptr;
}

// Whether it ended for the lack of models that the engine can give (`EditorProject::supply`).
bool asks_for_scenes(const front::Ended &p_ended) {
	const front::Needs *needs = std::get_if<front::Needs>(&p_ended);
	return needs && std::all_of(needs->inputs.begin(), needs->inputs.end(), [](const snapshot::InputRequest &p_request) { return std::holds_alternative<snapshot::SceneModelRequest>(p_request); });
}

// Empty for a check that has its reports.
std::string why_not_done(const front::Ended &p_ended) {
	if (const front::Failed *failed = std::get_if<front::Failed>(&p_ended)) {
		return failed->why.empty() ? "no reason given" : failed->why;
	}
	if (const front::Needs *needs = std::get_if<front::Needs>(&p_ended)) {
		return "it needs something from the engine that nobody reads yet (" + std::to_string(needs->inputs.size()) + ")";
	}
	return std::holds_alternative<front::Done>(p_ended) ? "" : "it was stopped";
}

Dictionary at(const base::Location &p_location, const syntax::ParsedFile &p_file) {
	const base::SourcePosition position = p_file.lines.position(p_file.text().text(), p_location.span.begin);
	Dictionary place;
	place["line"] = position.line;
	place["column"] = position.column;
	return place;
}

} // namespace

EditorProject *EditorProject::get() {
	if (!opened && !tried) {
		tried = true;
		std::string why;
		if (const PetrichorFront front = lean_front(why)) {
			opened.reset(new EditorProject(front));
		} else {
			UtilityFunctions::push_error(vformat("Petrichor checks no scripts: %s", godot_string(why)));
		}
	}
	return opened.get();
}

void EditorProject::close() {
	opened.reset();
}

void EditorProject::read_disk() {
	files_changed_ = false;
	base::ProjectTables &tables = project_.tables();
	snapshot::SnapshotBuilder builder(tables.paths, ++revision_, snapshot::Snapshot::View::Disk, engine_classes());
	EditorFileSystem *system = EditorInterface::get_singleton()->get_resource_filesystem();
	const Array global_classes = ProjectSettings::get_singleton()->get_global_class_list();
	std::map<std::string, Known> files;
	std::set<std::string> uids;
	for (const auto &[path, stat] : walk_project(project_directory())) {
		const auto known = files_.find(path);
		Known now = known != files_.end() && known->second.stat == stat ? known->second : Known{ stat, nullptr, {} };
		snapshot::FileEntry entry;
		entry.path = tables.paths.intern(path);
		const std::string type = system ? utf8_of(system->get_file_type(godot_string(path))) : std::string();
		entry.kind = kind_of(path);
		if (entry.kind == FileKind::Other && type == "PackedScene") {
			entry.kind = FileKind::BinaryScene; // It is imported.
		}
		const bool binary = entry.kind == FileKind::BinaryScene || entry.kind == FileKind::BinaryResource;
		if (entry.kind != FileKind::Other && !binary) {
			if (!now.text) {
				now.text = read_text(path);
				now.uids = now.text ? uids_in(now.text->text()) : std::vector<std::string>();
			}
			entry.text = now.text;
			entry.state = now.text ? snapshot::FileState::Present : snapshot::FileState::Unreadable; // It is too long.
			uids.insert(now.uids.begin(), now.uids.end());
			if (system && (entry.kind == FileKind::GDScript || entry.kind == FileKind::CSharp)) {
				builder.set_script_class(class_info(tables, *system, godot_string(path), global_classes));
			}
		} else {
			base::FingerprintBuilder content;
			content.add_u64(uint64_t(stat.time));
			content.add_u64(uint64_t(stat.size));
			entry.content = content.finish();
		}
		builder.set_resource(entry.path, { type, "" });
		builder.set_file(std::move(entry));
		files.emplace(path, std::move(now));
	}
	files_ = std::move(files);
	for (const auto &[path, open] : open_) {
		if (open.text) {
			const std::vector<std::string> own = uids_in(open.text->text());
			uids.insert(own.begin(), own.end());
		}
	}
	for (const std::string &uid : uids) {
		const int64_t id = ResourceUID::get_singleton()->text_to_id(godot_string(uid));
		if (id != ResourceUID::INVALID_ID && ResourceUID::get_singleton()->has_id(id)) {
			builder.set_uid(uid, tables.paths.intern(utf8_of(ResourceUID::get_singleton()->get_id_path(id))));
		}
	}
	builder.set_settings(read_settings(tables));
	builder.set_global_classes(read_global_classes(tables));
	disk_ = builder.build();
	view_.reset();
}

std::shared_ptr<const EditorProject::Snapshot> EditorProject::editor_view() {
	if (files_changed_) {
		read_disk();
	}
	if (scenes_changed_) {
		read_open_scenes();
	}
	if (!view_) {
		base::ProjectTables &tables = project_.tables();
		snapshot::SnapshotBuilder builder(tables.paths, *disk_, ++revision_, snapshot::Snapshot::View::Editor);
		bool same = scenes_.empty();
		for (const auto &[path, open] : open_) {
			snapshot::FileEntry entry;
			entry.path = tables.paths.intern(path);
			const snapshot::FileEntry *saved = disk_->file(entry.path);
			if (open.text && !(saved && saved->text && saved->text->fingerprint() == open.text->fingerprint())) {
				entry.kind = FileKind::Script;
				entry.text = open.text;
				entry.unsaved = true;
				builder.set_file(std::move(entry));
				same = false;
			}
		}
		for (const auto &[path, model] : scenes_) {
			snapshot::FileEntry entry;
			entry.path = model->key.path;
			entry.kind = disk_->file(entry.path)->kind;
			entry.content = model->content;
			entry.unsaved = true;
			builder.set_file(std::move(entry));
			builder.set_scene_model(model);
		}
		view_ = same ? disk_ : builder.build();
	}
	return view_;
}

void EditorProject::read_open_scenes() {
	scenes_changed_ = false;
	std::map<std::string, std::shared_ptr<const compiler::scene::SceneModel>> scenes;
#if GODOT_VERSION_MINOR >= 7
	EditorInterface &editor = *EditorInterface::get_singleton();
	const PackedStringArray unsaved = editor.get_unsaved_scenes();
	for (const Variant &each : unsaved.is_empty() ? Array() : Array(editor.get_open_scene_roots())) {
		Node *root = Object::cast_to<Node>(each);
		const String path = root ? root->get_scene_file_path() : String();
		const base::FileId file = project_.tables().paths.intern(utf8_of(path));
		Ref<PackedScene> packed;
		packed.instantiate();
		if (unsaved.has(path) && disk_->file(file) && packed->pack(root) == OK) {
			scenes.emplace(utf8_of(path), read_scene(packed, file, std::nullopt));
		}
	}
#endif
	const auto same = [](const auto &p_one, const auto &p_other) { return p_one.first == p_other.first && p_one.second->content == p_other.second->content; };
	if (!std::equal(scenes.begin(), scenes.end(), scenes_.begin(), scenes_.end(), same)) {
		scenes_ = std::move(scenes);
		view_.reset();
	}
}

bool EditorProject::supply(const front::Needs &p_needs, bool p_wait) {
	ResourceLoader &loader = *ResourceLoader::get_singleton();
	bool all = true;
	for (const snapshot::InputRequest &request : p_needs.inputs) {
		const snapshot::SceneModelRequest *scene = std::get_if<snapshot::SceneModelRequest>(&request);
		if (!scene || project_.inputs().scene_model(scene->path, scene->embedded, scene->content)) {
			continue;
		}
		const std::string path(project_.tables().paths.text(scene->path));
		const String file = godot_string(path);
		// Not from the engine's cache, which can have what the file was before.
		if (!loading_.count(path) && loader.load_threaded_request(file, "", false, ResourceLoader::CACHE_MODE_IGNORE) == OK) {
			loading_.insert(path);
		}
		Ref<Resource> loaded;
		if (loading_.count(path)) {
			if (!p_wait && loader.load_threaded_get_status(file) == ResourceLoader::THREAD_LOAD_IN_PROGRESS) {
				all = false;
				continue;
			}
			loaded = loaded_resource(file);
			loading_.erase(path);
		}
		project_.inputs().put_scene_model(loaded.is_valid() && scene->embedded.empty() ? read_scene(loaded, scene->path, scene->content) : unread(*scene));
	}
	return all;
}

Dictionary EditorProject::validate(const String &p_path, const String &p_text) {
	const std::string path = utf8_of(p_path);
	const base::FileId file = project_.tables().paths.intern(path);
	const Text text = base::SourceText::make(utf8_of(p_text));
	Open &open = open_[path];
	if (!open.text || !text || open.text->fingerprint() != text->fingerprint()) {
		open.text = text;
		view_.reset();
	}
	const std::shared_ptr<const Snapshot> view = editor_view();
	const auto check = [&] {
		open.inputs = project_.inputs().count();
		open.check = project_.check(view, { { file } }, front::Worker::Urgency::Awaited);
	};
	if (open.snapshot != view) {
		if (open.snapshot) {
			open.check.ticket.drop();
		}
		open.snapshot = view;
		check();
	}
	const auto until = std::chrono::steady_clock::now() + std::chrono::milliseconds(PATIENCE);
	const auto wait = [&] {
		return open.check.ticket.wait_for(std::max(std::chrono::duration_cast<std::chrono::milliseconds>(until - std::chrono::steady_clock::now()), std::chrono::milliseconds(0)));
	};
	const front::Ended *ended = wait();
	while (ended && asks_for_scenes(*ended)) {
		if (!supply(std::get<front::Needs>(*ended), false)) {
			ended = nullptr;
			break;
		}
		if (project_.inputs().count() == open.inputs) {
			break; // It has all that it asks for, and would ask again.
		}
		check();
		ended = wait();
	}
	open.late = !ended;
	const std::string defect = ended ? why_not_done(*ended) : std::string();
	if (ended && defect.empty()) {
		open.last = open.check.found;
	}

	Dictionary result;
	Array errors;
	Array warnings;
	bool valid = text != nullptr;
	if (!text) {
		Dictionary error;
		error["line"] = 1;
		error["column"] = 1;
		error["path"] = p_path;
		error["message"] = "The script is too long.";
		errors.push_back(error);
	} else if (!defect.empty()) {
		valid = false;
		Dictionary error;
		error["line"] = 1;
		error["column"] = 1;
		error["path"] = p_path;
		error["message"] = "This is a defect of the compiler, not of your code: it could not check the script: " + godot_string(defect);
		errors.push_back(error);
	}
	const auto show = [&](const base::Diagnostic &p_report, const syntax::ParsedFile &p_file) {
		Dictionary shown = at(p_report.location, p_file);
		shown["message"] = godot_string(p_report.message);
		if (p_report.severity == base::Severity::Error) {
			valid = false;
			shown["path"] = p_path;
			errors.push_back(shown);
			return;
		}
		// Hints too, for which the engine has no other place.
		shown["start_line"] = shown["line"];
		shown["end_line"] = shown["line"];
		shown["string_code"] = godot_string(p_report.warning);
		warnings.push_back(shown);
	};
	const outline::Script *script = nullptr;
	if (open.last) {
		script = open.last->state->decls().script(file.index());
	}
	const bool current = !open.late && defect.empty() && script;
	std::shared_ptr<const syntax::ParsedFile> parsed;
	if (!current && text) {
		// What the text itself tells, and the last reports of the rest.
		parsed = syntax::parse(file, text);
		for (const base::Diagnostic &report : parsed->diagnostics) {
			show(report, *parsed);
		}
	}
	if (script && (current || errors.is_empty())) {
		for (const project::Checked &checked : open.last->files) {
			for (const base::Diagnostic &report : checked.reports) {
				if (report.location.file == file && !unwritten(report)) {
					show(report, *script->tree);
				}
			}
		}
	}
	result["valid"] = valid;
	result["errors"] = errors;
	result["warnings"] = warnings;
	result["safe_lines"] = PackedInt32Array();
	result["functions"] = current ? functions_of(*script->tree, *script->outline) : (parsed ? functions_of(*parsed, *outline::build_outline(*parsed, project_.tables())) : PackedStringArray());
	return result;
}

Dictionary EditorProject::validate_text(const String &p_path, const String &p_text) {
	const Text text = base::SourceText::make(utf8_of(p_text));
	Dictionary result;
	result["valid"] = false;
	result["errors"] = Array();
	result["warnings"] = Array();
	result["safe_lines"] = PackedInt32Array();
	result["functions"] = PackedStringArray();
	if (text) {
		const std::shared_ptr<const syntax::ParsedFile> parsed = syntax::parse(project_.tables().paths.intern(utf8_of(p_path)), text);
		result["valid"] = std::none_of(parsed->diagnostics.begin(), parsed->diagnostics.end(), [](const base::Diagnostic &p_report) { return p_report.severity == base::Severity::Error; });
		result["functions"] = functions_of(*parsed, *outline::build_outline(*parsed, project_.tables()));
	}
	return result;
}

PackedStringArray EditorProject::functions_of(const syntax::ParsedFile &p_file, const outline::Outline &p_outline) {
	PackedStringArray functions;
	std::vector<std::string> prefixes(p_outline.decls.size());
	for (uint32_t i = 1; i < p_outline.decls.size(); i++) {
		const outline::Decl &decl = p_outline.decls[i];
		if (!decl.name.is_valid()) {
			continue;
		}
		const std::string name = prefixes[decl.parent] + std::string(project_.tables().names.text(decl.name));
		prefixes[i] = name + ".";
		if (decl.kind == base::DeclKind::Func) {
			const uint32_t line = p_file.lines.position(p_file.text().text(), p_file.tokens.offset(decl.name_token)).line;
			functions.push_back(godot_string(name + ":" + std::to_string(line)));
		}
	}
	return functions;
}

bool EditorProject::unwritten(const base::Diagnostic &p_report) {
	// Front.DeclView.unwritten in lean/Front/Entry.lean. This goes when the last part is there.
	if (p_report.code != "internal" || p_report.message.find("not written yet") == std::string::npos) {
		return false;
	}
	if (!told_unwritten_) {
		told_unwritten_ = true;
		UtilityFunctions::print("Petrichor does not check everything yet, so some errors in the bodies of functions are not shown. Scripts with @tool do not run in the editor yet.");
	}
	return true;
}

project::Project::Check EditorProject::checked(const std::shared_ptr<const Snapshot> &p_snapshot, const std::optional<std::vector<base::FileId>> &p_files, bool p_programs) {
	project::Project::Check check = project_.check(p_snapshot, p_files, front::Worker::Urgency::Awaited, p_programs);
	for (uint64_t inputs = 0; asks_for_scenes(check.ticket.wait());) {
		supply(std::get<front::Needs>(check.ticket.wait()), true);
		if (project_.inputs().count() == inputs) {
			break; // It has all that it asks for, and would ask again.
		}
		inputs = project_.inputs().count();
		check = project_.check(p_snapshot, p_files, front::Worker::Urgency::Awaited, p_programs);
	}
	return check;
}

std::vector<Built> EditorProject::build_all() {
	if (files_changed_) {
		read_disk();
	}
	std::vector<base::FileId> scripts;
	std::vector<Built> all;
	for (const base::FileId file : disk_->files()) {
		if (disk_->file(file)->kind == FileKind::Script) {
			scripts.push_back(file);
		}
	}
	const project::Project::Check check = checked(disk_, scripts, true);
	if (const std::string defect = why_not_done(check.ticket.wait()); !defect.empty()) {
		for (const base::FileId file : scripts) {
			Built script;
			script.path = godot_string(std::string(project_.tables().paths.text(file)));
			script.without = "this is a defect of the compiler, not of your code: " + defect;
			all.push_back(std::move(script));
		}
		return all;
	}
	std::map<std::string, std::pair<front::wire::Bytes, Built>> built;
	for (const project::Checked &file : check.found->files) {
		const std::string path(project_.tables().paths.text(file.file));
		if (const auto last = built_.find(path); last != built_.end() && !file.program.empty() && last->second.first == file.program) {
			all.push_back(last->second.second);
			built.insert(*last);
			continue;
		}
		Built script;
		script.path = godot_string(path);
		const std::string_view text(reinterpret_cast<const char *>(file.program.data()), file.program.size());
		if (text.empty()) {
			for (const base::Diagnostic &report : file.reports) {
				const snapshot::FileEntry *entry = report.location.file.is_valid() ? disk_->file(report.location.file) : nullptr;
				if (report.severity == base::Severity::Error && report.code != "internal" && entry && entry->text) {
					const auto place = base::LineTable(entry->text->text()).position(entry->text->text(), report.location.span.begin);
					script.errors.push_back(std::string(project_.tables().paths.text(report.location.file)) + ":" + std::to_string(place.line) + ":" + std::to_string(place.column) + ": " + report.message);
				}
			}
			if (script.errors.empty()) {
				for (const base::Diagnostic &report : file.reports) {
					script.without += report.code == "internal" ? report.message + " " : "";
				}
				script.without += script.without.empty() ? "This is a defect of the compiler: it gives neither a program nor a reason." : "";
			}
		} else if (text.substr(0, 5) == "none\n") {
			script.without = std::string(text.substr(5));
			std::replace(script.without.begin(), script.without.end(), '\n', ' ');
		} else if (std::string why; !admit_core_e(file.program.data(), file.program.size(), script.artifact, why)) {
			script.artifact.clear();
			script.without = why;
		} else {
			script.lines = front::lines_of(file.file.index(), check.found->state->decls(), project_.tables(), script.artifact);
		}
		if (!file.program.empty()) {
			built.emplace(path, std::pair(file.program, script));
		}
		all.push_back(std::move(script));
	}
	built_ = std::move(built);
	return all;
}

std::string EditorProject::check_all() {
	const project::Project::Check check = checked(editor_view(), std::nullopt, false);
	if (const std::string defect = why_not_done(check.ticket.wait()); !defect.empty()) {
		return defect;
	}
	std::string text;
	std::set<std::string> lines; // Two scenes can use one animation.
	const auto add = [&](const base::Diagnostic &p_report, const std::shared_ptr<const base::SourceText> &p_text) {
		std::string line = p_report.location.file.is_valid() ? std::string(project_.tables().paths.text(p_report.location.file).substr(6)) : "project.godot";
		const std::string place = ": " + p_report.code + p_report.warning;
		if (p_text) {
			const base::Span span = p_report.location.span;
			line += ":" + std::to_string(base::LineTable(p_text->text()).position(p_text->text(), span.begin).line) + place + " at `" + std::string(p_text->text().substr(span.begin, span.size())) + "`";
		} else {
			line += place;
		}
		line += ": " + p_report.message + "\n";
		if (lines.insert(line).second) {
			text += line;
		}
	};
	const auto text_of = [&](base::FileId p_file) {
		const snapshot::FileEntry *entry = p_file.is_valid() ? check.found->state->snapshot().file(p_file) : nullptr;
		return entry ? entry->text : nullptr;
	};
	for (const project::Checked &file : check.found->files) {
		for (const base::Diagnostic &report : file.reports) {
			if (!unwritten(report)) {
				add(report, text_of(report.location.file));
			}
		}
	}
	for (const project::CheckedSaved &saved : check.found->saved) {
		for (const base::Diagnostic &report : saved.reports) {
			add(report, text_of(report.location.file));
		}
	}
	return text;
}

void EditorProject::hold_checks(bool p_hold) {
	if (p_hold && !held_) {
		held_ = std::make_shared<std::atomic<bool>>(true);
		project_.run([held = held_](front::Bench &r_bench) -> front::Ended {
			while (*held && r_bench.stop == front::Stop::No) {
				std::this_thread::sleep_for(std::chrono::milliseconds(1));
			}
			return front::Done{};
		});
	} else if (!p_hold && held_) {
		*held_ = false;
		held_.reset();
		project_.run([](front::Bench &) -> front::Ended { return front::Done{}; }).wait();
	}
}

void EditorProject::closed(const String &p_path) {
	if (opened) {
		opened->forget_text(utf8_of(p_path));
	}
}

void EditorProject::files_changed() {
	if (opened) {
		opened->files_changed_ = true;
	}
}

void EditorProject::scenes_changed() {
	if (opened) {
		opened->scenes_changed_ = true;
	}
}

void EditorProject::extensions_changed() {
	forget_engine_classes();
	files_changed();
}

void EditorProject::forget_text(const std::string &p_path) {
	const auto found = open_.find(p_path);
	if (found == open_.end()) {
		return;
	}
	if (found->second.snapshot) {
		found->second.check.ticket.drop();
	}
	open_.erase(found);
	view_.reset();
}

void EditorProject::frame() {
	if (opened) {
		opened->ask_again();
	}
}

void EditorProject::ask_again() {
	const Ref<Script> script = open_.empty() ? Ref<Script>() : EditorInterface::get_singleton()->get_script_editor()->get_current_script();
	const auto found = script.is_valid() ? open_.find(utf8_of(script->get_path())) : open_.end();
	if (found == open_.end()) {
		return;
	}
	// Nobody sees it behind the scene editor, where every action would have it checked.
	CodeEdit *code = shown(script->get_path());
	if (!code || !code->is_visible_in_tree()) {
		return;
	}
	const Open &open = found->second;
	const bool outdated = files_changed_ || scenes_changed_ || !view_ || open.snapshot != view_;
	const front::Ended *ended = open.late ? open.check.ticket.poll() : nullptr;
	if (!outdated && ended && asks_for_scenes(*ended) && !supply(std::get<front::Needs>(*ended), false)) {
		return;
	}
	if (outdated || ended) {
		// The script editor checks a text at this signal of the node around its code
		// (editor/gui/code_editor.cpp:1735-1737, editor/script/script_editor_base.cpp:731; 6b1d992).
		code->get_parent()->emit_signal("validate_script");
	}
}

} // namespace petrichor
#endif
