#include "adapter/editor/editor_project.h"

#ifdef TOOLS_ENABLED
#include "adapter/admit.h"
#include "adapter/editor/engine_classes.h"
#include "adapter/editor/scene_reader.h"
#include "adapter/editor/script_header.h"
#include "adapter/load.h"
#include "adapter/text.h"
#include "compiler/outline/outline.h"

#include <godot_cpp/classes/class_db_singleton.hpp>
#include <godot_cpp/classes/code_edit.hpp>
#include <godot_cpp/classes/display_server.hpp>
#include <godot_cpp/classes/editor_file_system.hpp>
#include <godot_cpp/classes/editor_file_system_directory.hpp>
#include <godot_cpp/classes/editor_interface.hpp>
#include <godot_cpp/classes/file_access.hpp>
#include <godot_cpp/classes/os.hpp>
#include <godot_cpp/classes/packed_scene.hpp>
#include <godot_cpp/classes/project_settings.hpp>
#include <godot_cpp/classes/resource_loader.hpp>
#include <godot_cpp/classes/resource_uid.hpp>
#include <godot_cpp/classes/script.hpp>
#include <godot_cpp/classes/script_editor.hpp>
#include <godot_cpp/classes/script_editor_base.hpp>
#include <godot_cpp/variant/utility_functions.hpp>

#include <algorithm>
#include <set>
#include <string_view>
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

// Null where the file cannot be read, or is too long.
std::shared_ptr<const base::SourceText> read_text(const std::string &p_path) {
	const PackedByteArray bytes = FileAccess::get_file_as_bytes(godot_string(p_path));
	if (FileAccess::get_open_error() != OK) {
		return nullptr;
	}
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
			// The scene of an autoload gets the path of its UID (main/main.cpp:4566-4572, 6b1d992).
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

std::optional<std::string> path_of_uid(const std::string &p_uid) {
	ResourceUID &known = *ResourceUID::get_singleton();
	const int64_t id = known.text_to_id(godot_string(p_uid));
	return id != ResourceUID::INVALID_ID && known.has_id(id) ? std::optional<std::string>(utf8_of(known.get_id_path(id))) : std::nullopt;
}

// As the user reads them.
Reports reports_of(std::vector<std::string> p_errors, const std::vector<front::Notice> &p_notices) {
	Reports reports{ std::move(p_errors), {}, {} };
	for (const front::Notice &notice : p_notices) {
		(notice.hint ? reports.hints : reports.warnings).push_back(notice.text + " (" + notice.code + ")");
	}
	return reports;
}

// The tree of the editor's file system is empty until its first scan has ended
// (editor/file_system/editor_file_system.cpp:3791, 1800-1806; 6b1d992).
bool has_scanned(EditorFileSystem &r_system) {
	const EditorFileSystemDirectory *root = r_system.get_filesystem();
	return !root || root->get_file_count() > 0 || root->get_subdir_count() > 0;
}

// Of a script of another language that the file system does not have: whether the list of
// global classes can be wrong about it.
struct Doubt {
	bool listed = false; // It is in the list.
	bool unlisted = false;
};

Doubt doubt_of(EditorFileSystem &r_system, const Array &p_global_classes) {
	if (has_scanned(r_system)) {
		return {}; // The file is so new that the engine does not have its class either.
	}
	// The progress dialog can run the main loop before the scan thread starts. The list
	// can still be from the last session (editor/gui/progress_dialog.cpp:159-165,
	// editor/file_system/editor_file_system.cpp:332-341, 1138-1145, 6b1d992).
	if (!is_headless() && r_system.get_filesystem_path("res://")) {
		return { true, true };
	}
	// The list got the name of every script before the thread started, but it has one file for
	// each (editor/file_system/editor_file_system.cpp:332-341, core/object/script_language.cpp:408-432;
	// 6b1d992). So a script that is not in it has no name, or lost it to one that is. Then the
	// name is known to be taken, unless it is a script of this language that has it.
	for (const Variant &each : p_global_classes) {
		if (kind_of(utf8_of(Dictionary(each).get("path", String()))) == FileKind::Script) {
			return { false, true };
		}
	}
	return {};
}

// Ends the first scan where that can be done here. A build from the command line begins while
// the scan's thread runs (main/main.cpp:5231-5239; 6b1d992), which first forgets every uid and
// then finds them again (editor/file_system/editor_file_system.cpp:513, 1396-1407). The class of
// each file and what each script declares are there once the node of the file system has done in
// its next frame what comes after the thread (:1764-1817). That would be too late.
//
// Not in a window: somebody may wait for it, and there may be no thread that ends (`doubt_of`).
// Nor before an export, which begins as soon as the scan has ended, and builds too
// (editor/editor_node.cpp:1403-1475; 6b1d992).
void end_first_scan(EditorFileSystem &r_system) {
	if (has_scanned(r_system) || !is_headless()) {
		return;
	}
	for (const String &arg : OS::get_singleton()->get_cmdline_args()) {
		if (arg.begins_with("--export-")) {
			return;
		}
	}
	// The thread waits for nothing here: the editor waits for it in the same way when it quits
	// (editor/file_system/editor_file_system.cpp:1747-1753).
	while (!r_system.get_filesystem_path("res://")) {
		OS::get_singleton()->delay_msec(1);
	}
	r_system.notification(Node::NOTIFICATION_PROCESS);
}

// What the class of a script of another language stands on. The editor's file system reads
// it from the file without compiling it: the name of a class, the project's or the engine's
// (editor/file_system/editor_file_system.cpp:2095-2105; 6b1d992).
snapshot::ScriptClassInfo class_info(base::ProjectTables &r_tables, EditorFileSystem &r_system, const String &p_path, const Array &p_global_classes, Doubt p_doubt) {
	snapshot::ScriptClassInfo info;
	info.path = r_tables.paths.intern(utf8_of(p_path));
	// From the last scan that has ended, also while another one runs.
	EditorFileSystemDirectory *folder = r_system.get_filesystem();
	for (const String &name : p_path.trim_prefix("res://").get_base_dir().split("/", false)) {
		const int32_t place = folder ? folder->find_dir_index(name) : -1;
		folder = place < 0 ? nullptr : folder->get_subdir(place);
	}
	const int32_t index = folder ? folder->find_file_index(p_path.get_file()) : -1;
	if (index < 0) {
		for (const Variant &each : p_global_classes) {
			const Dictionary entry = each;
			if (entry.get("path", String()) == Variant(p_path)) {
				info.global_name = r_tables.names.intern(utf8_of(entry.get("class", String())));
			}
		}
		info.unread = info.global_name.is_valid() ? p_doubt.listed : p_doubt.unlisted;
		return info;
	}
	if (const String name = folder->get_file_script_class_name(index); !name.is_empty()) {
		info.global_name = r_tables.names.intern(utf8_of(name));
	}
	String above = folder->get_file_script_class_extends(index);
	for (int64_t steps = 0; steps <= p_global_classes.size() && !ClassDBSingleton::get_singleton()->class_exists(above); steps++) {
		const Dictionary entry = global_class(p_global_classes, above);
		if (entry.is_empty()) {
			break;
		}
		if (!info.base_script.is_valid()) {
			info.base_script = r_tables.paths.intern(utf8_of(entry.get("path", String())));
		}
		above = entry.get("base", String());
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

// The code editor in which somebody sees the script now. Behind the scene editor nobody does.
CodeEdit *shown(const String &p_path) {
	ScriptEditor *editor = EditorInterface::get_singleton()->get_script_editor();
	const Ref<Script> script = editor ? editor->get_current_script() : Ref<Script>();
	ScriptEditorBase *current = script.is_valid() && script->get_path() == p_path ? editor->get_current_editor() : nullptr;
	CodeEdit *code = current ? Object::cast_to<CodeEdit>(current->get_base_editor()) : nullptr;
	return code && code->is_visible_in_tree() ? code : nullptr;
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

front::ScriptReport error_of(std::string p_text) {
	front::ScriptReport report;
	report.text = std::move(p_text);
	return report;
}

// What the text of a script tells by itself.
std::vector<front::ScriptReport> syntax_errors(const syntax::ParsedFile &p_file) {
	std::vector<front::ScriptReport> reports;
	for (const base::Diagnostic &found : p_file.diagnostics) {
		if (found.severity == base::Severity::Error) {
			reports.push_back(error_of(found.message));
			reports.back().at = p_file.lines.position(p_file.text().text(), found.location.span.begin);
		}
	}
	return reports;
}

// As ScriptLanguageExtension::_validate gives it.
Dictionary validation(const String &p_path, const std::vector<front::ScriptReport> &p_reports, const PackedStringArray &p_functions) {
	Array errors;
	Array warnings;
	for (const front::ScriptReport &report : p_reports) {
		const base::SourcePosition at = report.at.value_or(base::SourcePosition{ 1, 1 });
		Dictionary shown;
		shown["line"] = at.line;
		shown["column"] = at.column;
		shown["message"] = godot_string(report.text);
		if (report.severity == front::wire::Severity::Error) {
			shown["path"] = p_path;
			errors.push_back(shown);
			continue;
		}
		// Hints too, for which the engine has no other place.
		shown["start_line"] = at.line;
		shown["end_line"] = at.line;
		shown["string_code"] = godot_string(report.code);
		warnings.push_back(shown);
	}
	Dictionary result;
	result["valid"] = errors.is_empty();
	result["errors"] = errors;
	result["warnings"] = warnings;
	result["safe_lines"] = PackedInt32Array();
	result["functions"] = p_functions;
	return result;
}

} // namespace

// The editor identifies its headless mode this way (editor/editor_node.cpp:8568-8569,
// 6b1d992).
bool is_headless() {
	return DisplayServer::get_singleton()->get_name() == "headless";
}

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

void EditorProject::read_disk(bool p_anew) {
	files_changed_ = false;
	base::ProjectTables &tables = project_.tables();
	snapshot::SnapshotBuilder builder(tables.paths, ++revision_, snapshot::Snapshot::View::Disk, engine_classes());
	EditorFileSystem *system = EditorInterface::get_singleton()->get_resource_filesystem();
	const Array global_classes = ProjectSettings::get_singleton()->get_global_class_list();
	const Doubt doubt = system ? doubt_of(*system, global_classes) : Doubt();
	std::map<std::string, Known> files;
	std::set<std::string> uids;
	std::map<std::string, bool> scripts; // By the class that the engine gives a file.
	for (const auto &[path, stat] : walk_project(project_directory(), &skipped_)) {
		snapshot::FileEntry entry;
		entry.path = tables.paths.intern(path);
		entry.kind = kind_of(path);
		const auto known = files_.find(path);
		const bool keeps = !p_anew && known != files_.end() && known->second.stat == stat;
		Known now = keeps ? known->second : Known{ stat, nullptr, {} };
		const std::string type = system ? utf8_of(system->get_file_type(godot_string(path))) : std::string();
		if (entry.kind == FileKind::Other && !type.empty()) {
			const auto [script, added] = scripts.try_emplace(type, false);
			if (added) {
				script->second = ClassDBSingleton::get_singleton()->is_parent_class(godot_string(type), "Script");
			}
			// A scene here is imported, and a script one of a language that `kind_of` does not know.
			entry.kind = type == "PackedScene" ? FileKind::BinaryScene : (script->second ? FileKind::OtherScript : FileKind::Other);
		}
		const bool binary = entry.kind == FileKind::BinaryScene || entry.kind == FileKind::BinaryResource;
		if (entry.kind != FileKind::Other && !binary) {
			if (!now.text) {
				now.text = read_text(path);
				now.uids = now.text ? uids_in(now.text->text()) : std::vector<std::string>();
			}
			if (!now.text && !FileAccess::file_exists(godot_string(path))) {
				continue; // It went meanwhile.
			}
			entry.text = now.text;
			entry.state = now.text ? snapshot::FileState::Present : snapshot::FileState::Unreadable;
			uids.insert(now.uids.begin(), now.uids.end());
			if (system && (entry.kind == FileKind::GDScript || entry.kind == FileKind::CSharp)) {
				builder.set_script_class(class_info(tables, *system, godot_string(path), global_classes, doubt));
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
	for (const std::string &uid : uids) {
		if (const std::optional<std::string> path = path_of_uid(uid)) {
			builder.set_uid(uid, tables.paths.intern(*path));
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
				for (const std::string &uid : uids_in(open.text->text())) {
					if (const std::optional<std::string> file = path_of_uid(uid)) {
						builder.set_uid(uid, tables.paths.intern(*file));
					}
				}
				same = false;
			}
		}
		for (const auto &[path, model] : scenes_) {
			const snapshot::FileEntry *saved = disk_->file(model->key.path);
			if (!saved) {
				continue; // Its file has gone since.
			}
			snapshot::FileEntry entry;
			entry.path = model->key.path;
			entry.kind = saved->kind;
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
		const auto reads = [&] { return !p_wait && loader.load_threaded_get_status(file) == ResourceLoader::THREAD_LOAD_IN_PROGRESS; };
		if (const auto before = loading_.find(path); before != loading_.end() && before->second != scene->content) {
			// It was asked for when the file was another, so what comes can be of that.
			if (reads()) {
				all = false;
				continue;
			}
			loaded_resource(file);
			loading_.erase(before);
		}
		// Not from the engine's cache, which can have what the file was before.
		if (!loading_.count(path) && loader.load_threaded_request(file, "", false, ResourceLoader::CACHE_MODE_IGNORE) == OK) {
			loading_.emplace(path, scene->content);
		}
		Ref<Resource> loaded;
		if (loading_.count(path)) {
			if (reads()) {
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

const front::Ended *EditorProject::check(std::optional<std::chrono::milliseconds> p_patience) {
	const std::shared_ptr<const Snapshot> view = editor_view();
	const auto begin = [&] {
		inputs_ = project_.inputs().count();
		check_ = project_.analyze(view, skipped_, front::Worker::Urgency::Awaited);
	};
	if (checked_ != view) {
		if (checked_) {
			check_.ticket.drop();
		}
		checked_ = view;
		begin();
	}
	using Clock = std::chrono::steady_clock;
	const Clock::time_point until = Clock::now() + p_patience.value_or(std::chrono::milliseconds(0));
	for (;;) {
		const auto left = std::chrono::duration_cast<std::chrono::milliseconds>(until - Clock::now());
		const front::Ended *ended = p_patience ? check_.ticket.wait_for(std::max(left, std::chrono::milliseconds(0))) : &check_.ticket.wait();
		const front::Needs *needs = ended ? std::get_if<front::Needs>(ended) : nullptr;
		if (!needs) {
			return ended;
		}
		if (!supply(*needs, !p_patience)) {
			return nullptr;
		}
		if (project_.inputs().count() == inputs_) {
			return ended; // It has all that it asks for, and would ask again.
		}
		begin();
	}
}

Dictionary EditorProject::validate(const String &p_path, const String &p_text) {
	const std::string path = utf8_of(p_path);
	const Text text = base::SourceText::make(utf8_of(p_text));
	Open &open = open_[path];
	if (!open.text || !text || open.text->fingerprint() != text->fingerprint()) {
		open.text = text;
		view_.reset();
	}
	// Reports that are not there yet come at a frame after this one (`ask_again`).
	const front::Ended *ended = check(std::chrono::milliseconds(shown(p_path) ? 0 : PATIENCE));
	open.revision = checked_->revision();
	open.late = !ended;
	if (!text) {
		return validation(p_path, { error_of("The script is too long.") }, PackedStringArray());
	}
	const std::shared_ptr<const syntax::ParsedFile> parsed = syntax::parse(project_.tables().paths.intern(path), text);
	std::vector<front::ScriptReport> reports;
	if (!ended) {
		reports = syntax_errors(*parsed);
	} else if (const std::string defect = why_not_done(*ended); !defect.empty()) {
		reports.push_back(error_of("This is a defect of the compiler, not of your code: it could not check the script: " + defect));
	} else {
		for (const front::CheckedScript &script : check_.found->scripts) {
			if (script.path == path) {
				reports = script.reports;
			}
		}
	}
	return validation(p_path, reports, functions_of(*parsed));
}

Dictionary EditorProject::validate_text(const String &p_path, const String &p_text) {
	const Text text = base::SourceText::make(utf8_of(p_text));
	if (!text) {
		return validation(p_path, { error_of("The script is too long.") }, PackedStringArray());
	}
	const std::shared_ptr<const syntax::ParsedFile> parsed = syntax::parse(project_.tables().paths.intern(utf8_of(p_path)), text);
	return validation(p_path, syntax_errors(*parsed), functions_of(*parsed));
}

PackedStringArray EditorProject::functions_of(const syntax::ParsedFile &p_file) {
	const auto found = outline::build_outline(p_file, project_.tables());
	PackedStringArray functions;
	std::vector<std::string> prefixes(found->decls.size());
	for (uint32_t i = 1; i < found->decls.size(); i++) {
		const outline::Decl &decl = found->decls[i];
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

BuiltProject EditorProject::build_all(bool p_debug) {
	BuiltProject built;
	const auto fails = [&](const std::string &p_path, const std::string &p_why) {
		built.scripts.push_back({ godot_string(p_path), {}, {}, { { p_path + ": " + p_why }, {}, {} } });
	};
	EditorProject *project = get();
	if (!project) {
		for (const auto &[path, stat] : walk_project(project_directory())) {
			if (kind_of(path) == FileKind::Script) {
				fails(path, "Petrichor cannot compile it without its Lean library.");
			}
		}
		return built;
	}
	EditorFileSystem &system = *EditorInterface::get_singleton()->get_resource_filesystem();
	end_first_scan(system);
	const bool scanned = has_scanned(system);
	project->read_disk(true); // The editor may not have noticed yet what another program wrote.
	const auto untold = [&]() -> std::string {
		for (const base::FileId file : project->disk_->files()) {
			if (const snapshot::ScriptClassInfo *info = project->disk_->script_class(file); info && info->unread) {
				return std::string(project->project_.tables().paths.text(file));
			}
		}
		return std::string();
	};
	const std::string again = "Build again after the scan. On the command line, use --headless, and do not export with the same command";
	std::vector<std::string> scripts;
	std::string unread; // Why the scripts that can be read are not compiled either.
	if (const std::string path = untold(); !path.empty()) {
		unread = "Godot has not ended its first scan of the project, and cannot tell yet which class_name " + path + " has. " + again;
	}
	for (const base::FileId file : project->disk_->files()) {
		const snapshot::FileEntry &entry = *project->disk_->file(file);
		if (entry.kind != FileKind::Script) {
			continue;
		}
		const std::string path(project->project_.tables().paths.text(file));
		if (entry.text) {
			scripts.push_back(path);
			continue;
		}
		const bool too_long = project->files_.at(path).stat.size > int64_t(base::MAX_SOURCE_BYTES);
		fails(path, too_long ? "The script is too long." : "The script cannot be read.");
		unread = "it cannot read " + path + ", another script of the project";
	}
	if (!unread.empty()) {
		// Whatever uses that file would look wrong without its declarations.
		for (const std::string &path : scripts) {
			fails(path, "This is no error in the script. Petrichor did not compile it, because " + unread + ".");
		}
		return built;
	}
	if (scripts.empty()) {
		return built; // There is no script for a scene to have.
	}
	// Before the scan has ended, a uid or a file that the engine does not know yet would look as
	// if it were not there. So nothing is said of the project beside the scripts.
	const std::string early = "Godot has not ended its first scan of the project, so nothing was taken from its scenes and resources. " + again + ".";
	std::optional<std::vector<std::string>> skipped;
	if (scanned) {
		skipped = project->skipped_;
	} else {
		built.files.push_back({ SETTINGS, {}, { early } });
	}
	project::Project::Build build;
	uint64_t answers;
	const front::Needs *needs;
	do {
		answers = project->project_.inputs().count();
		build = project->project_.build(project->disk_, skipped, p_debug);
		needs = std::get_if<front::Needs>(&build.ticket.wait());
		if (needs) {
			project->supply(*needs, true);
		}
	} while (needs && project->project_.inputs().count() != answers);
	if (const std::string defect = why_not_done(build.ticket.wait()); !defect.empty()) {
		for (const std::string &path : scripts) {
			fails(path, "This is a defect of the compiler, not of your code: it could not compile the project: " + defect);
		}
		return built;
	}
	for (const front::Compiled &script : build.found->scripts) {
		std::vector<std::string> errors = script.errors;
		if (!scanned && script.status == front::Compiled::Status::Unsupported) {
			errors.push_back(script.path + ": [unsupported] " + early); // That can be all that it wants.
		}
		built.scripts.push_back({ godot_string(script.path), script.artifact, script.lines, reports_of(std::move(errors), script.notices) });
	}
	if (build.found->scenes) {
		for (const front::SceneReport &scene : *build.found->scenes) {
			std::vector<std::string> errors;
			bool can_try = true;
			for (const front::SceneReport::Fault &fault : scene.errors) {
				errors.push_back(fault.text);
				can_try = can_try && fault.code == "missing_fields" && scene.path != SETTINGS;
			}
			std::vector<std::string> gaps;
			for (const front::SceneReport::Gap &gap : scene.gaps) {
				gaps.push_back(gap.text + (gap.unsupported ? " (unsupported)" : ""));
			}
			built.files.push_back({ godot_string(scene.path), reports_of(std::move(errors), scene.notices), std::move(gaps), can_try });
		}
	}
	return built;
}

std::string EditorProject::check_all() {
	if (const std::string defect = why_not_done(*check(std::nullopt)); !defect.empty()) {
		return defect;
	}
	constexpr size_t SCHEME = std::string_view("res://").size();
	std::string text;
	std::set<std::string> lines; // Two scenes can use one animation.
	const auto add = [&](const std::string &p_line) {
		if (lines.insert(p_line).second) {
			text += p_line.substr(SCHEME) + "\n";
		}
	};
	for (const front::CheckedScript &script : check_.found->scripts) {
		for (const front::ScriptReport &report : script.reports) {
			std::string line = script.path;
			line += report.at ? ":" + std::to_string(report.at->line) : "";
			line += report.code.empty() ? "" : ": " + report.code;
			line += report.excerpt.empty() ? "" : " at `" + report.excerpt + "`";
			add(line + ": " + report.text);
		}
	}
	if (check_.found->scenes) {
		for (const front::SceneReport &scene : *check_.found->scenes) {
			for (const front::SceneReport::Fault &fault : scene.errors) {
				add(fault.text + " (" + fault.code + ")");
			}
			for (const front::Notice &notice : scene.notices) {
				add(notice.text + " (" + notice.code + ")");
			}
		}
	}
	return text;
}

void EditorProject::hold_checks(bool p_hold) {
	if (p_hold && !held_) {
		held_ = std::make_shared<std::atomic<bool>>(true);
		project_.run([held = held_](const front::StopFlag &p_stop) -> front::Ended {
			while (*held && p_stop == front::Stop::No) {
				std::this_thread::sleep_for(std::chrono::milliseconds(1));
			}
			return front::Done{};
		});
	} else if (!p_hold && held_) {
		*held_ = false;
		held_.reset();
		project_.run([](const front::StopFlag &) -> front::Ended { return front::Done{}; }).wait();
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
	if (open_.erase(p_path) > 0) {
		view_.reset();
	}
}

void EditorProject::frame() {
	if (opened) {
		opened->ask_again();
	}
}

void EditorProject::ask_again() {
	if (open_.empty()) {
		return;
	}
	ScriptEditor &editor = *EditorInterface::get_singleton()->get_script_editor();
	// The script editor checks a text at this signal of the node around its code
	// (editor/gui/code_editor.cpp:1735-1737, editor/script/script_editor_base.cpp:731; 6b1d992).
	const auto ask = [](CodeEdit *p_code) { p_code->get_parent()->emit_signal("validate_script"); };
	const Ref<Script> script = editor.get_current_script();
	const auto found = script.is_valid() ? open_.find(utf8_of(script->get_path())) : open_.end();
	// Where nobody sees it, every action in the scene editor would have it checked.
	CodeEdit *code = found == open_.end() ? nullptr : shown(script->get_path());
	if (code && (files_changed_ || scenes_changed_ || !view_ || found->second.revision != view_->revision())) {
		ask(code);
	}
	const auto is_late = [](const auto &p_open) { return p_open.second.late; };
	if (std::none_of(open_.begin(), open_.end(), is_late) || !check(std::chrono::milliseconds(0))) {
		return;
	}
	// Those that nobody sees too. The engine does not say whose text an editor has.
	std::vector<CodeEdit *> late;
	for (const Variant &each : Array(editor.get_open_script_editors())) {
		const ScriptEditorBase *tab = Object::cast_to<ScriptEditorBase>(each);
		CodeEdit *behind = tab ? Object::cast_to<CodeEdit>(tab->get_base_editor()) : nullptr;
		const Text text = behind ? base::SourceText::make(utf8_of(behind->get_text())) : nullptr;
		if (text && std::any_of(open_.begin(), open_.end(), [&](const auto &p_open) { return is_late(p_open) && p_open.second.text && p_open.second.text->fingerprint() == text->fingerprint(); })) {
			late.push_back(behind);
		}
	}
	for (auto &[path, open] : open_) {
		open.late = false; // Also of a script that no tab has any more.
	}
	std::for_each(late.begin(), late.end(), ask);
}

} // namespace petrichor
#endif
