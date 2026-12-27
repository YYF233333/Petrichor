#pragma once

// S0: an immutable copy of every input analysis reads (target architecture §3
// table, S0; §7). The adapter builds snapshots on an engine thread (B6b);
// analysis only reads them. No type here comes from Godot and nothing here
// calls the engine: the directory is built without godot-cpp's include paths
// (SConstruct core_env), so an engine include would not compile.

#include "compiler/base/decl_id.h"
#include "compiler/base/fingerprint.h"
#include "compiler/base/source.h"
#include "compiler/scene/scene_model.h"
#include "compiler/snapshot/engine_api.h"

#include <cstdint>
#include <functional>
#include <map>
#include <memory>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

namespace petrichor::compiler::snapshot {

// What a project file holds, as far as analysis cares.
enum class FileKind : uint8_t {
	Script, // this language's source (.pet)
	GDScript, // .gd
	CSharp, // .cs
	OtherScript, // another language's script the engine knows
	TextScene, // .tscn
	TextResource, // .tres
	BinaryScene, // .scn, user-saved or imported
	BinaryResource, // .res and other binary resources
	Other, // any other resource the editor's file system lists
};

enum class FileState : uint8_t {
	Present,
	Missing, // listed or named but not on disk (or deleted in the editor's view)
	Unreadable, // could not be read, or longer than base::MAX_SOURCE_BYTES
};

// One project file in one view.
struct FileEntry {
	base::FileId path;
	FileKind kind = FileKind::Other;
	FileState state = FileState::Present;
	// The text, for scripts of any language and text scenes and resources that
	// are Present; null otherwise. Its fingerprint is the file's.
	std::shared_ptr<const base::SourceText> text;
	// For files without text here: what the snapshot builder hashed to tell
	// versions apart (the file's bytes, or for an imported scene its import
	// hash, target architecture §4 S5). Zero when nothing could be hashed.
	// For a C# script beside its text: the version of the built assembly,
	// where its members come from.
	base::Fingerprint content;
	// Whether this entry comes from the editor's unsaved state rather than
	// from disk (an open script's buffer, an unsaved scene).
	bool unsaved = false;

	const base::Fingerprint &fingerprint() const { return text ? text->fingerprint() : content; }
};

// What the editor's file system says a resource file holds (old ProjectApi
// resource(), scene_index.cpp:778-804): its engine class, and for a text
// resource the script_class of its header.
struct ResourceInfo {
	std::string type; // engine class name, such as "PackedScene", "Texture2D"
	std::string script_class; // global class name from the header; empty if none
};

// An autoload as project settings declare it (`autoload/<name>`; old
// scene_index.cpp:866-893).
struct Autoload {
	base::NameId name;
	base::FileId path; // uid:// already resolved to a path
	// `*` in the setting: an engine singleton, which only then is a global
	// identifier (spec §11.1; old scene_index.cpp:866-877 counts only these).
	bool singleton = false;
	bool is_scene = false; // a .tscn/.scn rather than a script
};

// One row of the engine's global class table (ProjectSettings
// get_global_class_list), for classes of every language. Analysis takes this
// language's own classes from its outlines (S3), not from here: the engine's
// table follows saved files and the last scan, the outlines follow the view
// (old: an unsaved class_name was visible only in its own file,
// script_classes.cpp:396-401).
struct GlobalClass {
	base::NameId name;
	base::FileId path;
	std::string language; // as the engine names it: "GDScript", "C#", ...
	std::string base; // the base's global name or engine class, as the table has it
	std::string icon;
	bool is_abstract = false;
	bool is_tool = false;
};

// A script of another language without a class_name still has a class
// (spec §11.1, reachable by preload): its native base and base script, as
// EditorFileSystem knows them without compiling it (old scene_index.cpp:932-971).
struct ScriptClassInfo {
	base::FileId path;
	base::NameId global_name; // invalid without a class_name
	base::FileId base_script; // invalid when the base is an engine class
	std::string native_base; // the engine class its objects have
	// The engine has not read the file yet, so its class_name may be another than
	// `global_name`, or be there although that is invalid.
	bool unread = false;
};

// Project settings the compiler reads. Each field names the spec rule that
// reads it; a setting no rule reads is not copied.
struct ProjectSettings {
	base::FileId main_scene; // application/run/main_scene; spec §7.2, §7.3, §7.5 (use as a root)
	std::vector<std::string> input_actions; // input/*; completion and checks of action names
	std::vector<Autoload> autoloads; // in the order of the settings
};

// One immutable view of the project's inputs.
//
// Invariants:
// - Immutable once published. Everything in it is reached through
//   shared_ptr<const>, and a snapshot made from another (an editor view over
//   a disk view, a session's or a migration round's texts over either)
//   shares every part it does not replace (target architecture §3 table S0,
//   §8.7).
// - Every per-file entry has a fingerprint; whatever analysis computes from
//   an entry it keys by that fingerprint, never by the snapshot (§7
//   invariant 3), so results carry over between snapshots and views.
// - Lookups are by FileId or NameId and do not depend on the order things
//   were added in; lists that are shown (files, classes, autoloads) are
//   sorted by path or name text, or kept in the order the project declares.
// - Nothing here asks the engine anything. What is not here is missing:
//   analysis asks for it through input.h, and the calling thread fetches it.
class Snapshot {
public:
	enum class View : uint8_t {
		Disk,
		Editor, // disk with the editor's unsaved scripts and scenes over it
	};

	// Monotonic for the project service's life; names the snapshot in a job
	// (target architecture §7 flow step 1). Two snapshots with equal inputs
	// may have different revisions; results never key on it.
	uint64_t revision() const { return revision_; }
	View view() const { return view_; }

	// Every project file the snapshot knows, sorted by path text.
	const std::vector<base::FileId> &files() const;
	// Null when the snapshot does not know the file at all (not listed, never
	// named): analysis then treats it as missing and reports, as for a file
	// that is not there. A file it knows but has no text for has state and
	// kind only.
	const FileEntry *file(base::FileId p_path) const;

	const ProjectSettings &settings() const { return *settings_; }
	const std::vector<GlobalClass> &global_classes() const { return *global_classes_; }
	const GlobalClass *global_class(base::NameId p_name) const;
	const ScriptClassInfo *script_class(base::FileId p_path) const;
	// Null when the editor's file system has not typed the file: analysis asks
	// for it (input.h ResourceTypeRequest).
	const ResourceInfo *resource(base::FileId p_path) const;
	// "uid://..." to path; invalid when unknown.
	base::FileId uid_path(std::string_view p_uid) const;
	const std::map<std::string, base::FileId, std::less<>> &uids() const;
	const EngineApiTable &engine() const { return *engine_; }
	// Scene models the snapshot carries: the editor's unsaved scenes, which the
	// adapter packs into the editor's view when it publishes (target
	// architecture §7, "未保存的场景由适配层在主线程上把内存里的节点树打包进人的视图"),
	// and imported scenes it has already read. Null otherwise; the scene
	// facts then read the text or request the model (scene/scene_facts.h). A
	// carried model's `content` equals its file entry's fingerprint.
	std::shared_ptr<const scene::SceneModel> scene_model(const scene::SceneKey &p_key) const;

	// A snapshot with these files replaced or added, sharing the rest: how a
	// view over another is made (the editor's unsaved buffers, a language
	// server session's documents, a migration round's candidate texts).
	std::shared_ptr<const Snapshot> with_files(const base::PathTable &p_paths, uint64_t p_revision, View p_view, std::vector<FileEntry> p_files) const;

	size_t heap_bytes() const;

	// The snapshot builder (B6b) and tests assemble snapshots through
	// SnapshotBuilder; nothing else makes one.
	friend class SnapshotBuilder;

private:
	Snapshot() = default;

	uint64_t revision_ = 0;
	View view_ = View::Disk;
	struct Files;
	std::shared_ptr<const Files> files_;
	std::shared_ptr<const ProjectSettings> settings_;
	std::shared_ptr<const std::vector<GlobalClass>> global_classes_;
	struct GlobalClassIndex;
	std::shared_ptr<const GlobalClassIndex> global_class_index_;
	struct ScriptClasses;
	std::shared_ptr<const ScriptClasses> script_classes_;
	struct Resources;
	std::shared_ptr<const Resources> resources_;
	struct Uids;
	std::shared_ptr<const Uids> uids_;
	struct SceneModels;
	std::shared_ptr<const SceneModels> scene_models_;
	std::shared_ptr<const EngineApiTable> engine_;
};

// Assembles a snapshot. Used by the adapter on an engine thread (B6b) and by
// tests (the successor of tests/compiler's FakeProject), never by analysis.
class SnapshotBuilder {
public:
	// `p_paths` gives the text that lists are sorted by (ids order nothing,
	// base/interner.h); it must outlive the builder.
	SnapshotBuilder(const base::PathTable &p_paths, uint64_t p_revision, Snapshot::View p_view, std::shared_ptr<const EngineApiTable> p_engine);
	// Starts from another snapshot's parts, to replace some of them.
	SnapshotBuilder(const base::PathTable &p_paths, const Snapshot &p_from, uint64_t p_revision, Snapshot::View p_view);
	~SnapshotBuilder();
	SnapshotBuilder(const SnapshotBuilder &) = delete;
	SnapshotBuilder &operator=(const SnapshotBuilder &) = delete;

	void set_file(FileEntry p_entry);
	void remove_file(base::FileId p_path);
	void set_settings(ProjectSettings p_settings);
	void set_global_classes(std::vector<GlobalClass> p_classes);
	void set_script_class(ScriptClassInfo p_info);
	void set_resource(base::FileId p_path, ResourceInfo p_info);
	void set_uid(std::string p_uid, base::FileId p_path);
	void set_scene_model(std::shared_ptr<const scene::SceneModel> p_model);

	std::shared_ptr<const Snapshot> build();

private:
	const base::PathTable *paths_;
	std::shared_ptr<Snapshot> snapshot_;
	struct Pending;
	std::unique_ptr<Pending> pending_;
};

} // namespace petrichor::compiler::snapshot
