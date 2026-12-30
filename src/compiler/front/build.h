#pragma once

// Lean numbers scripts in input order. Host facts must be independent of those IDs.

#include "admit/front.h"
#include "compiler/base/source.h"
#include "compiler/engine/host_facts.h"
#include "compiler/front/ended.h"
#include "compiler/front/wire.gen.h"
#include "compiler/scene/scene_model.h"
#include "compiler/snapshot/snapshot.h"

#include <cstdint>
#include <memory>
#include <optional>
#include <string>
#include <unordered_map>
#include <utility>
#include <variant>
#include <vector>

namespace petrichor::compiler::front {

struct Source {
	std::string path; // The full `res://` path.
	std::string bytes; // Of the file, with the byte-order mark that it may begin with.
};

// The project beside these scripts, as the host has read it: each file on its own, with its
// references as they are written. What a scene has in the end and what is missing, Lean works
// out (lean/Front/Scene/Model.lean).
struct World {
	// A scene or a resource, with the text that its places are in, if it was read from one.
	struct Layer {
		std::shared_ptr<const scene::SceneModel> model;
		std::shared_ptr<const base::SourceText> text;
	};
	// A script of another language.
	struct Foreign {
		std::string global_name; // Empty if it has none.
		// What it extends: the path of a script, or else a class of the engine. Both are empty
		// where nobody knows.
		std::string base_script;
		std::string native_base;
		std::vector<std::string> mentions; // The paths in its strings.
	};
	using Unread = wire::build::Unread;
	struct Other {}; // No rule asks what is in it.

	struct File {
		std::string path;
		std::string type; // The engine's class of what is in it. Empty where nobody knows.
		std::variant<Layer, Foreign, Unread, Other> held;
	};
	struct Autoload {
		std::string name;
		std::string path;
		bool global = false; // Its name is one outside every class.
	};

	std::vector<File> files; // Every file but the scripts that are built, by their paths.
	// What is in the project's directory and not looked at, a directory with a "/" at its end.
	// Whether something is in there, nobody knows.
	std::vector<std::string> skipped;
	// Every uid that a text writes and the engine knows, with its path.
	std::vector<std::pair<std::string, std::string>> uids;
	// The path of the main scene. A path of the settings is empty where they have a uid that
	// the engine does not know.
	std::optional<std::string> main;
	std::vector<Autoload> autoloads; // In the order of the settings.
};

// A warning or a hint.
struct Notice {
	bool hint = false;
	std::string code; // Its name in @warning_ignore.
	std::string text; // "path:line:column: message"
};

// What became of a script. One that is Done has an artifact, and any other has errors. Its
// notices say nothing about that.
struct Compiled {
	using Status = wire::build::Status;
	std::string path;
	Status status = Status::Done;
	wire::Bytes artifact;
	wire::Bytes lines; // exec/lines.h. A release build can have none.
	std::vector<std::string> errors; // "path:line:column: message"
	std::vector<Notice> notices;
};

// What the check of a scene or resource file has found, or that of the project's settings,
// whose path is res://project.godot. It says nothing of any script, and takes no program away.
struct SceneReport {
	struct Fault {
		std::string code;
		std::string text; // "path:line:column: message"
	};
	// What was not checked, and why. It is no error.
	struct Gap {
		// The compiler does not support it yet. Otherwise something in the project could not be
		// read.
		bool unsupported = false;
		std::string text;
	};
	std::string path;
	std::vector<Fault> errors;
	std::vector<Notice> notices;
	std::vector<Gap> gaps; // Empty only if all of it was checked.
};

struct BuildAnswer {
	std::vector<Compiled> scripts; // Of each source, in their order.
	// None where no scene was checked, which is not that there is nothing wrong. A scene that
	// was checked is there without errors too.
	std::optional<std::vector<SceneReport>> scenes;
};

struct ScriptReport {
	wire::Severity severity = wire::Severity::Error;
	std::string code;
	std::optional<base::SourcePosition> at; // None where it is about the script as a whole.
	std::string excerpt; // The source at the place. Empty where that is not known.
	std::string text;
};

struct ExportRow {
	std::string name;
	uint32_t usage, hint;
	std::optional<uint32_t> kind;
	std::string class_name;
	std::optional<std::string> text;
	std::vector<std::pair<std::string, std::vector<std::pair<std::string, int64_t>>>> parts;
	std::vector<uint64_t> numbers;
	wire::View type;
	wire::ConstVal initial;
};

struct Numbered {
	wire::DeclId decl;
	std::vector<int64_t> cases;
};

struct ExportClass {
	wire::DeclId decl;
	std::string inner;
	std::optional<wire::ClassRef> parent;
	std::vector<wire::View> generic_bases;
	std::vector<ExportRow> properties;
};

struct CheckedScript {
	std::string path;
	std::vector<ScriptReport> reports;
	std::vector<Numbered> enums;
	std::vector<ExportClass> classes;
};

struct CheckAnswer {
	std::vector<CheckedScript> scripts;
	std::optional<std::vector<SceneReport>> scenes;
};

// A null world means the scan is incomplete.
wire::Bytes build_input(bool p_debug, const std::vector<Source> &p_sources, const World *p_world, const snapshot::EngineApiTable &p_engine);
std::string read_build(const wire::Bytes &p_answer, const std::vector<Source> &p_sources, BuildAnswer &r_answer);
std::string read_check(const wire::Bytes &p_answer, const std::vector<Source> &p_sources, CheckAnswer &r_answer);

// The worker answers from the snapshot without calling into the engine.
class BuildFacts {
public:
	// The name table and engine facts have to outlive it.
	BuildFacts(base::NameTable &p_names, const snapshot::Snapshot &p_snapshot, const engine::HostFacts &p_host);

	// Appends the answer. A question about a script class belongs to the project in Lean.
	bool answer(const wire::Question &p_question, wire::Bytes &r_bytes) const;

private:
	std::vector<wire::Global> global(wire::NameId p_name) const;

	base::NameTable &names_;
	const engine::HostFacts &host_;
	std::unordered_map<wire::NameId, std::vector<wire::Global>> outside_;
};

Ended run_project(PetrichorFront p_front, PetrichorFrontJob p_job, const BuildFacts &p_facts, const wire::Bytes &p_input, const StopFlag &p_stop, wire::Bytes &r_answer);

} // namespace petrichor::compiler::front
