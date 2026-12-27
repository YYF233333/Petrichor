#pragma once

// A build of every script of a project, and the check of it that makes no program
// (PETRICHOR_FRONT_BUILD and PETRICHOR_FRONT_CHECK of admit/front.h): the bytes of the input
// and the answers, as lean/Front/ProgramWire.lean has them, and what the calls may ask.
//
// Lean reads the scripts itself, and numbers their files by their places in the input. So it
// gets no answer that rests on a script as C++ reads it, or that has the number of a file.

#include "admit/front.h"
#include "compiler/base/source.h"
#include "compiler/engine/host_facts.h"
#include "compiler/front/ended.h"
#include "compiler/front/wire.gen.h"
#include "compiler/scene/scene_model.h"
#include "compiler/snapshot/engine_api.h"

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
	std::string code; // Of a warning or a hint its name in @warning_ignore.
	std::optional<base::SourcePosition> at; // None where it is about the script as a whole.
	std::string excerpt; // The source at the place. Empty where that is not known.
	std::string text; // Without the place.
};

struct CheckedScript {
	std::string path;
	std::vector<ScriptReport> reports; // In the order of the text, and those without a place last.
};

struct CheckAnswer {
	std::vector<CheckedScript> scripts; // Of each source, in their order.
	std::optional<std::vector<SceneReport>> scenes; // As in a BuildAnswer.
};

// For both calls. `p_world` is null where nobody has read the rest of the project. That says
// nothing about what is there. The engine tells which class it makes for a name in a scene.
wire::Bytes build_input(bool p_debug, const std::vector<Source> &p_sources, const World *p_world, const snapshot::EngineApiTable &p_engine);
// Each gives why the bytes are no answer about these sources, or nothing.
std::string read_build(const wire::Bytes &p_answer, const std::vector<Source> &p_sources, BuildAnswer &r_answer);
std::string read_check(const wire::Bytes &p_answer, const std::vector<Source> &p_sources, CheckAnswer &r_answer);

// What both calls may ask, which Front.Check.Program.Scripts.fact passes on: the numbers and texts of
// names, what the engine declares, and which names the project has outside every class beside
// its scripts. All of it is there before the build begins, so an answer depends on the
// question alone, and none waits for the engine.
class BuildFacts {
public:
	// The tables have to outlive it.
	BuildFacts(base::ProjectTables &p_tables, const snapshot::Snapshot &p_snapshot, std::shared_ptr<const engine::HostFacts> p_host);

	// Appends the answer. False for a question that Lean answers itself in a build.
	bool answer(const wire::Question &p_question, wire::Bytes &r_bytes) const;

private:
	std::vector<wire::Global> global(wire::NameId p_name) const;

	base::ProjectTables &tables_;
	std::shared_ptr<const engine::HostFacts> host_;
	std::unordered_map<wire::NameId, std::vector<wire::Global>> outside_;
};

// Makes one of the two calls. It ends as Failed where one side does not keep to the
// interface, which says nothing about a script.
Ended run_project(PetrichorFront p_front, PetrichorFrontJob p_job, const BuildFacts &p_facts, const wire::Bytes &p_input, const StopFlag &p_stop, wire::Bytes &r_answer);

} // namespace petrichor::compiler::front
