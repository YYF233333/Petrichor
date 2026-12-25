#pragma once

// A build of every script of a project (PETRICHOR_FRONT_BUILD of admit/front.h): the bytes
// of its input and answer, as lean/Front/Build/Wire.lean has them, and what it may ask.
//
// Lean reads the scripts itself, and numbers their files by their places in the input. So it
// gets no answer that rests on a script as C++ reads it, or that has the number of a file.

#include "compiler/engine/host_facts.h"
#include "compiler/front/solver.h"
#include "compiler/front/wire.gen.h"

#include <cstdint>
#include <memory>
#include <string>
#include <unordered_map>
#include <vector>

namespace petrichor::compiler::front {

struct Source {
	std::string path; // The full `res://` path.
	std::string bytes; // Of the file, with the byte-order mark that it may begin with.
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
	enum class Status : uint32_t {
		Done,
		Invalid, // There is an error in the source.
		Unsupported, // The compiler does not support something in it yet.
	};
	std::string path;
	Status status = Status::Done;
	wire::Bytes artifact;
	wire::Bytes lines; // exec/lines.h. A release build can have none.
	std::vector<std::string> errors; // "path:line:column: message"
	std::vector<Notice> notices;
};

wire::Bytes build_input(bool p_debug, const std::vector<Source> &p_sources);
// Gives why the bytes are no answer about these sources, or nothing.
std::string read_build(const wire::Bytes &p_answer, const std::vector<Source> &p_sources, std::vector<Compiled> &r_scripts);

// What a build may ask, which Front.Build.Scripts.fact passes on: the numbers and texts of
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

// Makes the call. It ends as Failed where one side does not keep to the interface, which
// says nothing about a script.
Ended run_build(PetrichorFront p_front, const BuildFacts &p_facts, const wire::Bytes &p_input, const StopFlag &p_stop, wire::Bytes &r_answer);

} // namespace petrichor::compiler::front
