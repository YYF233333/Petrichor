#pragma once

// What was asked and answered about a project (lean/Front/Transcript.lean).
//
// `front-test <folder>` writes one for each project in tests/front/projects, with
// answers worked out by hand. A test reads the project itself from its files, asks
// its own code the same questions and compares the bytes. For the numbers to agree it
// first gives names, files and declarations theirs, by `number`.
//
// The other way round, a test writes what C++ answers about a project, and
// `front-check <folder>` holds that to lean/Front/Facts.lean.

#include "compiler/base/decl_id.h"
#include "compiler/front/wire.gen.h"

#include <filesystem>
#include <optional>
#include <string>
#include <utility>
#include <vector>

namespace petrichor::tests {

namespace wire = compiler::front::wire;

struct Answered {
	wire::Question question;
	wire::Bytes answer;
};

// A call that works out an item, on the answers to all that it waits for.
struct ItemCall {
	wire::Item item;
	std::vector<Answered> asked;
	// The first item that it asks for next, where that one waits for this one in
	// turn. A call without it runs to its end.
	std::optional<wire::Item> waits;
};

struct Transcript {
	std::vector<std::pair<uint32_t, std::string>> names;
	// By their res:// path. The prelude has the empty one.
	std::vector<std::pair<uint32_t, std::string>> files;
	// The declarations of each file, each one before those in it, in the order of
	// the source.
	std::vector<std::pair<uint32_t, std::vector<wire::DeclId>>> decls;
	// What each item is, worked out by its call or put in its place on a cycle.
	std::vector<Answered> items;
	std::vector<ItemCall> calls;
	// Every item waits for the next one, and the last for the first.
	std::vector<std::vector<wire::Item>> cycles;
	// All the facts of the project.
	std::vector<Answered> facts;

	// Begins with a hash of the language's words, since the numbers rest on their list.
	wire::Bytes encode() const;
	// The answer to the question among `facts`, null if it is not there.
	const wire::Bytes *fact(const wire::Fact &p_fact) const;
};

bool decode(const wire::Bytes &p_bytes, Transcript &r_transcript);

wire::Bytes file_bytes(const std::filesystem::path &p_path);

// The folder of the samples' transcripts, from PETRICHOR_FRONT_SAMPLES. Without
// it a test that needs one says so and passes.
std::optional<std::filesystem::path> samples_folder();
std::optional<Transcript> sample(const std::string &p_project);

// Gives the names, files and declaration paths of a transcript their numbers in new
// tables. False if they get others, which is a mistake in the transcript.
bool number(const Transcript &p_transcript, compiler::base::ProjectTables &r_tables);

} // namespace petrichor::tests
