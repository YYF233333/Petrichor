#pragma once

// A build of every script of a project (PETRICHOR_FRONT_BUILD of admit/front.h): the bytes
// of its input and answer, as lean/Front/Build/Wire.lean has them, and what it may ask.
//
// Lean reads the scripts itself, and numbers their files by their places in the input. So it
// gets no answer that rests on a script as C++ reads it, or that has the number of a file.

#include "compiler/front/wire.gen.h"

#include <cstdint>
#include <optional>
#include <string>
#include <vector>

namespace petrichor::compiler::front {

struct Source {
	std::string path; // The full `res://` path.
	std::string bytes; // Of the file, with the byte-order mark that it may begin with.
};

// What became of a script. One that is Done has an artifact, and any other has errors.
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
};

wire::Bytes build_input(bool p_debug, const std::vector<Source> &p_sources);
// Gives why the bytes are no answer about these sources, or nothing.
std::string read_build(const wire::Bytes &p_answer, const std::vector<Source> &p_sources, std::vector<Compiled> &r_scripts);

// Why a build gets no answer to the question, or nothing.
std::optional<std::string> refused_in_build(const wire::Question &p_question);
// The same of an answer to a fact. It takes out what Lean knows of the scripts itself.
std::optional<std::string> settle_for_build(const wire::Fact &p_fact, wire::Bytes &r_answer);

} // namespace petrichor::compiler::front
