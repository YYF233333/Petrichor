#pragma once

#include "exec/exec.h"

#include <cstdint>
#include <random>
#include <string>
#include <vector>

// A host that answers a run from a script, as lean/MainE.lean and lean/Main.lean
// run Lean's semantics of Core-K: the n-th ask or park takes the n-th answer,
// each answer may leave another store, and the run's events and exit come out
// as those programs show them. Tests compare it with Lean's results; the
// editor build runs the same cases inside Godot. tests/exec/runs.txt tells the
// format of a case.

namespace petrichor::exec {

struct ScriptCase {
	std::string program; // Its path under tests/.
	std::string entry;
	std::vector<std::string> args;
	std::vector<std::string> store;
	std::vector<std::string> answers;
	std::string expect;
	bool events; // `expect` has the events before " => "; else it is the exit alone.
	int line;
};

bool parse_cases(const std::string &p_text, std::vector<ScriptCase> &r_cases, std::string &r_error);

// Runs a case on an artifact; gives what the case expects to see, or a line
// that says why it could not run.
std::string run_case(const ScriptCase &p_case, const uint8_t *p_artifact, size_t p_size);

// Runs each entry of the artifact, named `p_program`, with random arguments
// and answers. Gives the runs as cases that expect what came out.
std::string random_cases(const std::string &p_program, const uint8_t *p_artifact, size_t p_size, std::mt19937_64 &r_random, std::string &r_error);

} // namespace petrichor::exec
