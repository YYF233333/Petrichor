#pragma once

#include <cstddef>
#include <cstdint>
#include <string>

namespace petrichor::tests {

// A Core-K program of the tests (tests/core-k, tests/exec/k) as k-artifact
// wrote it: its artifact, and the canonical text that Lean prints of it.
struct Fixture {
	const char *path; // Under tests/.
	const uint8_t *artifact;
	size_t size;
	const char *text;
};

const Fixture *fixtures(size_t &r_count);
const Fixture *find_fixture(const std::string &p_path);
// tests/exec/runs.txt.
const char *script_runs();
// What `corek-trace --print` gives for it: a line per case, in order, the
// case's result on Lean's semantics in the form of its expect or exit line.
const char *traced_runs();

} // namespace petrichor::tests
