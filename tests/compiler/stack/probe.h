#pragma once

// Stack budget tests (rewrite plan B0, B4b, B6b): whether a compile finishes
// on a thread with a given stack. An overflow ends the process, which doctest
// cannot catch, so the compile runs in a child: this program again, filtered
// to its one worker test case, which runs the workload named in its
// environment on base::run_on_stack() and writes a marker file once it
// finishes. The parent asserts on what the child left, so a budget test
// fails at its check, not by a crash, and the rest of the suite runs on.

#include <cstddef>
#include <cstdint>
#include <string>
#include <vector>

namespace petrichor::tests::stack {

// The test case that runs in the child. It does nothing unless
// PETRICHOR_STACK_PROBE names a workload, so the suite runs it as an empty
// case; then PETRICHOR_STACK_PROBE_BYTES gives the stack size and
// PETRICHOR_STACK_PROBE_MARKER the marker's path. Three variables rather
// than one joined value, as a Windows path holds a colon. Before it starts
// the compile it prints "stack probe ran <workload> <bytes>" and flushes, so
// that a crash cannot lose the line from a buffer; once the
// compile ends it writes the marker: each error compile_workload() gave, one
// per line, and nothing for none.
inline constexpr const char *WORKER_TEST_CASE = "stack probe worker";

struct ProbeResult {
	enum class Outcome : uint8_t {
		Finished, // the marker is there: the compile ended on that stack
		Died, // the worker ran and left no marker, as an overflow ends a process
		NotRun, // the child could not be started, or its log has no "stack probe ran" line
	};
	Outcome outcome = Outcome::NotRun;
	int64_t exit_code = 0; // the child's, or the signal as a negative number on POSIX
	std::string log; // the path of the child's output, below build/stack-probes/
	std::vector<std::string> errors; // the marker's lines when Finished
};

// Runs `p_workload` (workloads.h) in a child on a thread of `p_stack_bytes`.
// The child's environment is this process's plus the three variables; this
// process's own environment is not changed. The child starts with this
// program's path and `--test-case=<WORKER_TEST_CASE>`, through the
// platform's process API (CreateProcessW, posix_spawn), not a shell. Paths go
// below the working directory's build/, which is the checkout's root when the
// tests run.
ProbeResult run_probe(const std::string &p_workload, size_t p_stack_bytes);

// The smallest stack, to `p_step` bytes, on which the workload finishes,
// between `p_low` and `p_high` (each probe is a child); 0 when it does not
// finish on `p_high`. For measurement D of the rewrite plan (each
// pipeline's stack per level of nesting), not for CI.
size_t required_stack(const std::string &p_workload, size_t p_low, size_t p_high, size_t p_step);

// This program's executable: GetModuleFileNameW, /proc/self/exe, or
// _NSGetExecutablePath. "" when it cannot be found.
std::string self_path();

} // namespace petrichor::tests::stack
