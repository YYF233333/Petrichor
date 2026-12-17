#pragma once

// Generated projects for the stack budget tests: each nests as deep as spec
// §2.7 allows, or chains files as the spec's known limitations describe, and
// compiles clean; two controls nest one level deeper and must get the §2.7
// error. The sources are data, so the pipeline under test changes only
// compile_workload().

#include <cstdint>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace petrichor::tests::stack {

struct Workload {
	enum class Mode : uint8_t {
		Program, // a full compile (CheckMode::Program)
		Declarations, // the declarations only, as the editor compiles a script for its documentation (CheckMode::Declarations)
	};
	std::string name;
	std::vector<std::pair<std::string, std::string>> files; // res:// path and source, with class_name where another file names it
	std::string compile; // the path compiled; the others are its project
	Mode mode = Mode::Program;
	// Nests one level past spec §2.7's limit, so the compile must report the
	// nesting error once and nothing else: the control that the workload of
	// the same shape sits exactly at the limit.
	bool past_limit = false;
};

// The workloads, by name:
// - "body-256+initializer-256": a function body nested 256 levels in calls
//   whose innermost operand reads a constant of another file whose
//   initializer nests 256 levels too (rewrite plan B0's budget: 512 KiB).
// - "declarations-256": a constant's initializer nested 256 levels in calls,
//   compiled for declarations only (spec §2.7's first known limitation: the
//   editor's 1 MiB threads on macOS).
// - "chain-6x250": six files, each a constant nested 250 levels in calls
//   around the next file's constant (spec §2.7's second known limitation).
// - "chain-400": 401 files t0..t400, `class_name T<i>` each, where t0 has
//   `pub const V = 1` and t<i> `pub const V = [T<i-1>.V]`, so T400.V is an
//   Array nested 400 deep in type and value (rewrite plan B3 and B6b:
//   review E3 of the rewrite's design); t400 is compiled.
// - "body-257+initializer-256" and "declarations-257": the first two with
//   their deepest construct one call deeper (past_limit).
// The deepest construct is the one that takes most stack per level in the
// old compiler on MSVC: a nested call (design notes, §2.7, 6.4 KB a level).
// Levels count as tests/compiler/test_nesting.cpp counts them: in a body a
// statement is at level 1 and its expression at 2; a class's member is at 0
// and its value at 1.
const std::vector<Workload> &workloads();
const Workload *find_workload(std::string_view p_name);

// Compiles the workload on the pipeline under test, on the calling thread,
// and gives each error as "line:column: message", prefixed with "<path>: "
// for one in a file other than the one compiled. stack_old.cpp implements it
// on the old compiler; the batch that moves the facade gives it one on the
// new pipeline.
std::vector<std::string> compile_workload(const Workload &p_workload);

} // namespace petrichor::tests::stack
