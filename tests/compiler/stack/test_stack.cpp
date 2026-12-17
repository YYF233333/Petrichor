#include "compiler/base/stack.h"
#include "doctest.h"
#include "helpers.h"
#include "stack/probe.h"
#include "stack/workloads.h"

#include <fstream>
#include <sstream>
#include <string>
#include <vector>

using namespace petrichor;
using namespace petrichor::tests;
using namespace petrichor::tests::stack;

// The stack budget of the rewrite plan's B0 and spec §2.7's two known
// limitations, each a compile in a child (probe.h). On the old compiler these
// overflow on some platforms, which only a run on each shows, so they may
// fail until the facade moves to the new pipeline, whose batch drops
// may_fail. Skipped under the sanitizers, whose frames are several times
// larger: B1 too checks its budget in plain builds only (compiler/base/stack.h).

namespace {

#ifdef ASAN_ENABLED
constexpr bool SANITIZED = true;
#else
constexpr bool SANITIZED = false;
#endif

constexpr size_t MIB = 1024 * 1024;
// Far more than any workload takes, so that the control shows the workloads
// compile as written whatever their stack.
constexpr size_t CONTROL_BYTES = 64 * MIB;

// As tests/compiler/test_nesting.cpp has it.
const std::string NESTING_ERROR = "Code nested more than 256 levels deep would overflow the compiler's stack; split it up, as into variables or functions.";

// How a probe ended, with the end of the child's output when it did not
// finish: CI keeps no build/stack-probes/.
std::string outcome(const ProbeResult &p_result) {
	if (p_result.outcome == ProbeResult::Outcome::Finished) {
		return "finished";
	}
	std::ifstream file(p_result.log, std::ios::binary);
	std::stringstream text;
	text << file.rdbuf();
	const std::string log = text.str();
	const size_t shown = 800;
	return std::string(p_result.outcome == ProbeResult::Outcome::Died ? "died" : "did not run") + ", exit code " + std::to_string(p_result.exit_code) + ", " + p_result.log + " ends:\n" + (log.size() > shown ? log.substr(log.size() - shown) : log);
}

// An error's message without its "line:column: ", which an error in another
// file keeps behind its path.
std::string message_of(const std::string &p_error) {
	const size_t end = p_error.find(": ");
	const std::string position = p_error.substr(0, end);
	return end != std::string::npos && !position.empty() && position.find_first_not_of("0123456789:") == std::string::npos ? p_error.substr(end + 2) : p_error;
}

void check_finishes(const std::string &p_workload, size_t p_bytes) {
	INFO(p_workload, " on ", p_bytes, " bytes of stack");
	const ProbeResult result = run_probe(p_workload, p_bytes);
	CHECK(outcome(result) == "finished");
	CHECK(joined(result.errors) == "");
}

} // namespace

// The workloads compile without errors, and those one level deeper get spec
// §2.7's error alone: the body and the declarations sit at the limit.
TEST_CASE("stack: each workload compiles on 64 MiB, and one level more is the nesting error" * doctest::skip(SANITIZED)) {
	for (const Workload &workload : workloads()) {
		INFO(workload.name);
		const ProbeResult result = run_probe(workload.name, CONTROL_BYTES);
		CHECK(outcome(result) == "finished");
		std::vector<std::string> messages;
		for (const std::string &error : result.errors) {
			messages.push_back(message_of(error));
		}
		CHECK(joined(messages) == (workload.past_limit ? NESTING_ERROR + "\n" : ""));
	}
}

// Rewrite plan B0: a function body at the limit whose innermost operand reads
// a constant of another file at the limit, on the stack of B1's tests.
TEST_CASE("stack: a body nested to the limit that reads a constant nested to the limit compiles on 512 KiB" * doctest::may_fail() * doctest::skip(SANITIZED)) {
	check_finishes("body-256+initializer-256", compiler::base::TEST_STACK_BYTES);
}

// Spec §2.7, the first known limitation: without the cache of script
// documentation the editor compiles declarations on threads of 1 MiB on macOS.
TEST_CASE("stack: declarations nested to the limit compile on 1 MiB" * doctest::may_fail() * doctest::skip(SANITIZED)) {
	check_finishes("declarations-256", 1 * MIB);
}

// Spec §2.7, the second known limitation: a file checks the declarations it
// uses on its own stack. 8 MiB is the main thread's; 1 MiB is B6b's criterion.
TEST_CASE("stack: six files each nested 250 levels around the next one's constant compile on 8 MiB and on 1 MiB" * doctest::may_fail() * doctest::skip(SANITIZED)) {
	check_finishes("chain-6x250", 8 * MIB);
	check_finishes("chain-6x250", 1 * MIB);
}

// Rewrite plan B3 and B6b: a constant whose type and value nest 400 deep
// through 400 files, though no file nests more than a few levels.
TEST_CASE("stack: a constant through 400 files compiles on 512 KiB and on 1 MiB" * doctest::may_fail() * doctest::skip(SANITIZED)) {
	check_finishes("chain-400", compiler::base::TEST_STACK_BYTES);
	check_finishes("chain-400", 1 * MIB);
}

// Measurement D of the rewrite plan: run with
// --test-case="stack: measure" --no-skip.
TEST_CASE("stack: measure" * doctest::skip()) {
	constexpr size_t step = 64 * 1024;
	for (const Workload &workload : workloads()) {
		const size_t bytes = required_stack(workload.name, step, CONTROL_BYTES, step);
		CHECK_MESSAGE(bytes > 0, workload.name, " does not finish on 64 MiB");
		MESSAGE(workload.name, " needs ", bytes, " bytes of stack");
	}
}
