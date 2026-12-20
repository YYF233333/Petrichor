#include "doctest.h"
#include "exec/script.h"
#include "fixtures.h"

#include <cstring>
#include <string>
#include <vector>

// The executor against Lean's semantics of Core-K: the cases of
// tests/exec/runs.txt, each against its result that corek-trace computes
// (lean/Problems/P90.lean). The result that runs.txt states must be the same.

namespace {

using namespace petrichor;

// As corek-trace compares: without white space at either end.
std::string trimmed(const std::string &p_text) {
	const size_t start = p_text.find_first_not_of(" \t\r\n");
	return start == std::string::npos ? std::string() : p_text.substr(start, p_text.find_last_not_of(" \t\r\n") - start + 1);
}

TEST_CASE("Runs under a scripted host have the events and exits of Lean's semantics") {
	std::vector<exec::ScriptCase> cases;
	std::string error;
	REQUIRE_MESSAGE(exec::parse_cases(tests::script_runs(), cases, error), error);
	REQUIRE(!cases.empty());
	std::vector<std::string> traced;
	for (const char *line = tests::traced_runs(); *line;) {
		const char *end = std::strchr(line, '\n');
		traced.emplace_back(line, end ? end : line + std::strlen(line));
		line = end ? end + 1 : line + std::strlen(line);
	}
	REQUIRE(traced.size() == cases.size());
	for (size_t i = 0; i < cases.size(); i++) {
		const exec::ScriptCase &c = cases[i];
		INFO("tests/exec/runs.txt:" << c.line << ": " << c.program << " " << c.entry);
		const tests::Fixture *f = tests::find_fixture(c.program);
		REQUIRE(f);
		CHECK(trimmed(exec::run_case(c, f->artifact, f->size)) == trimmed(traced[i]));
		CHECK_MESSAGE(trimmed(c.expect) == trimmed(traced[i]), "runs.txt states another result than Lean's");
	}
}

// Admission rules out a stop that reaches a call without a stop arm and a
// park in sync(i) (spec §8.2.3 第 5 点). A program that no checker admitted
// may do either; its run then ends stuck, as Lean's semantics does
// (CoreK.Stuck.noArm), rather than going on in another state.
TEST_CASE("A stop without a stop arm or a park in sync(i) leaves the run stuck") {
	const char *runs = "case core-k/check/reject/sigma.ctx.nested.k main Full(run0) reason0\nexit stuck\n\n"
					   "case core-k/check/reject/sigma.ctx.nested.k main Full(sync0) reason0\nexit ok() gives []\n\n"
					   "case exec/k/stuck/sync-park.k f ticket3\nexit stuck\n";
	std::vector<exec::ScriptCase> cases;
	std::string error;
	REQUIRE_MESSAGE(exec::parse_cases(runs, cases, error), error);
	REQUIRE(cases.size() == 3);
	for (const exec::ScriptCase &c : cases) {
		INFO(c.program << " " << c.entry << " " << c.args[0]);
		const tests::Fixture *f = tests::find_fixture(c.program);
		REQUIRE(f);
		CHECK(exec::run_case(c, f->artifact, f->size) == c.expect);
	}
	CHECK(exec::this_thread().depth == 0);
}

} // namespace
