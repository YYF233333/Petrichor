#include "doctest.h"
#include "exec/script.h"
#include "fixtures.h"

#include <string>
#include <vector>

// The executor against Lean's semantics of Core-K: the cases of
// tests/exec/runs.txt, whose expectations the Lean tests check.

namespace {

using namespace petrichor;

std::string trimmed(const std::string &p_text) {
	const size_t start = p_text.find_first_not_of(' ');
	return start == std::string::npos ? std::string() : p_text.substr(start);
}

TEST_CASE("Runs under a scripted host have the events and exits of Lean's semantics") {
	std::vector<exec::ScriptCase> cases;
	std::string error;
	REQUIRE_MESSAGE(exec::parse_cases(tests::script_runs(), cases, error), error);
	REQUIRE(!cases.empty());
	for (const exec::ScriptCase &c : cases) {
		INFO("tests/exec/runs.txt:" << c.line << ": " << c.program << " " << c.entry);
		const tests::Fixture *f = tests::find_fixture(c.program);
		REQUIRE(f);
		CHECK(trimmed(exec::run_case(c, f->artifact, f->size)) == trimmed(c.expect));
	}
}

} // namespace
