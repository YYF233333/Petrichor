#include "fixtures.h"

namespace petrichor::tests {

namespace {
#include "exec/fixtures.gen.inc"
} // namespace

const Fixture *fixtures(size_t &r_count) {
	r_count = sizeof(FIXTURES) / sizeof(FIXTURES[0]);
	return FIXTURES;
}

const Fixture *find_fixture(const std::string &p_path) {
	for (const Fixture &f : FIXTURES) {
		if (p_path == f.path) {
			return &f;
		}
	}
	return nullptr;
}

const char *script_runs() {
	return RUNS;
}

const char *traced_runs() {
	return TRACED;
}

} // namespace petrichor::tests
