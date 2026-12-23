#include "doctest.h"
#include "exec/exec.h"
#include "fixtures.h"
#include "ops/ops.h"

#include <cmath>
#include <ios>
#include <map>
#include <string>

// The primitives on floats and ints (lean/Ops/Prims.lean) as the executor runs them.
// Lean's checker admits no program with a `prim` line yet, so these load
// without admission.

namespace {

using namespace petrichor;
using namespace petrichor::exec;

class NoHost : public Host {
public:
	bool bind_storage(const Image &, uint32_t, const Types &, StorageFns &, std::string &) override { return false; }
	bool bind_request(const Image &, uint32_t, const Types &, RequestFn &, std::string &) override { return false; }
};

std::shared_ptr<const Image> load_unadmitted(const char *p_path, LoadError &r_error) {
	const tests::Fixture *f = tests::find_fixture(p_path);
	REQUIRE_MESSAGE(f, p_path);
	NoHost host;
	return load(f->artifact, f->size, host, false, r_error);
}

struct Row {
	const char *prim;
	Slot args[3];
	Slot result;
};

const Row FLOAT_ROWS[] = {
#include "exec/float_rows.gen.inc"
};
const Row INT_ROWS[] = {
#include "exec/int_rows.gen.inc"
};

template <size_t N>
void run_rows(const char *p_program, const Row (&p_rows)[N]) {
	LoadError error;
	const std::shared_ptr<const Image> image = load_unadmitted(p_program, error);
	REQUIRE_MESSAGE(bool(image), error.detail);
	std::map<std::string, int> runs;
	for (const Row &row : p_rows) {
		INFO(row.prim << "(" << std::hex << row.args[0] << ", " << row.args[1] << ", " << row.args[2] << ")");
		const int32_t entry = image->find_entry(row.prim);
		REQUIRE(entry >= 0);
		const Outcome out = run_sync(this_thread(), *image, uint32_t(entry), row.args);
		REQUIRE(out.values.size() == 1);
		k::TyId inner = NO_TYPE;
		const bool real = image->kind(image->entry(uint32_t(entry)).contract->outputs[0], inner) == ValueKind::FLOAT;
		// Which bits a NaN has after an operation is the processor's choice.
		if (real && std::isnan(ops::float_of(row.result))) {
			CHECK(std::isnan(ops::float_of(out.values[0])));
		} else {
			CHECK(out.values[0] == row.result);
		}
		runs[row.prim]++;
	}
	CHECK(runs.size() == image->program().entries.size());
}

TEST_CASE("Each operation on floats gives what exact arithmetic says") {
	run_rows("exec/k/floats-ops.k", FLOAT_ROWS);
}

TEST_CASE("Each operation on ints gives what exact arithmetic says") {
	run_rows("exec/k/ints-ops.k", INT_ROWS);
}

TEST_CASE("A program whose primitive is not the run time's does not load") {
	LoadError error;
	CHECK(!load_unadmitted("exec/k/sigma/float-no-pre.k", error));
	CHECK(error.kind == LoadError::UNBOUND);
	CHECK(error.detail == "Σ: prim intOfFloat(float) -> int: the run time's line is prim intOfFloat(float) -> int pre floatFitsInt(#0) else FloatToInt");
	CHECK(!load_unadmitted("exec/k/sigma/float-unknown.k", error));
	CHECK(error.kind == LoadError::UNBOUND);
	CHECK(error.detail == "Σ: prim cubeFloat(float) -> float: the run time has no cubeFloat");
}

} // namespace
