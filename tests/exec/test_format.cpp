#include "doctest.h"
#include "exec/exec.h"
#include "exec/print.h"
#include "fixtures.h"

#include <algorithm>
#include <string>

// The artifact format (src/exec/format_gen.py): what Lean writes, C++ reads
// back to the program that Lean printed, and the admission it records.

namespace {

using namespace petrichor;
using namespace petrichor::exec;

// Binds every storage family and request to one that does nothing.
class NullHost : public Host {
public:
	bool bind_storage(const Image &, uint32_t, const Types &, StorageFns &r_fns, std::string &) override {
		r_fns = { [](Thread &, void *, const Slot *, Slot *) { return false; }, [](Thread &, void *, const Slot *, Slot *) { return false; }, [](Thread &, void *, const Slot *, const Slot *, Slot *) { return false; }, nullptr };
		return true;
	}
	bool bind_request(const Image &, uint32_t, const Types &, RequestFn &r_fn, std::string &) override {
		r_fn = { [](Thread &, void *, const Slot *, Slot *) { return 0u; }, nullptr };
		return true;
	}
};

TEST_CASE("Each test program that Lean encodes prints in C++ as Lean prints it") {
	size_t count;
	const tests::Fixture *all = tests::fixtures(count);
	REQUIRE(count > 0);
	for (size_t i = 0; i < count; i++) {
		INFO(all[i].path);
		k::Artifact artifact;
		std::string error;
		REQUIRE_MESSAGE(k::decode(all[i].artifact, all[i].size, artifact, error), error);
		CHECK(print(artifact) == all[i].text);
	}
}

TEST_CASE("An artifact records the admission of exactly the programs that the checker accepts") {
	size_t count;
	const tests::Fixture *all = tests::fixtures(count);
	int accepted = 0, rejected = 0, unlinked = 0;
	for (size_t i = 0; i < count; i++) {
		const std::string path = all[i].path;
		const bool accept = path.rfind("core-k/check/accept/", 0) == 0;
		if (!accept && path.rfind("core-k/check/reject/", 0) != 0) {
			continue;
		}
		INFO(path);
		NullHost host;
		LoadError error;
		const bool loaded = load(all[i].artifact, all[i].size, host, true, error) != nullptr;
		k::Artifact artifact;
		std::string why;
		REQUIRE_MESSAGE(k::decode(all[i].artifact, all[i].size, artifact, why), why);
		const std::vector<k::UnitRef> &units = artifact.program.units;
		if (accept && std::any_of(units.begin(), units.end(), [&](const k::UnitRef &u) { return artifact.str(u.name).rfind("res://", 0) == 0; })) {
			// What it takes from another script is not there where it is loaded by itself.
			CHECK_MESSAGE((!loaded && error.kind == LoadError::UNLINKED), error.detail);
			unlinked++;
		} else if (accept) {
			// Admission may be ahead of the executor, which then says what it does not take.
			CHECK_MESSAGE((loaded || error.kind == LoadError::UNSUPPORTED), error.detail);
			accepted++;
		} else {
			CHECK((!loaded && error.kind == LoadError::NOT_ADMITTED));
			rejected++;
		}
	}
	CHECK(accepted > 0);
	CHECK(rejected > 0);
	CHECK(unlinked > 0);
}

} // namespace
