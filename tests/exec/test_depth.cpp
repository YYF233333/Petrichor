#include "doctest.h"
#include "exec/exec.h"
#include "fixtures.h"
#include "ops/ops.h"

#include <string>
#include <vector>

// spec §4.1.3 第 2 点: the call that would enter layer 1025 of one thread is
// the ProgramError CallDepth, at the call. The executor counts the layers of
// the entries with δ = 1; Core-K checks the count before each such call
// (tests/exec/k/step1/recurse.k).

namespace {

using namespace petrichor;
using namespace petrichor::exec;

// rt.depth reads the thread's count; a request that fails K gives K's row of
// ops::FAULTS.
class DepthHost : public Host {
public:
	bool bind_storage(const Image &p_image, uint32_t p_storage, const Types &, StorageFns &r_fns, std::string &r_error) override {
		const auto depth = [](Thread &p_thread, void *, const Slot *, Slot *r_out) { r_out[0] = Slot(p_thread.depth), r_out[1] = 1; };
		r_fns = { depth, depth, nullptr, nullptr };
		return p_image.str(p_image.program().storages[p_storage].name) == "rt.depth";
	}
	bool bind_request(const Image &p_image, uint32_t p_request, const Types &, RequestFn &r_fn, std::string &) override {
		const std::optional<k::Str> &fails = p_image.program().requests[p_request].fails;
		r_fn = { [](Thread &, void *p_kind, const Slot *, Slot *r_payload) {
					r_payload[0] = Slot(uintptr_t(p_kind));
					return 0u;
				},
			fails ? reinterpret_cast<void *>(uintptr_t(ops::find_fault(p_image.str(*fails)) - ops::FAULTS)) : nullptr };
		return bool(fails);
	}
};

TEST_CASE("A call into layer 1025 is a CallDepth error at the call") {
	const tests::Fixture *f = tests::find_fixture("exec/k/step1/recurse.k");
	REQUIRE(f);
	DepthHost host;
	LoadError error;
	const std::shared_ptr<const Image> image = load(f->artifact, f->size, host, false, error);
	REQUIRE_MESSAGE(bool(image), error.detail);
	const int32_t main = image->find_entry("script.Rec.host.main");
	REQUIRE(main >= 0);
	Thread &thread = this_thread();
	// main(n) enters rec n + 1 times; the deepest reads its depth. Its
	// parameters: sync(0), the object and its binding, n.
	const Slot deepest[] = { 0, 0, 1, 1, 1023 };
	Outcome out = run_sync(thread, *image, uint32_t(main), deepest);
	CHECK(out.exit == k::ExitKind::OK);
	CHECK(out.values == std::vector<Slot>{ 1024 });
	CHECK(thread.depth == 0);
	const Slot deeper[] = { 0, 0, 1, 1, 1024 };
	out = run_sync(thread, *image, uint32_t(main), deeper);
	CHECK(out.exit == k::ExitKind::FAULT);
	CHECK(out.values == std::vector<Slot>{ Slot(ops::find_fault("CallDepth") - ops::FAULTS) });
	CHECK(thread.depth == 0);
}

} // namespace
