#include "doctest.h"
#include "exec/domain.h"
#include "fixtures.h"

#include <memory>
#include <string>
#include <vector>

// Where an error is said to be (spec §4.1.3 第 1 点) that a step raises which no source writes, as in
// the entry that Lean puts between a slot and a function. In tests/exec/k/unplaced.k `above` calls
// `use`, which calls that entry by its slot, and it calls `make`. Only `above` and `use` have places.

namespace {

using namespace petrichor;
using namespace petrichor::exec;
using petrichor::exec::Slot;

// The request `trouble` fails as the test says. Every reference is one to an object of script.A.
class TroubleHost : public Host {
	static inline const TroubleHost *current = nullptr;

public:
	static constexpr Slot KIND = 3;
	const Image *image = nullptr;
	Raised at; // What the host says of the error, if it says something.
	std::vector<Raised> reports;

	TroubleHost() { current = this; }

	bool bind_storage(const Image &, uint32_t, const Types &, StorageFns &r_fns, std::string &) override {
		const auto live = [](Thread &, void *, const Slot *, Slot *r_out) { r_out[0] = 1; return true; };
		r_fns = { live, live, nullptr, nullptr };
		return true;
	}

	bool bind_request(const Image &, uint32_t, const Types &, RequestFn &r_fn, std::string &) override {
		const auto trouble = [](Thread &p_thread, void *, const Slot *, Slot *r_payload) -> uint32_t {
			const Raised &said = current->at;
			r_payload[0] = KIND << 32 | NO_SITE;
			if (said.place || !said.message.empty()) {
				r_payload[0] = p_thread.raise(r_payload[0], said);
			}
			return 0;
		};
		r_fn = { trouble, nullptr };
		return true;
	}

	ClassOf class_of() const override {
		return [](const BindingRef &) { return std::shared_ptr<const Class>(current->image->hold(), current->image->find_class("script.A")); };
	}

	void on_fault(const EntryInfo &, Slot, Raised &r_at) override { reports.push_back(r_at); }
};

TEST_CASE("An error without a place is at the nearest step on its way out that has one") {
	const tests::Fixture *f = tests::find_fixture("exec/k/unplaced.k");
	REQUIRE(f);
	TroubleHost host;
	LoadError error{};
	const std::shared_ptr<const Image> image = load(f->artifact, f->size, host, true, error);
	REQUIRE_MESSAGE(bool(image), error.detail);
	host.image = image.get();

	const auto fault = [&](const std::string &p_entry) {
		const EntryRef entry = image->find("script.A." + p_entry);
		REQUIRE(bool(entry));
		const Slot args[] = { 0, 0, 1, 1 };
		host.reports.clear();
		const Outcome out = run_sync(this_thread(), *entry.image, entry.entry, args);
		REQUIRE(out.status == Outcome::DONE);
		REQUIRE(out.exit == k::ExitKind::FAULT);
		CHECK((out.values[0] >> 32) == TroubleHost::KIND);
		CHECK(this_thread().depth == 0);
		REQUIRE(host.reports.size() == 1);
		CHECK(host.reports.front().place == out.at.place);
		CHECK(host.reports.front().message == out.at.message);
		return out.at;
	};
	const auto is_at = [&](const std::string &p_entry, const std::string &p_place, const std::string &p_message) {
		const Raised at = fault(p_entry);
		REQUIRE(at.place);
		CHECK(at.place->text == p_place);
		CHECK((at.image == image));
		CHECK(at.message == p_message);
	};
	SUBCASE("Nothing is said of it") {
		is_at("func.above", "use#func_7", "");
		is_at("func.here", "here#func_5", "");
		// No step on the way out has a place.
		CHECK(!fault("as.make").place);
	}
	SUBCASE("It has a message, which stays") {
		host.at.message = "why";
		is_at("func.above", "use#func_7", "why");
		is_at("func.here", "here#func_5", "why");
	}
	SUBCASE("It has a place, which stays") {
		const Place there{ image.get(), "there#func_1", 0 };
		host.at = { image, &there, "why" };
		is_at("func.above", "there#func_1", "why");
		is_at("func.here", "there#func_1", "why");
		host.at = {};
	}
}

} // namespace
