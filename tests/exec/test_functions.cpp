#include "doctest.h"
#include "exec/domain.h"
#include "exec/function.h"
#include "fixtures.h"

#include <algorithm>
#include <map>
#include <string>
#include <vector>

// Values of function types (spec §8.2.1 第 3 点, §4.2.3). The programs load
// without admission: Lean's checker takes no request that names an entry yet.

namespace {

using namespace petrichor::exec;
using petrichor::exec::Slot;

std::vector<Slot> released; // The ObjectIDs, in order.

class FunctionRecords : public TypeRecords {
	void hold(TypeRecord &r_type) override {
		if (r_type.kind == ValueKind::FUNC) {
			r_type.copy = hold_function;
			r_type.drop = drop_function;
		} else {
			r_type.drop = [](const TypeRecord &, Slot *p_value) { released.push_back(p_value[0]); };
		}
	}
};

class FunctionHost : public Host {
	static inline const FunctionHost *current = nullptr;

public:
	static constexpr Slot ENDED = 7;
	FunctionRecords types;
	std::vector<std::string> asked;
	const Image *image = nullptr;
	std::map<Slot, std::string> classes{ { 3, "script.A" }, { 5, "script.B" } }; // Of the bindings that hold.

	FunctionHost() { current = this; }

	TypeRecords &records() override { return types; }

	ClassOf class_of() const override {
		return [](const BindingRef &p_reference) -> std::shared_ptr<const Class> {
			const auto found = current->classes.find(p_reference.binding);
			if (found == current->classes.end()) {
				return nullptr;
			}
			return { current->image->hold(), current->image->find_class(found->second) };
		};
	}

	Slot binding_ended() const override { return ENDED << 32 | NO_SITE; }

	bool bind_storage(const Image &p_image, uint32_t p_storage, const Types &, StorageFns &r_fns, std::string &) override {
		const auto callable = [](Thread &, void *, const Slot *p_key, Slot *r_out) {
			const BindingRef *receiver = receiver_of(p_key[0]);
			r_out[0] = !receiver || current->classes.count(receiver->binding);
			return true;
		};
		r_fns = { callable, callable, nullptr, nullptr };
		return p_image.str(p_image.program().storages[p_storage].name) == "rt.callable";
	}

	bool bind_request(const Image &p_image, uint32_t p_request, const Types &, RequestFn &, std::string &r_error) override {
		asked.push_back(p_image.request_text(p_request));
		r_error = "not the host's";
		return false;
	}
};

std::shared_ptr<const Image> load_functions(const char *p_path, Host &p_host, LoadError &r_error) {
	const petrichor::tests::Fixture *f = petrichor::tests::find_fixture(p_path);
	REQUIRE_MESSAGE(f, p_path);
	return load(f->artifact, f->size, p_host, false, r_error);
}

struct Program {
	FunctionHost host;
	std::shared_ptr<const Image> image;

	Program() {
		LoadError error;
		image = load_functions("exec/k/functions/values.k", host, error);
		REQUIRE_MESSAGE(bool(image), error.detail);
		host.image = image.get();
		released.clear();
	}

	std::vector<Slot> run(const char *p_entry, const std::vector<Slot> &p_args) {
		const Outcome out = run_sync(this_thread(), *image, uint32_t(image->find_entry(p_entry)), p_args.data());
		REQUIRE(out.status == Outcome::DONE);
		REQUIRE(out.exit == k::ExitKind::OK);
		return out.values;
	}
	Slot call(Slot p_function, Slot p_number) { return run("call", { 0, 0, p_function, p_number })[0]; }
	void drop(Slot p_function) { drop_function(TypeRecord(), &p_function); }
};

TEST_CASE("A closure enters its entry with what it captured, and lets go of that with its last hold") {
	Program p;
	// Two objects with a number between them.
	const std::vector<Slot> made = p.run("closure", { 0, 0, 80, 0, 7, 90, 0, 5 });
	REQUIRE(made.size() == 2);
	CHECK(made[1] == 12);
	CHECK(p.call(made[0], 1) == 1008);
	Slot copy;
	CHECK(hold_function(TypeRecord(), &made[0], &copy));
	CHECK(same_function(copy, made[0]));
	p.drop(made[0]);
	CHECK(released.empty());
	CHECK(p.call(copy, 2) == 1009);

	const Slot other = p.run("closure", { 0, 0, 80, 0, 7, 90, 0, 5 })[0];
	CHECK(!same_function(copy, other));
	p.drop(other);
	released.clear();
	p.drop(copy);
	std::sort(released.begin(), released.end());
	CHECK(released == std::vector<Slot>{ 80, 90 });
	CHECK(p.host.asked.empty());
}

TEST_CASE("A static method is one function each time it is taken") {
	Program p;
	const Slot a = p.run("static", {})[0], b = p.run("static", {})[0];
	CHECK(a != b);
	CHECK(same_function(a, b));
	CHECK(hash_function(a) == hash_function(b));
	CHECK(p.call(a, 21) == 1042);
	CHECK(!receiver_of(a));
	p.drop(a);
	p.drop(b);
}

TEST_CASE("A method is one function for each receiver, which it names and does not hold") {
	Program p;
	const Slot a = p.run("method", { 90, 3 })[0], b = p.run("method", { 90, 3 })[0];
	const Slot other = p.run("method", { 91, 3 })[0], rebound = p.run("method", { 90, 4 })[0], derived = p.run("method", { 92, 5 })[0];
	CHECK(same_function(a, b));
	CHECK(hash_function(a) == hash_function(b));
	CHECK(!same_function(a, other));
	CHECK(!same_function(a, rebound));
	REQUIRE(receiver_of(a));
	CHECK(receiver_of(a)->object_id == 90);
	// By the entry that the class of the receiver has in the slot, as long as the binding holds.
	CHECK(p.call(a, 5) == 1105);
	CHECK(p.call(derived, 5) == 1205);
	CHECK(p.call(rebound, 5) == Slot(-1));
	const auto by_host = [](Slot p_function) {
		const Slot args[] = { 0, 0, 6 };
		const Outcome out = run_function(this_thread(), p_function, args);
		REQUIRE(out.status == Outcome::DONE);
		return out.values;
	};
	CHECK(by_host(a) == std::vector<Slot>{ 106 });
	CHECK(by_host(derived) == std::vector<Slot>{ 206 });
	p.host.classes.erase(5);
	CHECK(p.call(derived, 5) == Slot(-1));
	for (Slot f : { a, b, other, rebound, derived }) {
		p.drop(f);
	}
	CHECK(released.empty());
}

// Another thread can end the binding between the check of a program and its call, which this one
// leaves out (spec §5.3.6 第 2 点, §8.2.3).
TEST_CASE("A call through a slot on an ended binding is an error, and lets go of what it takes") {
	FunctionHost host;
	LoadError error;
	const std::shared_ptr<const Image> image = load_functions("exec/k/functions/ended.k", host, error);
	REQUIRE_MESSAGE(bool(image), error.detail);
	host.image = image.get();
	const auto give = [&](Slot p_binding) {
		released.clear();
		const Slot args[] = { 0, 0, 90, p_binding, 70, 0, 80, 0, 5, 60, 0 };
		const Outcome out = run_sync(this_thread(), *image, uint32_t(image->find_entry("give")), args);
		REQUIRE(out.status == Outcome::DONE);
		CHECK(this_thread().depth == 0);
		return out;
	};
	CHECK(give(3).exit == k::ExitKind::OK);
	CHECK(released.empty()); // The entry has taken them.

	const Outcome ended = give(4);
	REQUIRE(ended.exit == k::ExitKind::FAULT);
	CHECK((ended.values[0] >> 32) == FunctionHost::ENDED);
	REQUIRE(ended.at.place);
	CHECK(ended.at.place->text == "give#func_1");
	// Both taken objects, and not 80, which is only lent.
	std::sort(released.begin(), released.end());
	CHECK(released == std::vector<Slot>{ 60, 70 });
}

// The first two are no programs that may run: Lean refuses the row of slot-form.k (sigma/impl), and
// the class of no-impl.k that leaves a slot open (sigma/dispatch). The executor looks for both
// itself, as what a class has in a slot can come from another file.
TEST_CASE("A program that calls what the executor cannot enter is refused by the row") {
	FunctionHost host;
	LoadError error;
	CHECK(!load_functions("exec/k/functions/slot-form.k", host, error));
	CHECK(error.kind == LoadError::MALFORMED);
	CHECK(error.detail == "impl script.A: script.A.self.plus = script.A.func.plus: it takes or gives other values than the slot");
	CHECK(!load_functions("exec/k/functions/no-impl.k", host, error));
	CHECK(error.kind == LoadError::MALFORMED);
	CHECK(error.detail == "script.A is not abstract, and has nothing in the slot script.A.self.plus");
	CHECK(!load_functions("exec/k/functions/left-out.k", host, error));
	INFO(error.detail);
	CHECK(error.kind == LoadError::UNSUPPORTED);
	CHECK(error.detail.find("func(int, int =) -> int, which has parameters that can be left out") != std::string::npos);
}

} // namespace
