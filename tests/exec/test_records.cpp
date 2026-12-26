#include "doctest.h"
#include "exec/exec.h"
#include "fixtures.h"

#include <algorithm>
#include <map>
#include <string>

// The records of types, which a host's programs share, and the rows that take
// types. The programs load without admission: Lean's checker admits no `prim`
// line yet, and its semantics has no type().

namespace {

using namespace petrichor::exec;
using petrichor::exec::Slot;

bool count_up(const TypeRecord &, const Slot *, Slot *) {
	return true;
}
void let_go(const TypeRecord &, Slot *) {}

class CountingRecords : public TypeRecords {
public:
	using TypeRecords::TypeRecords;
	std::vector<std::string> held;
	void hold(TypeRecord &r_type) override {
		for (const Case &c : r_type.cases) {
			for (const Part &part : c.parts) {
				CHECK(part.type);
				CHECK((!part.type->holds || part.type->copy)); // Its parts are finished.
			}
		}
		r_type.copy = count_up;
		r_type.drop = let_go;
		held.push_back(r_type.text);
	}
};

// Copies the operands into the result, one after another.
struct Joined {
	std::vector<uint32_t> widths;
};

class RowHost : public Host {
public:
	explicit RowHost(SumLayout p_layout = SumLayout::COMPACT) :
			types(p_layout) {}

	CountingRecords types;
	std::vector<std::string> bound;
	std::vector<std::unique_ptr<Joined>> joined;
	Slot stored[8] = {};

	TypeRecords &records() override { return types; }

	void note(const Image &p_image, k::Str p_name, const Types &p_types) {
		std::string text = p_image.str(p_name);
		for (const TypeRecord *t : p_types) {
			text += " " + t->text + ":" + std::to_string(t->width);
		}
		bound.push_back(text);
	}

	bool bind_storage(const Image &p_image, uint32_t p_storage, const Types &p_types, StorageFns &r_fns, std::string &) override {
		note(p_image, p_image.program().storages[p_storage].name, p_types);
		const auto load = [](Thread &, void *p_width, const Slot *, Slot *r_out) { std::fill_n(r_out, uintptr_t(p_width) + 1, 0); };
		const auto swap = [](Thread &, void *p_width, const Slot *, const Slot *, Slot *r_out) { std::fill_n(r_out, uintptr_t(p_width) + 1, 0); };
		r_fns = { load, load, swap, reinterpret_cast<void *>(uintptr_t(p_types[0]->width)) };
		return true;
	}

	bool bind_request(const Image &p_image, uint32_t p_request, const Types &p_types, RequestFn &r_fn, std::string &) override {
		note(p_image, p_image.program().requests[p_request].name, p_types);
		const auto copy = [](Thread &, void *p_type, const Slot *p_args, Slot *r_payload) -> uint32_t {
			if (const TypeRecord *t = static_cast<const TypeRecord *>(p_type)) {
				std::copy_n(p_args, t->width, r_payload);
			}
			return 0;
		};
		r_fn = { copy, p_types.empty() ? nullptr : const_cast<TypeRecord *>(p_types[0]) };
		return true;
	}

	bool bind_prim(const Image &p_image, uint32_t p_prim, const Types &p_types, PrimFn &r_fn, std::string &r_error) override {
		const k::PrimDecl &q = p_image.program().prims[p_prim];
		const std::string name = p_image.str(q.name);
		if (name == "pair.of") {
			joined.push_back(std::make_unique<Joined>());
			for (k::TyId t : q.params) {
				joined.back()->widths.push_back(p_image.width(t));
			}
			const auto of = [](void *p_context, const void *const *p_args, void *r_result) {
				Slot *out = static_cast<Slot *>(r_result);
				for (uint32_t w : static_cast<Joined *>(p_context)->widths) {
					out = std::copy_n(static_cast<const Slot *>(*p_args++), w, out);
				}
			};
			r_fn = { of, joined.back().get() };
		} else if (name == "same") {
			const auto same = [](void *p_type, const void *const *p_args, void *r_result) {
				const Slot *a = static_cast<const Slot *>(p_args[0]);
				*static_cast<Slot *>(r_result) = std::equal(a, a + static_cast<const TypeRecord *>(p_type)->width, static_cast<const Slot *>(p_args[1]));
			};
			r_fn = { same, const_cast<TypeRecord *>(p_types[0]) };
		} else {
			return Host::bind_prim(p_image, p_prim, p_types, r_fn, r_error);
		}
		note(p_image, q.name, p_types);
		return true;
	}
};

std::shared_ptr<const Image> load_rows(const char *p_path, Host &p_host) {
	const petrichor::tests::Fixture *f = petrichor::tests::find_fixture(p_path);
	REQUIRE_MESSAGE(f, p_path);
	LoadError error;
	const std::shared_ptr<const Image> image = load(f->artifact, f->size, p_host, false, error);
	REQUIRE_MESSAGE(bool(image), error.detail);
	return image;
}

std::map<std::string, const TypeRecord *> by_text(const Image &p_image) {
	std::map<std::string, const TypeRecord *> out;
	for (k::TyId t = 0; t < p_image.program().types.size(); t++) {
		if (p_image.program().types[t].kind() != k::TyNode::BORROW && p_image.record(t).width != NO_FORM) {
			out[p_image.type_text(t)] = &p_image.record(t);
		}
	}
	return out;
}

TEST_CASE("A type has one record in all programs of a host, and another once its layout changes") {
	RowHost host;
	const std::shared_ptr<const Image> first = load_rows("exec/k/records/first.k", host);
	const size_t held = host.types.held.size();
	const std::shared_ptr<const Image> again = load_rows("exec/k/records/first.k", host);
	auto a = by_text(*first), b = by_text(*again);
	CHECK(a == b);
	CHECK(host.types.held.size() == held); // Asked once for each record.

	// Item has a field more there, and so Pair has another width.
	const std::shared_ptr<const Image> reloaded = load_rows("exec/k/records/reloaded.k", host);
	auto c = by_text(*reloaded);
	for (const char *changed : { "Item", "Pair", "Type[Pair]" }) {
		INFO(changed);
		CHECK(a.at(changed) != c.at(changed));
		CHECK(a.at(changed)->text == c.at(changed)->text);
	}
	CHECK(a.at("Item")->width == 1);
	CHECK(c.at("Item")->width == 2);
	CHECK(a.at("Pair")->width == 3);
	CHECK(c.at("Pair")->width == 4);
	CHECK(c.at("Type[Pair]")->args[0] == c.at("Pair"));
	for (const char *same : { "int", "Node", "RefCounted", "Kept", "Tree", "Task[Tree]", "Type[int]" }) {
		INFO(same);
		CHECK(a.at(same) == c.at(same));
	}

	RowHost other;
	CHECK(by_text(*load_rows("exec/k/records/first.k", other)).at("int") != a.at("int"));
}

TEST_CASE("A record says where the parts are, which types it leads to and what carries a holding") {
	RowHost host;
	const std::shared_ptr<const Image> image = load_rows("exec/k/records/first.k", host);
	auto r = by_text(*image);
	const TypeRecord &pair = *r.at("Pair");
	CHECK(pair.kind == ValueKind::TUPLE);
	CHECK(pair.name == "Pair");
	REQUIRE(pair.cases.size() == 1);
	CHECK(pair.cases[0].parts[1].name == "right");
	CHECK(pair.cases[0].parts[1].type == r.at("Node"));
	CHECK(pair.cases[0].parts[1].offset == 1);
	CHECK(!pair.holds);
	CHECK(!pair.copy);
	// No uses the unused null id of Yes(RefCounted, n: int).
	const TypeRecord &kept = *r.at("Kept");
	CHECK(kept.tag == 0);
	CHECK(kept.width == 3);
	CHECK(kept.holds);
	CHECK(kept.copy == count_up);
	CHECK(kept.drop == let_go);
	// A tree leads back to itself through its task.
	const TypeRecord &tree = *r.at("Tree");
	CHECK(tree.cases[0].parts[0].type == r.at("Task[Tree]"));
	CHECK(r.at("Task[Tree]")->args[0] == &tree);
	CHECK(r.at("Task[Tree]")->name == "Task");
	CHECK(tree.holds);
	CHECK(!r.at("Node")->holds);
	CHECK(r.at("RefCounted")->holds);
	std::vector<std::string> held = host.types.held;
	std::sort(held.begin(), held.end());
	// The bodies that Kept and Tree are declared with are types of the program too.
	std::string all;
	for (const std::string &text : held) {
		all += text + "; ";
	}
	CHECK(all == "(kid: Task[Tree], n: int); Kept; RefCounted; Task[Tree]; Tree; { No(), Yes(RefCounted, n: int) }; ");
}

TEST_CASE("Rows that take types and wide primitives reach the host's functions") {
	bool compact = true;
	SUBCASE("Explicit tag") {
		compact = false;
	}
	SUBCASE("Embedded discriminator") {}
	RowHost host(compact ? SumLayout::COMPACT : SumLayout::TAGGED);
	const std::shared_ptr<const Image> image = load_rows("exec/k/records/first.k", host);
	std::vector<std::string> bound = host.bound;
	std::sort(bound.begin(), bound.end());
	CHECK(bound == std::vector<std::string>{ "cell Pair:3", "cell int:1", "pair.of", "same Pair:3", "take", compact ? "value.copy Kept:3" : "value.copy Kept:4", "value.copy Pair:3" });
	const auto run = [&](const char *p_entry, const std::vector<Slot> &p_args) {
		const Outcome out = run_sync(this_thread(), *image, uint32_t(image->find_entry(p_entry)), p_args.data());
		CHECK(out.status == Outcome::DONE);
		return out.values;
	};
	CHECK(run("f", { 70, 0, 5 }) == std::vector<Slot>{ 1, 5, 70, 0 });
	std::vector<Slot> kept{ 80, 0, 6 };
	if (!compact) {
		kept.push_back(1);
	}
	auto input = kept;
	input.insert(input.end(), { 90, 7 });
	CHECK(run("keep", input) == kept);
	auto r = by_text(*image);
	CHECK(run("kinds", {}) == std::vector<Slot>{ Slot(uintptr_t(r.at("Pair"))), Slot(uintptr_t(r.at("int"))) });
}

} // namespace
