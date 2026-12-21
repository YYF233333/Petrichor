#include "doctest.h"
#include "exec/sigma.h"
#include "fixtures.h"
#include "ops/ops.h"

#include <map>
#include <string>

// The load check that a program's Σ is the run time's (exec::check_sigma),
// with the engine facts of Godot 4.8 that the programs below read.

namespace {

using namespace petrichor;
using namespace petrichor::exec;

class Facts : public EngineFacts {
public:
	std::vector<std::string> method_lines(std::string_view p_name) const override {
		const ops::EngineType node{ "Node", true }, tree{ "SceneTree", true }, object{ "Object", true }, integer{ "int", false }, boolean{ "bool", false };
		const std::map<std::string, std::pair<std::vector<ops::EngineType>, std::optional<ops::EngineType>>> methods = {
			{ "Node.get_tree", { { node }, tree } },
			{ "Node.is_inside_tree", { { node }, boolean } },
			{ "Node.queue_free", { { node }, std::nullopt } },
			{ "SceneTree.get_frame", { { tree }, integer } },
			{ "Object.notification", { { object, integer, boolean }, std::nullopt } },
		};
		const auto found = methods.find(std::string(p_name));
		if (found == methods.end()) {
			return {};
		}
		const auto &[operands, result] = found->second;
		std::vector<std::string> lines{ ops::engine_sigma_line(p_name, operands, result, false) };
		if (result && result->object) {
			lines.push_back(ops::engine_sigma_line(p_name, operands, result, true));
		}
		return lines;
	}
	std::optional<std::string> signal_payload(std::string_view p_name) const override {
		const std::map<std::string, std::string> signals = { { "SceneTree.process_frame", "()" }, { "SceneTree.node_added", "Node" }, { "Node.ready", "()" }, { "Node.renamed", "()" }, { "Resource.changed", "()" } };
		const auto found = signals.find(std::string(p_name));
		return found == signals.end() ? std::nullopt : std::optional<std::string>(found->second);
	}
	bool derives(std::string_view p_class, std::string_view p_base) const override {
		const std::map<std::string, std::string> parents = { { "MainLoop", "Object" }, { "SceneTree", "MainLoop" }, { "Node", "Object" }, { "RefCounted", "Object" }, { "Resource", "RefCounted" } };
		std::string at(p_class);
		while (at != p_base) {
			const auto parent = parents.find(at);
			if (parent == parents.end()) {
				return false;
			}
			at = parent->second;
		}
		return true;
	}
};

// Checks Σ as the Godot run time does, and binds every row to one that does
// nothing.
class SigmaHost : public Host {
public:
	bool check_sigma(const Image &p_image, std::string &r_error) override {
		return exec::check_sigma(p_image, Facts(), r_error);
	}
	bool bind_storage(const Image &, uint32_t, StorageFns &r_fns, std::string &) override {
		r_fns = { [](Thread &, void *, const Slot *, Slot *) {}, [](Thread &, void *, const Slot *, Slot *) {}, [](Thread &, void *, const Slot *, const Slot *, Slot *) {}, nullptr };
		return true;
	}
	bool bind_request(const Image &, uint32_t, const std::vector<k::TyId> &, RequestFn &r_fn, std::string &) override {
		r_fn = { [](Thread &, void *, const Slot *, Slot *) { return 0u; }, nullptr };
		return true;
	}
};

LoadError load_fixture(const char *p_path) {
	const tests::Fixture *f = tests::find_fixture(p_path);
	REQUIRE_MESSAGE(f, p_path);
	SigmaHost host;
	LoadError error{ LoadError::CORRUPT, "loaded" };
	load(f->artifact, f->size, host, true, error);
	return error;
}

TEST_CASE("The programs that run in Godot have the run time's Σ") {
	// What the front end printed (tests/exec/k/front), and the tests' own.
	for (const char *path : { "exec/k/front/counter.k", "exec/k/front/s01-operators.k", "exec/k/front/s02-control.k", "exec/k/front/s03-members.k", "exec/k/front/s04-engine.k", "exec/k/front/s05-tasks.k", "exec/k/front/s06-names.k", "exec/k/front/s07-unicode.k", "exec/k/probe.k", "exec/k/peer.k", "exec/k/names.k", "exec/k/step1/int_loop.k", "exec/k/step1/int_loop_unchecked.k" }) {
		INFO(path);
		CHECK(load_fixture(path).detail == "loaded");
	}
}

TEST_CASE("A program whose Σ line differs from the run time's does not load") {
	// s04-engine.k without `yields` on SceneTree.get_frame: Lean admits it, and
	// would take the engine to run no code there.
	const LoadError word = load_fixture("exec/k/sigma/no-yields.k");
	CHECK(word.kind == LoadError::UNBOUND);
	CHECK(word.detail == "Σ: request engine.call.SceneTree.get_frame(SceneTree) borrow [0] pre @rt.object_alive(#0) else ObjectFreed { ok(int) }: the run time's line is request engine.call.SceneTree.get_frame(SceneTree) borrow [0] yields pre @rt.object_alive(#0) else ObjectFreed { ok(int) }");
	// s01-operators.k with a storage family that the run time has not.
	const LoadError name = load_fixture("exec/k/sigma/unknown-row.k");
	CHECK(name.kind == LoadError::UNBOUND);
	CHECK(name.detail == "Σ: storage rt.frame(): int ro: the run time has no rt.frame");
	// Lean's own counter.k declares rt.binding_live(script.Counter), the line
	// before the run time read it by Object.
	const LoadError drift = load_fixture("exec/k/lowered/counter.k");
	CHECK(drift.kind == LoadError::UNBOUND);
	CHECK(drift.detail == "Σ: storage rt.binding_live(script.Counter): bool ro shared: the run time's line is storage rt.binding_live(Object): bool ro shared");
}

} // namespace
