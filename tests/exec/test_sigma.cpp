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
	std::optional<Method> method(std::string_view p_name, std::string &r_type) const override {
		if (p_name == "GDExtensionManager.load_extension_from_function") {
			r_type = "pointer";
			return {};
		}
		const ops::EngineType node{ "Node", true }, tree{ "SceneTree", true }, object{ "Object", true }, integer{ "int", false }, boolean{ "bool", false }, real{ "float", false }, node_2d{ "Node2D", true }, timer{ "Timer", true }, vector2{ "Vector2", false };
		const std::map<std::string, std::pair<std::vector<ops::EngineType>, std::optional<ops::EngineType>>> methods = {
			{ "Node.get_tree", { { node }, tree } },
			{ "Node.is_inside_tree", { { node }, boolean } },
			{ "Node.queue_free", { { node }, std::nullopt } },
			{ "SceneTree.get_frame", { { tree }, integer } },
			{ "Object.notification", { { object, { "int", false, false, false, std::pair{ INT32_MIN, INT32_MAX } }, boolean }, std::nullopt } },
			{ "Node2D.set_rotation", { { node_2d, real }, std::nullopt } },
			{ "Node2D.get_rotation", { { node_2d }, real } },
			{ "Node2D.set_position", { { node_2d, vector2 }, std::nullopt } },
			{ "Node2D.get_position", { { node_2d }, vector2 } },
			{ "Timer.set_wait_time", { { timer, real }, std::nullopt } },
			{ "Timer.get_wait_time", { { timer }, real } },
			{ "Timer.set_one_shot", { { timer, boolean }, std::nullopt } },
			{ "Timer.is_one_shot", { { timer }, boolean } },
		};
		const auto found = methods.find(std::string(p_name));
		if (found == methods.end()) {
			return {};
		}
		return Method{ found->second.first, found->second.second };
	}
	std::optional<std::string> signal_payload(std::string_view p_name) const override {
		const std::map<std::string, std::string> signals = { { "SceneTree.process_frame", "()" }, { "SceneTree.node_added", "Node" }, { "Node.ready", "()" }, { "Node.renamed", "()" }, { "Resource.changed", "()" } };
		const auto found = signals.find(std::string(p_name));
		return found == signals.end() ? std::nullopt : std::optional<std::string>(found->second);
	}
	bool derives(std::string_view p_class, std::string_view p_base) const override {
		const std::map<std::string, std::string> parents = { { "MainLoop", "Object" }, { "SceneTree", "MainLoop" }, { "Node", "Object" }, { "RefCounted", "Object" }, { "Resource", "RefCounted" }, { "Timer", "Node" }, { "CanvasItem", "Node" }, { "Node2D", "CanvasItem" } };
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
	bool bind_storage(const Image &, uint32_t, const Types &, StorageFns &r_fns, std::string &) override {
		r_fns = { [](Thread &, void *, const Slot *, Slot *) { return false; }, [](Thread &, void *, const Slot *, Slot *) { return false; }, [](Thread &, void *, const Slot *, const Slot *, Slot *) { return false; }, nullptr };
		return true;
	}
	bool bind_request(const Image &, uint32_t, const Types &, RequestFn &r_fn, std::string &) override {
		r_fn = { [](Thread &, void *, const Slot *, Slot *) { return 0u; }, nullptr };
		return true;
	}
};

// As SigmaHost, but takes any Σ, so that what the executor itself refuses shows.
class AnySigmaHost : public SigmaHost {
public:
	bool check_sigma(const Image &, std::string &) override { return true; }
};

template <typename H = SigmaHost>
LoadError load_fixture(const std::string &p_path) {
	const tests::Fixture *f = tests::find_fixture(p_path);
	REQUIRE_MESSAGE(f, p_path);
	H host;
	LoadError error{ LoadError::CORRUPT, "loaded" };
	load(f->artifact, f->size, host, true, error);
	return error;
}

TEST_CASE("The programs that run in Godot have the run time's Σ") {
	// What the front end printed (tests/core-e/body-*.e as Lean lowers them),
	// and the tests' own.
	for (const char *path : { "exec/k/lowered/body-counter.k", "exec/k/lowered/body-s01-operators.k", "exec/k/lowered/body-s02-control.k", "exec/k/lowered/body-s03-members.k", "exec/k/lowered/body-s04-engine.k", "exec/k/lowered/body-s05-tasks.k", "exec/k/lowered/body-s06-names.k", "exec/k/lowered/body-s07-unicode.k", "exec/k/lowered/body-s08-flow.k", "exec/k/lowered/body-s09-no-extends.k", "exec/k/probe.k", "exec/k/peer.k", "exec/k/names.k", "exec/k/engine-floats.k", "exec/k/step1/int_loop.k", "exec/k/step1/int_loop_unchecked.k" }) {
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
	// A method that the engine has, with a type that has no row in
	// src/adapter/crossing.cpp.
	const LoadError uncrossed = load_fixture("exec/k/sigma/uncrossed.k");
	CHECK(uncrossed.kind == LoadError::UNBOUND);
	CHECK(uncrossed.detail == "Σ: request engine.call.GDExtensionManager.load_extension_from_function(GDExtensionManager, int, int) borrow [0] yields pre @rt.object_alive(#0) else ObjectFreed { ok(int) }: GDExtensionManager.load_extension_from_function takes or gives a pointer, which does not cross between the run time and the engine");
}

TEST_CASE("A recursive value type is refused") {
	const tests::Fixture *f = tests::find_fixture("core-k/check/reject/sigma.cycle.k");
	REQUIRE(f);
	AnySigmaHost host;
	LoadError gated{ LoadError::CORRUPT, "loaded" };
	load(f->artifact, f->size, host, true, gated);
	CHECK(gated.kind == LoadError::NOT_ADMITTED);
	LoadError error{ LoadError::CORRUPT, "loaded" };
	load(f->artifact, f->size, host, false, error);
	CHECK(error.kind == LoadError::UNSUPPORTED);
	CHECK(error.detail.find("contains itself by value") != std::string::npos);
}

TEST_CASE("A form that the checker takes and the executor cannot run yet does not load") {
	const std::pair<const char *, const char *> forms[] = {
		{ "text", "f: the host has no value for a text literal" },
	};
	for (const auto &row : forms) {
		const char *const form = row.first, *const detail = row.second;
		INFO(form);
		const LoadError error = load_fixture<AnySigmaHost>(std::string("exec/k/forms/") + form + ".k");
		CHECK(error.kind == LoadError::UNSUPPORTED);
		CHECK(error.detail == detail);
	}
}

} // namespace
