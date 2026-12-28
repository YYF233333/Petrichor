#include "compiler/base/stack.h"
#include "doctest.h"
#include "front/engine_table.h"
#include "front/lean_library.h"

#include <string>

using namespace petrichor::tests;
namespace base = petrichor::compiler::base;
namespace front = petrichor::compiler::front;
namespace wire = front::wire;

namespace {

struct Call {
	PetrichorFrontJob job;
	wire::Bytes input;
	int status = -1;
	unsigned questions = 0;
	unsigned results = 0;

	static void run(void *p_context) {
		auto &call = *static_cast<Call *>(p_context);
		const auto ask = [](void *p, const uint8_t *, size_t, PetrichorBytes *answer) {
			static_cast<Call *>(p)->questions++;
			*answer = {};
		};
		const auto receive = [](void *p, const PetrichorBytes *) {
			static_cast<Call *>(p)->results++;
		};
		call.status = lean_front()(call.job, call.input.data(), call.input.size(), ask, &call, receive, &call);
	}
};

PetrichorFrontStatus counted(PetrichorFrontJob p_job, const uint8_t *p_input, size_t p_size, PetrichorFrontAsk p_ask, void *p_context, PetrichorFrontResult p_result, void *p_out) {
	struct Result {
		PetrichorFrontResult send;
		void *out;
		int count = 0;
	} result{ p_result, p_out };
	const auto receive = [](void *p, const PetrichorBytes *answer) {
		auto &r = *static_cast<Result *>(p);
		r.count++;
		r.send(r.out, answer);
	};
	const auto status = lean_front()(p_job, p_input, p_size, p_ask, p_context, receive, &result);
	CHECK(result.count == 1);
	return status;
}

} // namespace

TEST_CASE("a truncated project or a small stack is refused without a callback") {
	if (!lean_front()) {
		return;
	}
	const auto input = front::build_input(true, { { "res://main.pet", "extends Node\n" } }, nullptr, *engine_table());
	for (const auto job : { PETRICHOR_FRONT_CHECK, PETRICHOR_FRONT_BUILD }) {
		CAPTURE(int(job));
		Call small{ job, input };
		REQUIRE(base::run_on_stack(16 * 1024 * 1024, Call::run, &small));
		CHECK(small.status == PETRICHOR_FRONT_SMALL_STACK);
		CHECK(small.results == 0);
		CHECK(small.questions == 0);
		Call short_input{ job, input };
		short_input.input.pop_back();
		REQUIRE(base::run_on_stack(PETRICHOR_FRONT_STACK, Call::run, &short_input));
		CHECK(short_input.status == PETRICHOR_FRONT_BAD_INPUT);
		CHECK(short_input.results == 0);
		CHECK(short_input.questions == 0);
	}
}

TEST_CASE("concurrent front ends each return just their own result once") {
	if (!lean_front()) {
		return;
	}
	using petrichor::compiler::project::Project;
	Project projects[] = { Project(counted), Project(counted), Project(counted), Project(counted) };
	std::vector<Project::Analysis> calls;
	for (Project &project : projects) {
		const auto name = "Missing" + std::to_string(calls.size());
		calls.push_back(project.analyze(snapshot_of({ { name + ".pet", "extends " + name + "\n" } }, project.tables()), {}, front::Worker::Urgency::Awaited));
	}
	for (size_t i = 0; i < calls.size(); i++) {
		finish(calls[i].ticket);
		const auto &scripts = calls[i].found->scripts;
		REQUIRE(scripts.size() == 1);
		REQUIRE(scripts[0].reports.size() == 1);
		CHECK(scripts[0].reports[0].excerpt == "Missing" + std::to_string(i));
	}
}

TEST_CASE("the worker checks a list of 100,000 items on its Lean stack") {
	if (!lean_front()) {
		return;
	}
	std::string script = "func numbers() -> Array[int]:\n\treturn [";
	for (int i = 0; i < 99999; i++) {
		script += "0, ";
	}
	const auto whole = check_project({ { "main.pet", script + "1]\n" } });
	REQUIRE(whole->scripts.size() == 1);
	CHECK(whole->scripts[0].reports.empty());
	const auto found = check_project({ { "main.pet", script + "\"end\"]\n" } });
	REQUIRE(found->scripts.size() == 1);
	const auto &reports = found->scripts[0].reports;
	REQUIRE(reports.size() == 1);
	CHECK(reports[0].code == "mismatch");
	CHECK(reports[0].excerpt == "\"end\"");
}
