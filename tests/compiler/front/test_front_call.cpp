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

TEST_CASE("the numbers of the jobs that are gone are refused without a callback") {
	if (!lean_front()) {
		return;
	}
	const auto input = front::build_input(true, { { "res://main.pet", "extends Node\n" } }, nullptr, *engine_table());
	for (int job = 0; job < PETRICHOR_FRONT_BUILD; job++) {
		CAPTURE(job);
		Call gone{ PetrichorFrontJob(job), input };
		REQUIRE(base::run_on_stack(PETRICHOR_FRONT_STACK, Call::run, &gone));
		CHECK(gone.status == PETRICHOR_FRONT_BAD_INPUT);
		CHECK(gone.results == 0);
		CHECK(gone.questions == 0);
	}
}

namespace {

// A front end whose host answers its first question with bytes that are none.
struct Garbled {
	PetrichorFrontAsk ask;
	void *context;
	unsigned answers = 0;
	inline static unsigned empty = 0; // Questions, by which Lean says so.

	static PetrichorFrontStatus front(PetrichorFrontJob p_job, const uint8_t *p_input, size_t p_size, PetrichorFrontAsk p_ask, void *p_context, PetrichorFrontResult p_result, void *p_out) {
		Garbled host{ p_ask, p_context };
		const auto garble = [](void *p, const uint8_t *question, size_t size, PetrichorBytes *answer) {
			static const uint8_t none[] = { 0xEE, 0xEE, 0xEE };
			auto &self = *static_cast<Garbled *>(p);
			empty += size == 0;
			self.ask(self.context, question, size, answer);
			if (size > 0 && self.answers++ == 0) {
				*answer = { none, sizeof(none) };
			}
		};
		return lean_front()(p_job, p_input, p_size, garble, &host, p_result, p_out);
	}
};

} // namespace

TEST_CASE("a result that rests on an unreadable answer of the host is dropped") {
	if (!lean_front()) {
		return;
	}
	Garbled::empty = 0;
	petrichor::compiler::project::Project project(Garbled::front);
	const auto files = snapshot_of({ { "main.pet", "extends Node\nfunc f() -> Node:\n\treturn get_parent()\n" } }, project.tables());
	const auto checked = project.analyze(files, {}, front::Worker::Urgency::Awaited);
	CHECK(std::holds_alternative<front::Failed>(checked.ticket.wait()));
	CHECK(Garbled::empty == 1);
	const auto built = project.build(files, std::vector<std::string>(), true);
	CHECK(std::holds_alternative<front::Failed>(built.ticket.wait()));
	CHECK(Garbled::empty == 2);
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

TEST_CASE("the program of a container that is written out grows with its items") {
	if (!lean_front()) {
		return;
	}
	const std::string item = "class Item:\n\tvar n: int\n\tfunc _init(i: int) -> void:\n\t\tn = i\n";
	const struct {
		const char *head, *part, *tail;
	} shapes[] = {
		{ "func f() -> Array:\n\treturn [", "0", "]\n" },
		{ "func f(x: int) -> Array[int]:\n\treturn [", "x + 1", "]\n" },
		{ "func f(x: String) -> Array[String]:\n\treturn [", "x + \"a\" + x", "]\n" },
		{ "func f() -> Array:\n\treturn [", "[1, \"a\"]", "]\n" },
		{ "func f(x: int) -> Array[String]:\n\treturn [", "\"%d\" % [x]", "]\n" },
		{ "func f(x: int) -> Dictionary:\n\treturn {", "x: x", "}\n" },
		{ "func f(x: Item) -> Dictionary[Item, Item]:\n\treturn {", "x: Item.new(1)", "}\n" },
		{ "func f() -> Array[Item]:\n\treturn [", "Item.new(1)", "]\n" },
		{ "class Box[T]:\n\tvar items: Array[int] = [", "len([1])", "]\nfunc f() -> Box[int]:\n\treturn Box[int].new()\n" },
	};
	const auto size = [&](const auto &shape, int count) {
		std::string script = item + shape.head;
		for (int i = 0; i < count; i++) {
			script += std::string(shape.part) + (i % 8 ? ", " : ",\n\t\t");
		}
		const auto built = build_project({ { "main.pet", script + shape.tail } });
		REQUIRE(built->scripts.size() == 1);
		REQUIRE(built->scripts[0].status == front::Compiled::Status::Done);
		return double(built->scripts[0].artifact.size());
	};
	for (const auto &shape : shapes) {
		CAPTURE(std::string(shape.head));
		CAPTURE(std::string(shape.part));
		const double base = size(shape, 0), some = size(shape, 512), more = size(shape, 2048);
		// Tuples in tuples take a little more for each item where there are four times as many.
		CHECK((more - base) / (some - base) < 5);
	}
}
