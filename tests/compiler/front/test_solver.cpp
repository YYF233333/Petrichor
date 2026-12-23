#include "doctest.h"
#include "front/solver_project.h"

#include <algorithm>
#include <ostream>
#include <random>

using namespace petrichor::tests::solver;
using namespace petrichor::compiler;

namespace {

const StopFlag GO{ Stop::No };

const Result &get(const Store &p_store, const Item &p_item) {
	const Result *result = p_store.item(wire::encode(p_item));
	REQUIRE(result);
	return *result;
}

bool done(const Ended &p_end) {
	if (const Failed *failed = std::get_if<Failed>(&p_end)) {
		FAIL_CHECK(failed->why);
	}
	return std::holds_alternative<Done>(p_end);
}

bool same(const Result *p_left, const Result *p_right) {
	if (!p_left || !p_right || p_left->answer != p_right->answer || p_left->said != p_right->said) {
		return false;
	}
	return p_left->cycle ? p_right->cycle && *p_left->cycle == *p_right->cycle : !p_right->cycle;
}

bool agree(const Store &p_left, const Store &p_right, const std::vector<Item> &p_items) {
	for (const Item &item : p_items) {
		const Bytes key = wire::encode(item);
		if (!same(p_left.item(key), p_right.item(key))) {
			return false;
		}
	}
	return true;
}

// One size word for a cycle of two. The first answer is complete and
// empty, but the second is missing. This also cuts FileSaid short.
extern "C" PetrichorFrontStatus short_result(PetrichorFrontJob p_job, const uint8_t *p_input, size_t p_size, PetrichorFrontAsk p_ask, void *p_context, PetrichorFrontResult p_result, void *p_out) {
	if (p_job == PETRICHOR_FRONT_ITEM) {
		return test_front(p_job, p_input, p_size, p_ask, p_context, p_result, p_out);
	}
	if (p_job == PETRICHOR_FRONT_PROBE) {
		return PETRICHOR_FRONT_BAD_INPUT;
	}
	const uint8_t bytes[4] = {};
	const PetrichorBytes part{ bytes, sizeof(bytes) };
	p_result(p_out, &part, &part);
	return PETRICHOR_FRONT_DONE;
}

} // namespace

TEST_CASE("solver: a fact waits for the current answer and no question after a miss counts") {
	Project project;
	const Fact sharers{ Fact::Sharers{ { 1, 0 }, {} } };
	project.nodes = { { 0, { sharers, node(2) }, true }, { 2, {} }, { 1, {}, false, false } };
	Store store;
	Solver solver(test_front, store);
	solver.set_state(project, project);
	REQUIRE(done(solver.items({ node(0) }, GO)));
	CHECK(solver.counts().given_up == 1);
	CHECK(get(store, node(0)).asked->size() == 1);
	CHECK(store.find(node(1)));
	project.nodes[1].value = 3;
	project.nodes[2].exists = true;
	project.state++;
	REQUIRE(done(solver.items({ node(0) }, GO)));
	CHECK(store.find(node(2)));
	project.nodes[1].value = 4;
	project.nodes[2].exists = false;
	project.state++;
	REQUIRE(done(solver.items({ node(0) }, GO)));
	CHECK(get(store, node(0)).asked->size() == 1);
}

TEST_CASE("solver: a hundred thousand waits on an ordinary stack") {
	Project project;
	project.nodes.resize(100000);
	for (uint32_t i = 1; i < project.nodes.size(); i++) {
		project.nodes[i].questions.push_back(node(i - 1));
	}
	Store store;
	Solver solver(test_front, store);
	solver.set_state(project, project);
	REQUIRE(done(solver.items({ node(99999) }, GO)));
	CHECK(solver.counts().calls == 100000);
	CHECK(store.find(node(0)));
	project.state++;
	REQUIRE(done(solver.items({ node(99999) }, GO)));
	CHECK(solver.counts().calls == 100000);
	project.nodes[1].questions = { node(20000) };
	project.state++;
	REQUIRE(done(solver.items({ node(20000) }, GO)));
	// Of 1 through 20000, 256 comes first as little-endian bytes.
	const Result &first = get(store, node(256));
	REQUIRE(first.cycle);
	CHECK(first.cycle->size() == 20000);
	CHECK(first.cycle->front() == node(256));
	CHECK(get(store, node(20000)).cycle == first.cycle);
	project.state++;
	const uint64_t before = solver.counts().calls;
	REQUIRE(done(solver.items({ node(1), node(20000) }, GO)));
	CHECK(solver.counts().calls == before);
}

TEST_CASE("solver: canonical cycles, two circles and the items outside them") {
	Project project;
	project.values = { 5, 6, 7, 8 };
	project.nodes = {
		{ 0, { node(3), node(4) } },
		{ 0, { fact(1), node(3) } },
		{ 0, { fact(2), node(1) } },
		{ 0, { fact(3), node(2) } },
		{ 0, { node(5) } },
		{ 0, { node(4) } },
		{ 0, { node(0) } },
	};
	project.circle.questions = { fact(0) };
	const Cycle cycle{ node(1), node(3), node(2) };
	std::vector<Item> all{ node(0), node(1), node(2), node(3), node(4), node(5), node(6) };
	Store expected;
	Solver first(test_front, expected);
	first.set_state(project, project);
	REQUIRE(done(first.items({ node(6) }, GO)));
	CHECK_FALSE(get(expected, node(0)).cycle);
	CHECK_FALSE(get(expected, node(6)).cycle);
	const Result &leader = get(expected, node(1));
	REQUIRE(leader.cycle);
	CHECK(*leader.cycle == cycle);
	REQUIRE(leader.asked->size() == 4);
	const uint32_t order[] = { 1, 3, 2, 0 };
	for (size_t i = 0; i < 4; i++) {
		CHECK((*leader.asked)[i].question == wire::encode(Question{ fact(order[i]) }));
	}
	for (const Item &item : { node(2), node(3) }) {
		const Result &other = get(expected, item);
		CHECK(other.cycle == leader.cycle);
		CHECK(other.asked->empty());
		CHECK(other.said.empty());
	}
	REQUIRE(get(expected, node(4)).cycle);
	CHECK(*get(expected, node(4)).cycle == Cycle{ node(4), node(5) });
	std::mt19937 random(910);
	for (unsigned i = 0; i < 50; i++) {
		Store store;
		Solver solver(test_front, store);
		solver.set_state(project, project);
		if (i < cycle.size()) {
			REQUIRE(done(solver.items({ cycle[i] }, GO)));
			CHECK(agree(expected, store, cycle));
			const Result &other = get(store, node(1));
			CHECK(other.input == leader.input);
			REQUIRE(other.asked->size() == leader.asked->size());
			for (size_t j = 0; j < leader.asked->size(); j++) {
				CHECK((*other.asked)[j].question == (*leader.asked)[j].question);
				CHECK((*other.asked)[j].answer == (*leader.asked)[j].answer);
			}
		}
		std::shuffle(all.begin(), all.end(), random);
		REQUIRE(done(solver.items(all, GO)));
		CHECK(agree(expected, store, all));
	}
	project.state++;
	const uint64_t calls = first.counts().calls;
	REQUIRE(done(first.items(all, GO)));
	CHECK(first.counts().calls == calls);
}

TEST_CASE("solver: an old question closes a new cycle and preserves just the prefix") {
	Project project;
	project.nodes = { { 0, { fact(0), node(1), node(2) } }, { 1, {} }, { 2, {} } };
	project.values = { 6 };
	Store store;
	Solver solver(test_front, store);
	solver.set_state(project, project);
	REQUIRE(done(solver.items({ node(0) }, GO)));
	project.nodes[1].questions = { node(0) };
	project.state++;
	REQUIRE(done(solver.items({ node(0) }, GO)));
	REQUIRE(get(store, node(0)).cycle);
	CHECK(get(store, node(0)).asked->size() == 1);
	CHECK(get(store, node(2)).checked == 1);
	project.nodes[0].questions = { node(2), node(1) };
	project.state++;
	REQUIRE(done(solver.items({ node(1) }, GO)));
	project.nodes[2].questions = { node(0) };
	project.state++;
	REQUIRE(done(solver.items({ node(1) }, GO)));
	REQUIRE(get(store, node(0)).cycle);
	CHECK(*get(store, node(0)).cycle == Cycle{ node(0), node(2) });
	CHECK_FALSE(get(store, node(1)).cycle);
}

TEST_CASE("solver: a cycle call may wait outside the cycle but cannot lead back") {
	for (int target : { 0, 1, 2 }) {
		Project project;
		project.nodes = { { 0, { node(0) } }, { 1, { node(0) } }, { 2, {} } };
		project.circle.questions = { node(target) };
		Store store;
		Solver solver(test_front, store);
		solver.set_state(project, project);
		const Ended end = solver.items({ node(0) }, GO);
		if (target == 2) {
			CHECK(done(end));
			CHECK(store.find(node(2)));
		} else {
			CHECK(std::holds_alternative<Failed>(end));
			CHECK_FALSE(store.find(node(0)));
		}
	}
}

TEST_CASE("solver: an absent item invalidates an old read and fails a live one") {
	Project project;
	project.nodes.resize(43);
	project.nodes[0].questions = { node(42) };
	Store store;
	Solver solver(test_front, store);
	solver.set_state(project, project);
	REQUIRE(done(solver.items({ node(0) }, GO)));
	project.nodes[42].exists = false;
	project.state++;
	const Ended end = solver.items({ node(0) }, GO);
	REQUIRE(std::holds_alternative<Failed>(end));
	CHECK(std::get<Failed>(end).why.find("42") != std::string::npos);
}

TEST_CASE("solver: bad calls and incomplete results publish nothing") {
	Project project;
	project.nodes = { { 0, { node(1) } }, { 1, { node(0) } } };
	Store store;
	Solver solver(short_result, store);
	solver.set_state(project, project);
	CHECK(std::holds_alternative<Failed>(solver.items({ node(0) }, GO)));
	CHECK_FALSE(store.find(node(0)));
	CHECK_FALSE(store.find(node(1)));
	CHECK(std::holds_alternative<Failed>(solver.files({ 1 }, GO)));
	CHECK_FALSE(store.file(1));
	Bytes output;
	CHECK(std::holds_alternative<Failed>(solver.probe({}, GO, output)));
}

TEST_CASE("solver: distrust_since identifies the stale question") {
	for (bool audit : { false, true }) {
		Project project;
		project.values.resize(38);
		project.nodes = { { 0, { fact(37) } } };
		project.changed.resize(38, 1);
		Store store;
		Solver solver(test_front, store);
		solver.set_state(project, project);
		if (audit) {
			solver.distrust_since();
		}
		REQUIRE(done(solver.items({ node(0) }, GO)));
		const Bytes before = *store.find(node(0));
		project.state++;
		project.values[37]++;
		const Ended end = solver.items({ node(0) }, GO);
		if (audit) {
			REQUIRE(std::holds_alternative<Failed>(end));
			CHECK(std::get<Failed>(end).why.find("37") != std::string::npos);
		} else {
			CHECK(done(end));
			CHECK(*store.find(node(0)) == before);
		}
	}
}

TEST_CASE("solver: edits repeat only the calls whose inputs or answers changed") {
	Project project;
	project.nodes = { { 0, { node(1), node(2) } }, { 0, { fact(0) }, true }, { 0, { Fact{ Fact::Name{ "x" } }, Fact{ Fact::Text{ 0 } }, fact(1) } } };
	project.values = { 0, 4 };
	Store store;
	Solver solver(test_front, store);
	solver.set_state(project, project);
	const std::vector<Item> order{ node(1), node(2), node(0) };
	auto run = [&]() {
		const uint64_t before = solver.counts().calls + solver.counts().given_up;
		REQUIRE(done(solver.items(order, GO)));
		project.state++;
		return solver.counts().calls + solver.counts().given_up - before;
	};
	CHECK(run() == 3);
	CHECK(get(store, node(2)).asked->size() == 1);
	const auto unchanged = run();
	project.nodes[1].questions.push_back(node(2));
	const auto equal = run();
	project.values[1]++;
	const auto changed = run();
	CHECK(unchanged == 0);
	CHECK(equal == 1);
	CHECK(changed == 2);
	MESSAGE("calls for no change, equal answer, changed fact = " << unchanged << ", " << equal << ", " << changed);
}

TEST_CASE("solver: file summaries keep a current body and do not invent a cycle") {
	Project project;
	project.nodes = { { 0, { body(0) } } };
	project.headers = { node(0) };
	project.bodies = { { 25, {} }, { 37, {} } };
	project.script.questions = { node(0) };
	Store store;
	Solver solver(test_front, store);
	solver.set_state(project, project);
	REQUIRE(done(solver.files({ 1 }, GO)));
	CHECK(solver.counts().bodies_twice == 1);
	CHECK_FALSE(get(store, body(0)).of_file);
	CHECK(get(store, body(0)).asked->empty());
	CHECK(get(store, body(1)).of_file);
	CHECK(get(store, body(1)).asked == store.file(1)->asked); // Not a copy.
	CHECK(get(store, body(1)).answer == wire::encode(summary(37)));
	CHECK(get(store, body(1)).said == wire::encode(wire::ItemSaid{ { report(37) }, {} }));
	// The file asked for node 0. Now it asks for body 1 through another
	// item. The body alone asks for nothing.
	project.state++;
	project.nodes[0].questions = { node(1) };
	project.nodes.push_back({ 9, { body(1) } });
	REQUIRE(done(solver.items({ body(1), node(0) }, GO)));
	CHECK_FALSE(get(store, body(1)).of_file);
	CHECK_FALSE(get(store, node(0)).cycle);
	CHECK(get(store, body(1)).answer == wire::encode(summary(37)));
}

TEST_CASE("solver: a file question needing engine input does not block an independent body") {
	Project project;
	project.values = { 3 };
	project.script.questions = { fact(0) };
	project.bodies = { { 7, {} } };
	Store store;
	Solver solver(test_front, store);
	solver.set_state(project, project);
	REQUIRE(done(solver.files({ 1 }, GO)));
	project.state++;
	project.absent = { snapshot::ResourceTypeRequest{} };
	REQUIRE(done(solver.items({ body(0) }, GO)));
	CHECK_FALSE(get(store, body(0)).of_file);
}

TEST_CASE("solver: requests end the whole chain once, then work resumes with the inputs") {
	Project project;
	project.values = { 0, 1, 2 };
	project.nodes = {
		{ 0, { node(1), fact(2) } },
		{ 0, { fact(0), fact(2) } },
		{ 0, { node(1) } },
		{ 0, { fact(1) } },
		{ 0, { fact(0) } },
		{ 9, {} },
	};
	project.absent = { snapshot::SceneModelRequest{ {}, "a", {} }, snapshot::SceneModelRequest{ {}, "b", {} }, snapshot::ForeignMembersRequest{} };
	std::vector<uint32_t> seen;
	project.on_fact = [&](uint32_t id) { seen.push_back(id); };
	Store store;
	Solver solver(test_front, store);
	solver.set_state(project, project);
	const std::vector<Item> order{ node(0), node(1), node(0), node(2), node(3), node(4), node(5) };
	const Ended end = solver.items(order, GO);
	REQUIRE(std::holds_alternative<Needs>(end));
	const auto &inputs = std::get<Needs>(end).inputs;
	REQUIRE(inputs.size() == 2);
	std::vector<std::string> ids;
	for (const auto &request : inputs) {
		REQUIRE(std::holds_alternative<snapshot::SceneModelRequest>(request));
		ids.push_back(std::get<snapshot::SceneModelRequest>(request).embedded);
	}
	std::sort(ids.begin(), ids.end());
	CHECK(ids == std::vector<std::string>{ "a", "b" });
	CHECK(seen == std::vector<uint32_t>{ 0, 1, 0 });
	CHECK(store.find(node(5)));
	CHECK_FALSE(store.find(node(0)));
	project.absent.clear();
	REQUIRE(done(solver.items(order, GO)));
	CHECK(store.find(node(0)));
}

TEST_CASE("solver: saved files, autoloads, probes and texts use the same store") {
	Project project;
	project.nodes = { { 42, {} } };
	Store store;
	Solver solver(test_front, store);
	solver.set_state(project, project);
	REQUIRE(done(solver.saved({ 1, 2, std::nullopt }, GO)));
	CHECK(store.saved(1));
	CHECK(store.saved(2));
	CHECK(store.saved(std::nullopt));
	Bytes input;
	Program{ 0, { node(0) } }.write(input);
	Bytes probe;
	Bytes texts;
	REQUIRE(done(solver.probe(input, GO, probe)));
	REQUIRE(done(solver.texts(input, GO, texts)));
	CHECK_FALSE(probe.empty());
	CHECK(probe == texts);
	REQUIRE(done(solver.files({ 1 }, GO)));
	const auto before = store.heap_bytes();
	store.retain({ 2 });
	CHECK(store.heap_bytes() < before);
	CHECK_FALSE(store.find(node(0)));
	CHECK_FALSE(store.file(1));
	CHECK_FALSE(store.saved(1));
	CHECK(store.saved(2));
	CHECK(store.saved(std::nullopt));
}

TEST_CASE("store: the items of a file are those whose owner is in it") {
	const wire::DeclId alias{ 1, 5 };
	const std::vector<Item> items = {
		{ Item::Type{ { 1, 7 }, wire::Part{ wire::Part::Value{} } } },
		{ Item::Alias{ alias, wire::DeclId{ 2, 0 } } },
		{ Item::Base{ { 2, 0 } } },
		{ Item::Loaded{ 1 } },
		{ Item::Alias{ alias, std::nullopt } },
	};
	Store store;
	for (size_t i = 0; i < items.size(); i++) {
		Result result;
		result.answer = { uint8_t(i) };
		store.put_item(wire::encode(items[i]), std::move(result));
	}
	Result again;
	again.answer = { 9 };
	store.put_item(wire::encode(items[0]), std::move(again));
	const auto answers = [&](uint32_t p_file) {
		std::vector<uint8_t> found;
		for (const Result *result : store.items_of(p_file)) {
			found.push_back(result->answer.at(0));
		}
		return found;
	};
	// By their bytes: the kind comes first, then the owner.
	CHECK(answers(1) == std::vector<uint8_t>{ 4, 1, 9, 3 });
	CHECK(answers(2) == std::vector<uint8_t>{ 2 });
	CHECK(answers(3).empty());
	store.retain({ 2 });
	CHECK(answers(1).empty());
	CHECK(answers(2) == std::vector<uint8_t>{ 2 });
}

namespace {

// Projects of any shape. A body with an even number asks for facts alone, so nodes may ask
// for it: a cycle has nodes only.
struct Shapes {
	std::mt19937 random;
	Project project;

	uint32_t below(size_t p_count) { return uint32_t(random() % p_count); }

	std::vector<uint32_t> there() const {
		std::vector<uint32_t> found;
		for (uint32_t i = 0; i < project.nodes.size(); i++) {
			if (project.nodes[i].exists) {
				found.push_back(i);
			}
		}
		return found;
	}

	Program program(bool p_facts_alone, bool p_asks_bodies) {
		Program made;
		made.value = below(1000);
		made.conditional = below(3) == 0;
		const std::vector<uint32_t> nodes = there();
		const uint32_t count = below(4);
		for (uint32_t i = 0; i < count; i++) {
			const uint32_t kind = below(8);
			if (p_facts_alone || kind < 3) {
				made.questions.push_back(fact(below(project.values.size())));
			} else if (kind == 3 && p_asks_bodies) {
				made.questions.push_back(body(2 * below((project.bodies.size() + 1) / 2)));
			} else {
				made.questions.push_back(node(nodes[below(nodes.size())]));
			}
		}
		return made;
	}

	explicit Shapes(uint32_t p_seed) :
			random(p_seed) {
		project.values.resize(4);
		project.changed.resize(4, 1);
		project.nodes.resize(2 + below(11));
		project.bodies.resize(1 + below(4));
		for (Program &made : project.nodes) {
			made = program(false, true);
		}
		for (uint32_t i = 0; i < project.bodies.size(); i++) {
			project.bodies[i] = program(i % 2 == 0, false);
		}
		project.script = program(false, true);
	}

	void edit() {
		const std::vector<uint32_t> nodes = there();
		const uint32_t at = nodes[below(nodes.size())];
		switch (below(7)) {
			case 0:
				project.nodes[at].value = below(1000);
				break;
			case 1:
				project.nodes[at] = program(false, true);
				break;
			case 2: {
				// Often to what it was before.
				const uint32_t id = below(project.values.size());
				const uint32_t value = below(3);
				if (project.values[id] != value) {
					project.values[id] = value;
					project.changed[id] = project.state;
				}
				break;
			}
			case 3:
				project.bodies[below(project.bodies.size())].value = below(1000);
				break;
			case 4:
				project.script = program(false, true);
				break;
			case 5:
				project.nodes.push_back(program(false, true));
				break;
			case 6:
				if (nodes.size() > 1) {
					project.nodes[at].exists = false;
					const auto forget = [&](Program &r_program) {
						auto &asked = r_program.questions;
						asked.erase(std::remove(asked.begin(), asked.end(), Question(node(at))), asked.end());
					};
					std::for_each(project.nodes.begin(), project.nodes.end(), forget);
					std::for_each(project.bodies.begin(), project.bodies.end(), forget);
					forget(project.script);
				}
				break;
		}
	}
};

} // namespace

TEST_CASE("solver: after random edits the store is that of a run from nothing") {
	int cycles = 0;
	uint64_t reused = 0;
	for (uint32_t seed = 1; seed <= 4000; seed++) {
		CAPTURE(seed);
		Shapes shapes(seed);
		Project &project = shapes.project;
		Store ordinary;
		Store audited;
		Solver incremental(test_front, ordinary);
		Solver checking(test_front, audited);
		checking.distrust_since();
		for (int step = 0; step < 12; step++) {
			CAPTURE(step);
			project.state++;
			for (uint32_t edits = step ? 1 + shapes.below(3) : 0; edits > 0; edits--) {
				shapes.edit();
			}
			// Not all of them each time, so that a result can be of any state before.
			std::vector<Item> asked;
			for (const uint32_t i : shapes.there()) {
				if (shapes.below(2)) {
					asked.push_back(node(i));
				}
			}
			for (uint32_t i = 0; i < project.bodies.size(); i++) {
				if (shapes.below(4) == 0) {
					asked.push_back(body(i));
				}
			}
			const bool file = shapes.below(2);
			const bool file_first = shapes.below(2);
			Store fresh;
			Solver reference(test_front, fresh);
			for (Solver *solver : { &reference, &incremental, &checking }) {
				std::shuffle(asked.begin(), asked.end(), shapes.random);
				solver->set_state(project, project);
				if (file && file_first) {
					REQUIRE(done(solver->files({ 1 }, GO)));
				}
				REQUIRE(done(solver->items(asked, GO)));
				if (file && !file_first) {
					REQUIRE(done(solver->files({ 1 }, GO)));
				}
			}
			for (const Store *store : { &ordinary, &audited }) {
				CHECK(agree(*store, fresh, asked));
				if (file) {
					CHECK(same(store->file(1), fresh.file(1)));
				}
			}
			for (const Item &item : asked) {
				cycles += get(fresh, item).cycle != nullptr;
			}
		}
		reused += incremental.counts().reused;
	}
	CHECK(cycles > 1000);
	CHECK(reused > 1000);
	MESSAGE(cycles << " results in cycles, " << reused << " reused");
}
