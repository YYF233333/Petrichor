#include "admit/stack.h"
#include "compiler/front/worker.h"
#include "doctest.h"
#include "front/solver_project.h"

#include <algorithm>
#include <condition_variable>
#include <mutex>
#include <thread>

using namespace petrichor::tests::solver;

namespace {

using Urgency = Worker::Urgency;

class Signal {
	std::mutex mutex_;
	std::condition_variable condition_;
	bool set_ = false;

public:
	void send() {
		std::lock_guard<std::mutex> lock(mutex_);
		set_ = true;
		condition_.notify_all();
	}

	void wait() {
		std::unique_lock<std::mutex> lock(mutex_);
		condition_.wait(lock, [&] { return set_; });
	}
};

Done finish(const StopFlag &) {
	return {};
}

// A failed thread start must be visible before waiting for a job to signal.
bool started(Worker &r_worker) {
	bool stack = false;
	const Ticket ticket = r_worker.post([&](const StopFlag &) {
		stack = petrichor::admit::has_front_stack();
		return Done{};
	},
			Urgency::Awaited);
	const Ended &result = ticket.wait();
	if (const auto *failed = std::get_if<Failed>(&result)) {
		FAIL_CHECK(failed->why);
		return false;
	}
	CHECK(std::holds_alternative<Done>(result));
	CHECK(stack);
	return true;
}

} // namespace

TEST_CASE("worker: an awaited stream preempts a thousand items and keeps completed answers") {
	Store store;
	Solver solver(test_front, store);
	Worker worker;
	if (!started(worker)) {
		return;
	}
	Project project;
	std::vector<Item> order;
	for (uint32_t i = 0; i < 1000; i++) {
		project.nodes.push_back({ i, { fact(i), fact(i), fact(i), fact(i) } });
		project.values.push_back(i);
		order.push_back(node(i));
	}
	Signal asking;
	Signal resume;
	std::vector<unsigned> reads(1000);
	project.on_fact = [&](uint32_t id) {
		if (++reads[id] == 1 && id == 500) {
			asking.send();
			resume.wait();
		}
	};
	uint64_t further = 0;
	unsigned runs = 0;
	Ticket background = worker.post([&](const StopFlag &stop) {
		runs++;
		solver.set_state(project, project);
		Ended end = solver.items(order, stop);
		if (std::holds_alternative<GaveWay>(end)) {
			further = solver.counts().questions - (500 * 4 + 1);
		}
		return end;
	},
			Urgency::Background);
	asking.wait();
	CHECK_FALSE(background.poll());
	Signal entered[32];
	Signal leave[32];
	bool kept = false;
	for (int i = 0; i < 32; i++) {
		Ticket next = worker.post([&, i](const StopFlag &) {
			if (i == 0) {
				kept = store.find(node(499)) && !store.find(node(500));
			}
			entered[i].send();
			leave[i].wait();
			return Done{};
		},
				Urgency::Awaited);
		if (i == 0) {
			resume.send();
		} else {
			leave[i - 1].send();
		}
		entered[i].wait();
		CHECK_FALSE(background.poll());
		CHECK(runs == 1);
		if (i == 31) {
			leave[i].send();
			CHECK(std::holds_alternative<Done>(next.wait()));
		}
	}
	CHECK(std::holds_alternative<Done>(background.wait()));
	CHECK(runs == 2);
	CHECK(kept);
	CHECK(further <= 3);
	MESSAGE("questions after the awaited post = " << further);
	CHECK(std::all_of(reads.begin(), reads.begin() + 500, [](unsigned n) { return n == 4; }));
	CHECK(reads[500] == 5);
	CHECK(reads.back() == 4);
}

TEST_CASE("worker: jobs may post and tickets support several waiters past destruction") {
	Ticket child;
	Signal entered;
	Signal release;
	{
		Worker worker;
		if (!started(worker)) {
			return;
		}
		std::vector<int> order;
		Ticket parent = worker.post([&](const StopFlag &) {
			entered.send();
			release.wait();
			child = worker.post([&](const StopFlag &) {
				order.push_back(2);
				return Done{};
			},
					Urgency::Awaited);
			return Done{};
		},
				Urgency::Awaited);
		entered.wait();
		worker.post([&](const StopFlag &) {
			order.push_back(1);
			return Done{};
		},
				Urgency::Awaited);
		const Ended *results[4] = {};
		std::vector<std::thread> waiters;
		for (auto &result : results) {
			waiters.emplace_back([&] { result = &parent.wait(); });
		}
		release.send();
		for (auto &thread : waiters) {
			thread.join();
		}
		for (const auto *result : results) {
			CHECK(result == parent.poll());
		}
		CHECK(std::holds_alternative<Done>(child.wait()));
		CHECK(order == std::vector<int>{ 1, 2 });
	}
	CHECK(child.poll() == &child.wait());
	CHECK(std::holds_alternative<Done>(child.wait()));
}

TEST_CASE("worker: whoever waits for a time has the job later all the same") {
	Worker worker;
	if (!started(worker)) {
		return;
	}
	Signal leave;
	const Ticket ticket = worker.post([&](const StopFlag &) {
		leave.wait();
		return Done{};
	},
			Urgency::Awaited);
	CHECK(ticket.wait_for(std::chrono::milliseconds(1)) == nullptr);
	leave.send();
	const Ended &result = ticket.wait();
	CHECK(ticket.wait_for(std::chrono::milliseconds(0)) == &result);
}

TEST_CASE("worker: drop cannot be overwritten by giving way") {
	Worker worker;
	if (!started(worker)) {
		return;
	}
	Signal entered;
	Signal leave;
	Ticket active = worker.post([&](const StopFlag &stop) -> Ended {
		entered.send();
		leave.wait();
		if (stop == Stop::Drop) {
			return Dropped{};
		}
		return Done{};
	},
			Urgency::Background);
	entered.wait();
	Ticket queued = worker.post(finish, Urgency::Background);
	active.drop();
	queued.drop();
	Ticket priority = worker.post(finish, Urgency::Awaited);
	leave.send();
	CHECK(std::holds_alternative<Dropped>(active.wait()));
	CHECK(std::holds_alternative<Dropped>(queued.wait()));
	CHECK(std::holds_alternative<Done>(priority.wait()));
}

TEST_CASE("worker: stop before posting, while idle and after stopping") {
	for (bool start : { false, true }) {
		Worker worker;
		if (start && !started(worker)) {
			continue;
		}
		worker.stop();
		worker.stop();
		Ticket after = worker.post(finish, Urgency::Awaited);
		REQUIRE(after.poll());
		CHECK(std::holds_alternative<Dropped>(*after.poll()));
	}
}

TEST_CASE("worker: stop and destruction with running, queued and yielded work") {
	for (bool destroy : { false, true }) {
		Store store;
		Solver solver(test_front, store);
		auto worker = std::make_unique<Worker>();
		if (!started(*worker)) {
			return;
		}
		Signal began;
		Signal yield;
		Signal asking;
		Signal leave;
		Ticket background = worker->post([&](const StopFlag &stop) -> Ended {
			began.send();
			yield.wait();
			if (stop == Stop::GiveWay) {
				return GaveWay{};
			}
			return Done{};
		},
				Urgency::Background);
		began.wait();
		Project project;
		project.nodes = { { 9, {} }, { 0, { fact(0), fact(0) } } };
		project.values = { 1 };
		int questions = 0;
		project.on_fact = [&](uint32_t) {
			questions++;
			asking.send();
			leave.wait();
		};
		bool kept = false;
		Ticket running = worker->post([&](const StopFlag &stop) {
			solver.set_state(project, project);
			Ended end = solver.items({ node(0), node(1) }, stop);
			kept = store.find(node(0)) && !store.find(node(1));
			return end;
		},
				Urgency::Awaited);
		yield.send();
		asking.wait();
		CHECK_FALSE(background.poll());
		Ticket queued = worker->post(finish, Urgency::Awaited);
		std::thread release([&] {
			queued.wait();
			leave.send();
		});
		if (destroy) {
			worker.reset();
		} else {
			worker->stop();
		}
		release.join();
		CHECK(std::holds_alternative<Dropped>(background.wait()));
		CHECK(std::holds_alternative<Dropped>(running.wait()));
		CHECK(std::holds_alternative<Dropped>(queued.wait()));
		CHECK(questions == 1);
		CHECK(kept);
	}
}
