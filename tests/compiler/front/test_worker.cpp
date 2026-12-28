#include "admit/stack.h"
#include "compiler/front/build.h"
#include "compiler/front/worker.h"
#include "doctest.h"

#include <condition_variable>
#include <mutex>
#include <thread>
#include <vector>

using namespace petrichor::compiler::front;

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

Ended interrupted(const StopFlag &p_stop) {
	using namespace petrichor::compiler;
	base::ProjectTables tables;
	const auto empty = snapshot::SnapshotBuilder(tables.paths, 1, snapshot::Snapshot::View::Disk, nullptr).build();
	const auto front = [](PetrichorFrontJob, const uint8_t *p_input, size_t p_size, PetrichorFrontAsk p_ask, void *p_context, PetrichorFrontResult p_result, void *p_out) {
		PetrichorBytes answer;
		p_ask(p_context, p_input, p_size, &answer);
		CHECK(answer.size == 0);
		const PetrichorBytes result{ p_input, p_size };
		p_result(p_out, &result, &answer);
		return PETRICHOR_FRONT_DONE;
	};
	wire::Bytes result;
	const wire::Bytes question = wire::encode(wire::Question(wire::Fact{ wire::Fact::Name{ "Main" } }));
	const Ended ended = run_project(front, PETRICHOR_FRONT_CHECK, BuildFacts(tables, *empty, nullptr), question, p_stop, result);
	CHECK(result.empty());
	return ended;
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

TEST_CASE("worker: an awaited stream preempts a background job which then restarts") {
	Worker worker;
	if (!started(worker)) {
		return;
	}
	Signal began;
	Signal resume;
	unsigned runs = 0;
	Ticket background = worker.post([&](const StopFlag &stop) -> Ended {
		if (++runs == 1) {
			began.send();
			resume.wait();
			return interrupted(stop);
		}
		CHECK(stop.load() == Stop::No);
		return Done{};
	},
			Urgency::Background);
	began.wait();
	CHECK_FALSE(background.poll());
	Signal entered[32];
	Signal leave[32];
	for (int i = 0; i < 32; i++) {
		Ticket next = worker.post([&, i](const StopFlag &) {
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
		Ticket running = worker->post([&](const StopFlag &stop) {
			asking.send();
			leave.wait();
			return interrupted(stop);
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
	}
}
