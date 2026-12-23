#include "compiler/front/worker.h"

#include "compiler/base/stack.h"

#include <condition_variable>
#include <deque>
#include <mutex>
#include <utility>

namespace petrichor::compiler::front {

struct Ticket::State {
	StopFlag stop{ Stop::No };
	std::mutex mutex;
	std::condition_variable ready;
	bool active = false;
	std::optional<Ended> end;

	void finish(Ended p_end) {
		end = std::move(p_end);
		ready.notify_all();
	}

	void drop() {
		std::lock_guard<std::mutex> lock(mutex);
		stop = Stop::Drop;
		if (!active && !end) {
			finish(Dropped{});
		}
	}
};

const Ended *Ticket::poll() const {
	std::lock_guard<std::mutex> lock(state_->mutex);
	return state_->end ? &*state_->end : nullptr;
}

const Ended &Ticket::wait() const {
	std::unique_lock<std::mutex> lock(state_->mutex);
	state_->ready.wait(lock, [&] { return state_->end.has_value(); });
	return *state_->end;
}

const Ended *Ticket::wait_for(std::chrono::milliseconds p_time) const {
	std::unique_lock<std::mutex> lock(state_->mutex);
	return state_->ready.wait_for(lock, p_time, [&] { return state_->end.has_value(); }) ? &*state_->end : nullptr;
}

void Ticket::drop() {
	state_->drop();
}

struct Worker::State {
	struct Entry {
		Job job;
		std::shared_ptr<Ticket::State> ticket;
	};
	enum class Phase {
		Idle,
		Started,
		Failed,
		Stopped,
	};

	Store store;
	Solver solver;
	base::StackThread thread;
	std::once_flag shutdown;
	std::mutex mutex;
	std::condition_variable posted;
	Phase phase = Phase::Idle;
	std::deque<Entry> awaited;
	std::deque<Entry> background;
	Ticket::State *running = nullptr;
	bool can_yield = false;

	explicit State(PetrichorFront p_front) :
			solver(p_front, store) {}

	void run() {
		for (;;) {
			// The job and its captures are called and destroyed outside both locks.
			Entry entry;
			{
				std::unique_lock<std::mutex> lock(mutex);
				posted.wait(lock, [&] { return phase == Phase::Stopped || !awaited.empty() || !background.empty(); });
				if (phase == Phase::Stopped) {
					return;
				}
				can_yield = awaited.empty();
				auto &queue = can_yield ? background : awaited;
				entry = std::move(queue.front());
				queue.pop_front();
				std::lock_guard<std::mutex> guard(entry.ticket->mutex);
				if (entry.ticket->end) {
					continue;
				}
				running = entry.ticket.get();
				running->active = true;
			}

			Bench bench{ solver, store, entry.ticket->stop };
			Ended result = entry.job(bench);

			std::lock_guard<std::mutex> lock(mutex);
			Ticket::State &ticket = *entry.ticket;
			std::lock_guard<std::mutex> guard(ticket.mutex);
			running = nullptr;
			ticket.active = false;
			if (std::holds_alternative<GaveWay>(result)) {
				if (ticket.stop != Stop::Drop) {
					ticket.stop = Stop::No;
					background.push_front(std::move(entry));
					continue;
				}
				result = Dropped{};
			}
			ticket.finish(std::move(result));
		}
	}
};

Worker::Worker(PetrichorFront p_front) :
		state_(std::make_unique<State>(p_front)) {}

Worker::~Worker() {
	stop();
}

Ticket Worker::post(Job p_job, Urgency p_urgency) {
	Ticket ticket;
	ticket.state_ = std::make_shared<Ticket::State>();
	State &state = *state_;
	std::lock_guard<std::mutex> lock(state.mutex);
	if (state.phase == State::Phase::Stopped) {
		ticket.state_->drop();
		return ticket;
	}
	if (state.phase == State::Phase::Idle) {
		const bool started = state.thread.start(PETRICHOR_FRONT_STACK, [](void *p_state) { static_cast<State *>(p_state)->run(); }, &state);
		state.phase = started ? State::Phase::Started : State::Phase::Failed;
	}
	if (state.phase == State::Phase::Failed) {
		ticket.state_->finish(Failed{ "Could not start the front end thread with its required stack" });
		return ticket;
	}
	const bool awaited = p_urgency == Urgency::Awaited;
	(awaited ? state.awaited : state.background).push_back({ std::move(p_job), ticket.state_ });
	if (awaited && state.running && state.can_yield) {
		Stop no = Stop::No;
		state.running->stop.compare_exchange_strong(no, Stop::GiveWay);
	}
	state.posted.notify_one();
	return ticket;
}

void Worker::stop() {
	State &state = *state_;
	std::call_once(state.shutdown, [&] {
		{
			std::lock_guard<std::mutex> lock(state.mutex);
			state.phase = State::Phase::Stopped;
			if (state.running) {
				state.running->drop();
			}
			for (auto *queue : { &state.awaited, &state.background }) {
				for (const State::Entry &entry : *queue) {
					entry.ticket->drop();
				}
			}
			state.posted.notify_one();
		}
		state.thread.join();
		state.awaited.clear();
		state.background.clear();
	});
}

} // namespace petrichor::compiler::front
