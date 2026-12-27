#pragma once

// Return Needs before the main thread requests a scene. Loading it can enqueue another job.
// Background work can yield to a foreground request once the current Lean call returns.

#include "compiler/front/ended.h"

#include <chrono>
#include <cstdint>
#include <functional>
#include <memory>

namespace petrichor::compiler::front {

// Jobs that give way restart from the beginning.
using Job = std::function<Ended(const StopFlag &)>;

// A job that has been posted. Whoever lets go of it does not stop it: that is `drop`.
class Ticket {
public:
	// Its result, or null while it waits, runs, or has given way. Never GaveWay. For
	// whoever asks at every frame, as the diagnostics do while somebody types.
	const Ended *poll() const;
	// Waits for its end. Never on the worker's own thread.
	const Ended &wait() const;
	// Waits no longer than this, and gives null if it has not ended.
	const Ended *wait_for(std::chrono::milliseconds p_time) const;
	// Nobody needs it any more. It ends soon, as Dropped, or as it would have if it was
	// nearly done.
	void drop();

private:
	friend class Worker;
	struct State;
	std::shared_ptr<State> state_;
};

class Worker {
public:
	// The thread starts with the first job. If it cannot get its stack, every job ends as
	// Failed and says so.
	Worker();
	~Worker(); // stop()
	Worker(const Worker &) = delete;
	Worker &operator=(const Worker &) = delete;

	// Any thread may post. Among equals the first posted goes first.
	enum class Urgency : uint8_t {
		Awaited, // Goes before every job in the background, which gives way to it.
		Background,
	};
	Ticket post(Job p_job, Urgency p_urgency);
	// Drops every job and waits until the thread has ended. A job that is posted later
	// ends as Dropped at once.
	void stop();

private:
	struct State;
	std::unique_ptr<State> state_;
};

} // namespace petrichor::compiler::front
