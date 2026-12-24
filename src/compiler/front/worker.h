#pragma once

// The thread on which the editor checks scripts, scenes and resources.
// It has the stack that Lean's calls need
// (PETRICHOR_FRONT_STACK), and the store. One thread does one job after another.
//
// **It waits for nobody.** It asks the engine for nothing, reads no file, and takes no
// lock that a thread holds while it is in the engine. So whoever waits for a job gets it
// back, the engine's main thread too, whatever that thread holds.
//
// **A job that lacks an input of the engine ends**, with the list of what it needs
// (`Needs`). Only a thread of the engine can fetch them, and it does so between two
// jobs, when it holds no lock of the front end. To fetch the members of a GDScript class
// the engine may load scripts of this language, which posts a new job: that one can run,
// because the first has ended.
//
// The main thread fetches the requested inputs, puts them into the InputStore and
// posts the job again.
//
// **A long job in the background does not make the main thread wait.** When a job is
// posted that somebody waits for, a background job that runs gives way at its next
// question. Its results until then stay in the store. The worker does the other job, and
// then runs the background job again from its start, which finds them there. The longest
// wait is one call that asks nothing.
//
// **At the end** `stop()` sets the flag of every job and joins the thread. Only then can
// the Lean library be unloaded. A thread is never killed.

#include "compiler/front/solver.h"

#include <chrono>
#include <cstdint>
#include <functional>
#include <memory>

namespace petrichor::compiler::front {

// What a job gets to work with, on the worker's thread.
struct Bench {
	Solver &solver;
	Store &store;
	// To be looked at in every loop that can last. A job that finds it set ends as Dropped
	// or GaveWay, as it says.
	const StopFlag &stop;
};
// It can be run more than once, from its start: after it gave way. So it keeps nothing of
// one run but what is in the store.
using Job = std::function<Ended(Bench &)>;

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
	explicit Worker(PetrichorFront p_front);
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
