#pragma once

// The thread on which the front end works: parsing, outlines, items, files and the
// admission of their programs. It has the stack that Lean's calls need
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
// What the thread that gets `Needs` does:
//
// - The main thread fetches them, puts them into the InputStore and posts the job
//   again, until it is done.
// - Any other thread, such as one that loads resources in the background, fetches
//   nothing: the class may be one that this very thread is loading. It hands the list to
//   the main thread's message queue and goes on without waiting for an answer. Its script
//   gets the last program that was published for it, or else none, and says why.
//   - If the main thread is free, it fetches them at its next flush, posts the job
//     again and publishes the program into the same script.
//   - If the main thread itself waits for that load, the load ends first, since it
//     waits for nothing but the worker. Then the main thread goes on and does the same.
//   The loading thread cannot tell the two cases apart and does not have to. The main
//   thread flushes its queue while it waits in load_threaded_get(), but not in every
//   wait for a loader (core/io/resource_loader.cpp:953-981, 1078-1089 at ed1daf0), so a
//   wait for its answer could last for ever.
//
// **At the end** `stop()` sets the flag of every job and joins the thread. Only then can
// the Lean library be unloaded. A thread is never killed.

#include "compiler/front/solver.h"

#include <atomic>
#include <cstdint>
#include <functional>
#include <memory>

namespace petrichor::compiler::front {

// What a job gets to work with, on the worker's thread.
struct Bench {
	Solver &solver;
	Store &store;
	// To be looked at in every loop that can last.
	const std::atomic<bool> &drop;
};
using Job = std::function<Ended(Bench &)>;

// A job that has been posted. Whoever lets go of it does not stop it: that is `drop`.
class Ticket {
public:
	// Its result, or null while it waits or runs. For whoever asks at every frame, as the
	// diagnostics do while somebody types.
	const Ended *poll() const;
	// Waits for its end. Never on the worker's own thread.
	const Ended &wait() const;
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

	// Any thread may post. Jobs that somebody waits for go before the others, and among
	// equals the first posted goes first. A job that is running is not interrupted by one
	// that is posted.
	enum class Urgency : uint8_t {
		Awaited,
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
