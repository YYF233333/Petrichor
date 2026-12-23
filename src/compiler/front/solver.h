#pragma once

// Works items and files out, in an order that Lean's calls find themselves. Why it ends
// with the same answers in every order, and why a circle that it finds is the program's
// own, is proved in lean/Front/Solve.lean.
//
// To work out an item:
//
//     its result is right in this state         done
//     make the call; it asks for an item that    work that one out first, then make
//       is not worked out                          the call again
//     that item already waits, over others,      the items from there to here are a
//       for this one                               cycle: one call for all of them, whose
//                                                  answers take the place of theirs
//     it asks for an input that only the          the job ends with it (Needs)
//       engine has
//
// Only the first missing thing of a call counts. What the call asks after it follows
// from an empty answer and may be wrong.
//
// A result of an earlier state is right if its input is the same, and if each of its
// questions, in their order, gets the answer that it got: a fact that has not changed
// since (`Facts::since`) without asking, an item once it is right itself. At the first
// other answer the questions after it mean nothing any more, and the call is made again.
//
// While its questions are gone through, an item waits for the one that it has come to, as
// if its call had been made: the answers before are the same, so the call would ask for
// that one too. So a cycle can close there as well. `Result::of_file` is the exception.
//
// All of it goes with loops and an own stack of what waits: a project can have chains of
// thousands of items.

#include "admit/front.h"
#include "compiler/front/answer.h"
#include "compiler/front/input.h"
#include "compiler/front/store.h"

#include <atomic>
#include <cstdint>
#include <optional>
#include <string>
#include <unordered_set>
#include <variant>
#include <vector>

namespace petrichor::compiler::front {

struct Done {};
// Nothing is wrong, but these have to be fetched first, by a thread of the engine. There
// can be more after them.
struct Needs {
	std::vector<snapshot::InputRequest> inputs;
};
// The flag said Drop, or GiveWay. What was worked out until then is kept.
struct Dropped {};
struct GaveWay {};
// A mistake of the compiler: a status other than DONE, or a result that cannot be read.
struct Failed {
	std::string why;
};
using Ended = std::variant<Done, Needs, Dropped, GaveWay, Failed>;

// Whether work is to end before it is done. The solver looks at it in every question of
// a call: once it is set, every answer is empty and the result of the call is not kept.
enum class Stop : uint8_t {
	No,
	GiveWay, // Somebody waits for other work (worker.h).
	Drop, // Nobody needs this work any more.
};
using StopFlag = std::atomic<Stop>;

// One state of the project, and the results so far. Not for several threads at once: the
// worker (worker.h) has the only one.
class Solver {
public:
	Solver(PetrichorFront p_front, Store &r_store) :
			front_(p_front), store_(&r_store) {}

	// Both have to live until the next state is set.
	void set_state(const Facts &p_facts, const Inputs &p_inputs);

	// Each returns when all of it is in the store, or tells why it is not. It goes through
	// the whole list also where one of it needs an input, so that `Needs` has as many as
	// can be told at once.
	Ended items(const std::vector<wire::Item> &p_items, const StopFlag &p_stop);
	// `Inputs::heads` of all files before the first file. The summaries in the result of a
	// file become the results of its `body` items (Result::of_file). An item that is right
	// in this state already keeps its result: something that the file asked for may rest
	// on it.
	Ended files(const std::vector<uint32_t> &p_files, const StopFlag &p_stop);
	Ended saved(const std::vector<std::optional<uint32_t>> &p_files, const StopFlag &p_stop);
	// The answer is not kept.
	Ended probe(const wire::Bytes &p_input, const StopFlag &p_stop, wire::Bytes &r_answer);
	Ended texts(const wire::Bytes &p_input, const StopFlag &p_stop, wire::Bytes &r_answer);
	// The program of a file, or what keeps it from having one (PETRICHOR_FRONT_UNIT). To be
	// asked after `files`.
	Ended unit(uint32_t p_file, const StopFlag &p_stop, wire::Bytes &r_answer);

	// For tests and measurements.
	struct Counts {
		uint64_t calls = 0; // Those that ran to their end.
		uint64_t given_up = 0; // Those that had to wait for an item.
		uint64_t questions = 0;
		uint64_t reused = 0; // Results that were right without a call.
		// Bodies that a call for the item and the call for the file have both checked.
		uint64_t bodies_twice = 0;
	};
	const Counts &counts() const { return counts_; }
	// Also asks each question of which `Facts::since` says that its answer is still the
	// same. If the answer is another, the work ends as Failed and names the question.
	// Nothing else would tell of such a mistake: the results would only be of an older
	// state.
	void distrust_since() { distrust_since_ = true; }

private:
	class Run;
	PetrichorFront front_;
	Store *store_;
	const Facts *facts_ = nullptr;
	const Inputs *inputs_ = nullptr;
	Counts counts_;
	uint64_t body_revision_ = 0;
	std::unordered_set<wire::Bytes, Store::BytesHash> called_bodies_;
	bool distrust_since_ = false;
};

} // namespace petrichor::compiler::front
