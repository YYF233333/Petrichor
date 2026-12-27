#pragma once

// How work of the front end ends, and how it is told to end before it is done.

#include "compiler/snapshot/input.h"

#include <atomic>
#include <cstdint>
#include <string>
#include <variant>
#include <vector>

namespace petrichor::compiler::front {

struct Done {};
// Nothing is wrong, but these have to be fetched first, by a thread of the engine. There
// can be more after them.
struct Needs {
	std::vector<snapshot::InputRequest> inputs;
};
// The flag said Drop, or GiveWay.
struct Dropped {};
struct GaveWay {};
// A mistake of the compiler: a status other than DONE, or a result that cannot be read.
struct Failed {
	std::string why;
};
using Ended = std::variant<Done, Needs, Dropped, GaveWay, Failed>;

// Whether work is to end before it is done. Once it is set, every answer to a question of a
// call is empty, and the result of the call is not kept.
enum class Stop : uint8_t {
	No,
	GiveWay, // Somebody waits for other work (worker.h).
	Drop, // Nobody needs this work any more.
};
using StopFlag = std::atomic<Stop>;

} // namespace petrichor::compiler::front
