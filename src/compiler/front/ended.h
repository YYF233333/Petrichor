#pragma once

#include "compiler/snapshot/input.h"

#include <atomic>
#include <cstdint>
#include <string>
#include <variant>
#include <vector>

namespace petrichor::compiler::front {

struct Done {};
struct Needs {
	std::vector<snapshot::SceneModelRequest> inputs;
};
struct Dropped {};
struct GaveWay {};
struct Failed {
	std::string why;
};
using Ended = std::variant<Done, Needs, Dropped, GaveWay, Failed>;

// A stopped call receives empty answers. Discard its result.
enum class Stop : uint8_t {
	No,
	GiveWay,
	Drop,
};
using StopFlag = std::atomic<Stop>;

} // namespace petrichor::compiler::front
