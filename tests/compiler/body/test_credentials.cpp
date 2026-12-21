#include "compiler/body/check.h"
#include "compiler/body/core_e.h"
#include "compiler/body/judgment.h"

#include <type_traits>
#include <utility>

// Pipeline memo §12: each credential is made only by the unit that issues
// it, committed readings only by the solver, and nothing turns the recovery
// representation into the Core-E the lowering takes. Checked when this file
// compiles.

namespace {

namespace body = petrichor::compiler::body;
namespace core_e = petrichor::compiler::body::core_e;

static_assert(!std::is_default_constructible<core_e::NoHoles>::value, "only Builder::finish proves an entry has no hole");
static_assert(!std::is_default_constructible<body::Committed>::value, "only GroupSolver commits a group");
static_assert(!std::is_constructible<body::Round, core_e::Builder &, body::Flow>::value, "only GroupSolver runs a round");
static_assert(!std::is_constructible<core_e::Entry, core_e::RecoveredEntry>::value, "a recovered entry is no Core-E");
static_assert(!std::is_convertible<core_e::RecoveredEntry, core_e::Entry>::value, "a recovered entry is no Core-E");
static_assert(!std::is_constructible<core_e::Program, std::vector<core_e::RecoveredEntry>>::value, "the lowering takes no recovered entry");

static_assert(std::is_trivially_copyable<core_e::Node>::value, "nodes are copied as bytes into the hand-over buffer");

} // namespace
