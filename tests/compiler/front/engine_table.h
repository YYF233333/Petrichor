#pragma once

#include "compiler/snapshot/engine_api.h"

#include <memory>

namespace petrichor::tests {

// The classes of the engine that the tests are built for, from its extension API
// (engine_api.py). The editor has them from ClassDB, which also knows the classes of
// extensions.
std::shared_ptr<const compiler::snapshot::EngineApiTable> engine_table();

} // namespace petrichor::tests
