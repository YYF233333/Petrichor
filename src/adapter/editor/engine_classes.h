#pragma once

#include "compiler/snapshot/engine_api.h"

#include <memory>

namespace petrichor {

// The classes that this process's engine has, those of extensions too, from ClassDB. Any
// thread may ask. The first one waits for more than half a second while they are read
// (0.6 s for the 1,000 classes of 4.8's editor), and so does the first one after they have
// been forgotten.
std::shared_ptr<const compiler::snapshot::EngineApiTable> engine_classes();
// Begins to read them on a thread of the engine.
void prepare_engine_classes();
// To be called when an extension comes or goes.
void forget_engine_classes();

} // namespace petrichor
