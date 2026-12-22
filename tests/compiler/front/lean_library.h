#pragma once

#include "admit/front.h"

namespace petrichor::tests {

// The front end of the Lean library that PETRICHOR_LEAN_LIBRARY names, or null
// (`scons lean_library` builds it).
PetrichorFront lean_front();

} // namespace petrichor::tests
