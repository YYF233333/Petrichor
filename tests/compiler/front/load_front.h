#pragma once

#include "admit/admit.h"
#include "admit/front.h"

#include <filesystem>

namespace petrichor::tests {

// The front end of the Lean library at this path, or null if it does not load. The library
// stays loaded.
PetrichorFront load_front(const std::filesystem::path &p_library);
// The lowering and admission of the same library.
PetrichorAdmit load_admit(const std::filesystem::path &p_library);

} // namespace petrichor::tests
