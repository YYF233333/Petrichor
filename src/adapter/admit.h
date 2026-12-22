#pragma once

#include "admit/front.h"

#include <cstddef>
#include <cstdint>
#include <string>
#include <vector>

namespace petrichor {

// Lowers Core-E text, admits the lowering and encodes it in this process,
// with the Lean library that the build puts beside the extension (src/admit),
// loaded at the first call: the artifact, or false with Lean's reason or why
// the library did not load.
bool admit_core_e(const uint8_t *p_text, size_t p_size, std::vector<uint8_t> &r_artifact, std::string &r_error);

// The front end's call (admit/front.h) in the same library, or null and why it did not
// load.
PetrichorFront lean_front(std::string &r_error);

} // namespace petrichor
