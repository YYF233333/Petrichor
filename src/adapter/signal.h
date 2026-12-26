#pragma once

#include "exec/exec.h"

namespace petrichor {

// The engine's signals with a signature and their synchronous targets (§6.3.3–4).
bool bind_signal(const exec::Image &p_image, uint32_t p_request, const exec::Host::Types &p_types, exec::RequestFn &r_fn, std::string &r_error);

} // namespace petrichor
