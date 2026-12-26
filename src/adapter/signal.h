#pragma once

#include "exec/exec.h"

namespace petrichor {

struct ScriptConnection;
void disconnect_incoming(const std::vector<std::weak_ptr<ScriptConnection>> &p_incoming);

std::vector<const exec::TypeRecord *> signal_parameters(const exec::TypeRecord &p_payload);

bool bind_callback(const exec::Image &p_image, uint32_t p_request, const exec::Host::Types &p_types, exec::RequestFn &r_fn, std::string &r_error);

} // namespace petrichor
