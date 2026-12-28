#pragma once

#include "exec/exec.h"
#include "library/value.h"

namespace petrichor {

struct PetInstance;
struct ScriptConnection;
void connect_wait(PetInstance &p_source, const godot::StringName &p_name, uint64_t p_ticket, const exec::TypeRecord &p_payload);
void disconnect_wait(uint64_t p_binding, uint64_t p_ticket);
void disconnect_incoming(const std::vector<std::weak_ptr<ScriptConnection>> &p_incoming);
// The function that the connection calls, or none where it wakes a task.
std::optional<library::Lent> connected_function(const ScriptConnection &p_connection);

std::vector<const exec::TypeRecord *> signal_parameters(const exec::TypeRecord &p_payload);

bool bind_callback(const exec::Image &p_image, uint32_t p_request, const exec::Host::Types &p_types, exec::RequestFn &r_fn, std::string &r_error);

} // namespace petrichor
