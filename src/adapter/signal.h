#pragma once

#include "exec/exec.h"
#include "library/value.h"

#include <functional>
#include <memory>
#include <optional>
#include <vector>

namespace petrichor {

struct PetInstance;
struct ScriptConnection;

struct ConnectionList {
	std::shared_ptr<ScriptConnection> head;
	ScriptConnection *tail = nullptr;

	ConnectionList() = default;
	ConnectionList(const ConnectionList &) = delete;
	ConnectionList &operator=(const ConnectionList &) = delete;
	~ConnectionList() { clear(); }

	bool empty() const { return !head; }
	void push_back(std::shared_ptr<ScriptConnection> p_conn);
	std::shared_ptr<ScriptConnection> unlink(ScriptConnection *p_conn);
	std::vector<std::shared_ptr<ScriptConnection>> take_all();
	void clear();
};

std::shared_ptr<ScriptConnection> connect_wait(PetInstance &p_source, const godot::StringName &p_name, uint64_t p_ticket, const exec::TypeRecord &p_payload);
void disconnect_wait(uint64_t p_binding, const std::weak_ptr<ScriptConnection> &p_conn);
void disconnect_one_incoming(const std::weak_ptr<ScriptConnection> &p_incoming);
void each_connection(const ConnectionList &p_list, const std::function<void(const ScriptConnection &)> &p_visit);
std::vector<std::shared_ptr<ScriptConnection>> partition_connections(ConnectionList &p_list, const std::function<bool(const ScriptConnection &)> &p_remove);
// The function that the connection calls, or none where it wakes a task.
std::optional<library::Lent> connected_function(const ScriptConnection &p_connection);

std::vector<const exec::TypeRecord *> signal_parameters(const exec::TypeRecord &p_payload);

bool bind_callback(const exec::Image &p_image, uint32_t p_request, const exec::Host::Types &p_types, exec::RequestFn &r_fn, std::string &r_error);

} // namespace petrichor
