#pragma once

#include "exec/exec.h"
#include "exec/sigma.h"

#include <godot_cpp/variant/string_name.hpp>
#include <godot_cpp/variant/variant.hpp>

#include <cstdint>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

// The requests on the engine's classes and on the autoloads: engine.* and
// autoload.* of src/ops/library.e, but for those that end in a task.

namespace petrichor {

// What this Godot's ClassDB says of its methods, signals and classes.
class GodotFacts final : public exec::EngineFacts {
public:
	std::optional<Method> method(std::string_view p_class_dot_method, std::string &r_type) const override;
	std::optional<std::string> signal_payload(std::string_view p_class_dot_signal) const override;
	bool derives(std::string_view p_class, std::string_view p_base) const override;
	bool binds(const std::string &p_name) const override;
};

// "Class.member".
std::pair<godot::StringName, godot::StringName> split_member(std::string_view p_class_dot_member);

bool is_engine_row(const std::string &p_name);
bool bind_engine(const exec::Image &p_image, uint32_t p_request, exec::RequestFn &r_fn, std::string &r_error);

// The node that the engine names as the autoload, or none (spec §6.6.2 第 4 点).
void set_autoload(const godot::StringName &p_name, const godot::Variant &p_node);

// Drops the engine's values that the rows keep, while the engine is still there.
void clear_engine();

// An object that is the receiver of a call into the engine or out of it, for as
// long as the call runs. engine.free refuses it: the engine itself looks only
// in debug builds (spec §6.2 第 3 点).
class Lending {
	exec::Thread &thread;
	const exec::Thread::Lent entry;

public:
	Lending(exec::Thread &p_thread, uint64_t p_object) :
			thread(p_thread), entry{ p_object, p_thread.lent } {
		thread.lent = &entry;
	}
	~Lending() { thread.lent = entry.outer; }
	Lending(const Lending &) = delete;
	Lending &operator=(const Lending &) = delete;
};

} // namespace petrichor
