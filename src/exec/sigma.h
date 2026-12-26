#pragma once

#include "exec/exec.h"
#include "ops/ops.h"

#include <optional>
#include <string>
#include <string_view>
#include <vector>

namespace petrichor::exec {

// What the running engine says of the names that the run time's Σ lines read
// (spec §8.2.2), which a program's own text cannot vouch for.
class EngineFacts {
public:
	virtual ~EngineFacts() = default;
	// The types of a method, for ops::engine_sigma_line. One that takes any
	// number of arguments has an Array of them last.
	struct Method {
		std::vector<ops::EngineType> operands; // The receiver first, unless it is static.
		std::optional<ops::EngineType> result;
		bool is_static = false;
		bool variadic = false;
	};
	// None where the engine has no such method or it takes or gives a type
	// whose values do not cross, which `r_type` then names.
	virtual std::optional<Method> method(std::string_view p_class_dot_method, std::string &r_type) const = 0;
	// The P of the Ticket[P] that a wait for Class.signal gives, "()" for a
	// signal without arguments; none where the engine has no such signal or
	// its arguments have no such type.
	virtual std::optional<std::string> signal_payload(std::string_view p_class_dot_signal) const = 0;
	// Whether the engine's class `p_class` derives from `p_base`.
	virtual bool derives(std::string_view p_class, std::string_view p_base) const = 0;
	// Whether the host has the row `p_name` from another table than ops.txt,
	// and compares its line when it binds it.
	virtual bool binds(const std::string &p_name) const { return false; }
};

// Whether the program's Σ is the run time's, src/ops/ops.txt: each storage
// family and request is the line that the run time makes for its name (one
// that takes types the host compares when it binds the row), a
// program that calls declares the call key, and an engine class that the
// program declares with a base derives from it. Else `r_error` names the line
// that differs.
bool check_sigma(const Image &p_image, const EngineFacts &p_engine, std::string &r_error);

} // namespace petrichor::exec
