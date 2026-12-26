#pragma once

#include <cstdint>
#include <string>
#include <vector>

namespace petrichor::compiler::base {

struct CheckedEdit {
	uint32_t begin = 0;
	uint32_t end = 0;
	std::string old_text;
	std::string new_text;
};

// The text with the edits applied, which are in order and apart.
std::string applied(const std::string &p_text, const std::vector<CheckedEdit> &p_edits);

} // namespace petrichor::compiler::base
