#include "compiler/base/edit.h"

namespace petrichor::compiler::base {

std::string applied(const std::string &p_text, const std::vector<CheckedEdit> &p_edits) {
	std::string result;
	uint32_t done = 0;
	for (const CheckedEdit &edit : p_edits) {
		result += p_text.substr(done, edit.begin - done) + edit.new_text;
		done = edit.end;
	}
	return result + p_text.substr(done);
}

} // namespace petrichor::compiler::base
