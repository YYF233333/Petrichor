#pragma once

#include "compiler/base/edit.h"
#include "compiler/syntax/parser.h"

#include <string>
#include <vector>

namespace petrichor::compiler::syntax {

struct FormatResult {
	bool ok = false;
	std::string text; // the formatted text when ok
	std::string error;
};

// Re-lexing must preserve the tokens and the comments apart from trailing whitespace.
FormatResult format(const ParsedFile &p_file);

// The edits that turn `p_source` into `p_formatted`: few, in order, apart,
// each naming the text it replaces (base/edit.h).
std::vector<base::CheckedEdit> format_edits(const std::string &p_source, const std::string &p_formatted);

} // namespace petrichor::compiler::syntax
