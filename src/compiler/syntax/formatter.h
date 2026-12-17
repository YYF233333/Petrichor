#pragma once

// The formatter (spec §13.2): reads only S1 (target architecture §6 table).

#include "compiler/base/edit.h"
#include "compiler/syntax/parser.h"

#include <string>
#include <vector>

namespace petrichor::compiler::syntax {

struct FormatResult {
	bool ok = false;
	std::string text; // the formatted text when ok
	// Why it was left as it is, when not ok: "The file has syntax errors."
	// or "Formatting would change the code at line N, so it is left as it is."
	// (old formatter.cpp:515-523, 466-510).
	std::string error;
};

// The rules are the old formatter's (src/compiler/formatter.cpp), pinned by
// tests/compiler/test_formatter.cpp. It reads tokens and the tree's absence of
// errors; the tree's structure it may use where the old one scanned tokens
// (statement heads, lambda blocks), with the same result. It refuses a file
// with syntax errors, and lexes its own output again: tokens and their texts
// must be equal, and comments equal after trailing spaces and tabs, or it
// refuses.
FormatResult format(const ParsedFile &p_file);

// The edits that turn `p_source` into `p_formatted`: few, in order, apart,
// each naming the text it replaces (base/edit.h).
std::vector<base::CheckedEdit> format_edits(const std::string &p_source, const std::string &p_formatted);

} // namespace petrichor::compiler::syntax
