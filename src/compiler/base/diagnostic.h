#pragma once

#include "compiler/base/fingerprint.h"
#include "compiler/base/source.h"

#include <cstdint>
#include <string>
#include <vector>

namespace petrichor::compiler::base {

enum class Severity : uint8_t {
	Error,
	Warning,
	Hint,
};

struct Location {
	FileId file;
	Fingerprint text;
	Span span;
};

// A further place a diagnostic names, such as the other declaration of a
// duplicate class_name (spec §4.1), with what it is. An entry in the project settings
// has no file here, and the message names it.
struct Related {
	Location location;
	std::string message;
};

// Line and column follow from the location and source text (LineTable).
struct Diagnostic {
	Severity severity = Severity::Error;
	Location location;
	std::string message;
	// A warning's or hint's name, which @warning_ignore takes (spec §2.3);
	// empty for an error.
	std::string warning;
	// What kind of error it is, by which tests name it; empty where the stage
	// has no names for its errors.
	std::string code;
	std::vector<Related> related;
};

} // namespace petrichor::compiler::base
