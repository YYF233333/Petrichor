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

// Where a diagnostic points: a range of one version of a file's text, named by
// the fingerprint of that text. A diagnostic kept past that version is shown
// only while the file's text still has this fingerprint; results that outlive
// edits (function bodies, target architecture §8.1) keep their diagnostics
// relative to a BodyId and turn them into Locations when they are shown, which
// the stages that own such results define, not this header.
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

// Diagnostics in the order they are shown: by file path, then by offset, then
// by message (target architecture §8.6 step 6; §9 row 10). Never by the order
// in which threads produced them.
void sort_for_output(const PathTable &p_paths, std::vector<Diagnostic> &r_diagnostics);

} // namespace petrichor::compiler::base
