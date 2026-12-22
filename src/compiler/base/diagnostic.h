#pragma once

// Diagnostics, as far as the syntax layer and the global name table need
// them, and the proof that an error has been reported (target architecture
// §14 "错误类型凭诊断构造").

#include "compiler/base/fingerprint.h"
#include "compiler/base/source.h"

#include <cstdint>
#include <optional>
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

// A compile error, warning or hint (spec §1.4, §8.4). Its message is complete
// English text, as the old compiler's are; it cites no spec section (the
// check in tools/check_cpp.py). Line and column are not stored: they follow
// from the location and the text (source.h LineTable).
//
// Fixes are not here yet: they are data (kind, node, arguments) whose edits are
// computed against the CST when requested (decision 2.11), and the first stage
// that offers one adds them (B4). No B1 diagnostic has a fix.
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

// Proof that an error diagnostic has been reported. Only a DiagnosticSink
// makes one, and only for a diagnostic of severity Error that it has kept, so
// whatever requires an ErrorReported (types::TypeTable::error()) exists only
// after its error has been reported. Copies are free and prove the same.
// There is no default, no conversion from bool, and no way to make one from
// stored data. A result reused from an earlier product needs no new proof:
// the error types in it were made with the proof of its own diagnostics,
// which travel with it.
class ErrorReported {
public:
	ErrorReported(const ErrorReported &) = default;
	ErrorReported &operator=(const ErrorReported &) = default;

private:
	friend class DiagnosticSink;
	// User-provided, so that the class is no aggregate and `ErrorReported{}`
	// does not compile outside the sink (C++17 aggregate rules).
	ErrorReported() {}
};

// Where a stage puts its diagnostics. One sink belongs to one product (a
// parse, an outline, a name table, later a declaration or a body), so that
// the diagnostics travel with the product and are reported again whenever the
// product is reused. Not thread-safe: a product is made on one thread.
// Nothing stops code from making a sink whose diagnostics nobody shows and
// taking a proof from it: the proof makes "an error type without a
// diagnostic" something code must write on purpose, which review catches,
// not something the type system rules out.
class DiagnosticSink {
public:
	ErrorReported error(Location p_location, std::string p_message, std::vector<Related> p_related = {}, std::string p_code = {});
	void warning(Location p_location, std::string p_name, std::string p_message);
	void hint(Location p_location, std::string p_name, std::string p_message);
	// Keeps a diagnostic of an earlier product that is reused.
	void report(Diagnostic p_diagnostic);

	const std::vector<Diagnostic> &diagnostics() const { return diagnostics_; }
	std::vector<Diagnostic> take() { return std::move(diagnostics_); }
	bool has_errors() const { return error_count_ != 0; }
	// Proof that the sink holds an error, for a product that keeps its
	// diagnostics and vouches for the errors they explain
	// (syntax::ParsedFile::error).
	std::optional<ErrorReported> reported() const;

private:
	std::vector<Diagnostic> diagnostics_;
	uint32_t error_count_ = 0;
};

// Diagnostics in the order they are shown: by file path, then by offset, then
// by message (target architecture §8.6 step 6; §9 row 10). Never by the order
// in which threads produced them.
void sort_for_output(const PathTable &p_paths, std::vector<Diagnostic> &r_diagnostics);

} // namespace petrichor::compiler::base
