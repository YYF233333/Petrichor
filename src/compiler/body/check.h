#pragma once

// The function body check: from a body's syntax to Core-E and its side
// tables (pipeline memo §3 table, rows 4 and 5; §5). One entry point; inside
// it, two things that do not mix:
// - typing solves typing groups (judgment.h) and commits one reading per
//   node;
// - the assembly walks the body in the evaluation order of spec chapter 4
//   and places the committed fragments. Evaluation order is written there
//   and nowhere else (pipeline memo §9).
// Flow facts move with the assembly and merge where branches meet; the
// groups read them.
//
// A check is a function of its inputs: the body's syntax, what it reads of
// the declaration half (declarations.h), the build mode. It runs on one
// thread and keeps nothing between runs. Where nesting is deep, its
// recursive steps continue on a new stack segment rather than refuse legal
// code (pipeline memo §12; base/stack.h).

#include "compiler/base/decl_id.h"
#include "compiler/base/diagnostic.h"
#include "compiler/base/fingerprint.h"
#include "compiler/body/core_e.h"
#include "compiler/body/declarations.h"
#include "compiler/body/facts.h"
#include "compiler/outline/outline.h"
#include "compiler/syntax/parser.h"
#include "compiler/types/type.h"

#include <cstdint>
#include <optional>
#include <string>
#include <variant>
#include <vector>

namespace petrichor::compiler::body {

// Spec §4.1.1 第 3 项: what `assert` and `breakpoint` become.
enum class BuildMode : uint8_t {
	Editor,
	Debug,
	Release,
};

// A diagnostic of a body, placed by tokens counted from the first of the
// body it is in, so that it holds while that body's fingerprint does and is
// turned into a base::Location against the text at hand when shown
// (base/diagnostic.h). Rounds report through base::DiagnosticSink, the only
// maker of base::ErrorReported, against the text being checked; the check
// turns what its committed rounds reported into this form when it ends.
struct BodyDiagnostic {
	base::Severity severity = base::Severity::Error;
	uint32_t body = 0; // which of the entry's bodies (core_e::EntryHead::bodies)
	uint32_t first_token = 0;
	uint32_t end_token = 0;
	std::string message;
	std::string warning; // a warning's name, as base::Diagnostic::warning
};

struct BodyInput {
	const syntax::ParsedFile *file = nullptr;
	const outline::Outline *outline = nullptr;
	uint32_t body = 0; // index into outline->bodies
	BuildMode mode = BuildMode::Editor;
};

// A checked body: Core-E without holes, or the recovery representation;
// the side tables; diagnostics; what it read. The fingerprint is of the
// body's own (outline.h BodyRef::fingerprint), the build mode and every
// answer it read: equal fingerprints, equal results.
struct CheckedBody {
	base::BodyId body;
	base::Fingerprint fingerprint;
	std::variant<core_e::Entry, core_e::RecoveredEntry> code;
	BodyFacts facts;
	std::vector<BodyDiagnostic> diagnostics; // by body, then in the order of their tokens, then messages
	BodyDeps deps;
};

// A check gives a checked body, or names the declaration it waits for.
using CheckOutcome = std::variant<CheckedBody, Waiting>;

// Checks one function body, accessor, or initializer. A function's
// parameter defaults are checked with its body, as they are code of its
// entry (spec §8.2.1 item 3).
CheckOutcome check_body(const BodyInput &p_input, Declarations &p_declarations, types::TypeTable &p_types, base::ProjectTables &p_tables);

// The entries of a class that no single body is (spec §8.1.2): first the
// zero-argument creation (spec §5.1.2), which runs the ordinary instance
// initializers in declaration order and `_init`; then a host bridge per
// function that overrides an engine virtual, which the host enters by its own
// sync(i). Each initializer's own entry is its body's, from check_body. What
// is wrong with the class as a whole is reported here, at its declarations:
// an entry it keeps from being made is a hole with that error's proof.
struct ClassEntries {
	std::vector<std::variant<core_e::Entry, core_e::RecoveredEntry>> entries;
	std::vector<base::Diagnostic> diagnostics;
	BodyDeps deps;
};
std::variant<ClassEntries, Waiting> class_entries(const syntax::ParsedFile &p_file, const outline::Outline &p_outline, uint32_t p_class_decl, Declarations &p_declarations, types::TypeTable &p_types, base::ProjectTables &p_tables);

} // namespace petrichor::compiler::body
