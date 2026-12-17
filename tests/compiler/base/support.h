#pragma once

// What the tests of every B1 chunk share. Not the old tests/compiler/helpers.h,
// which includes the old compiler: tests of the new pipeline include this and
// the new headers only (the outline's alignment test and the tree's memory
// test, which compare with the old parser, are the two exceptions, chunks.md).

#include "compiler/base/decl_id.h"
#include "compiler/base/source.h"
#include "compiler/syntax/parser.h"

#include <cstdint>
#include <memory>
#include <string>
#include <vector>

namespace petrichor::tests {

namespace base = compiler::base;
namespace syntax = compiler::syntax;

// Defined in test_main.cpp: bytes operator new has given out and not freed;
// 0 under the sanitizers, whose operator new it does not replace (so memory
// tests skip themselves there).
size_t live_bytes();

// The mutation settings of `--fuzz=seed:count` (test_main.cpp passes them to
// both the old helpers and these). count 0 unless the flag is given; CI gives
// 1:40 under the sanitizers (.github/workflows/ci.yml:59).
struct FuzzSettings {
	uint64_t seed = 0;
	int count = 0;
};
void set_fuzz(FuzzSettings p_settings);
FuzzSettings fuzz_settings();

struct SourceFile {
	std::string path; // as given: a repository path or a corpus path
	std::string text;
};
// Every .pet under tests/engine (298 at d2fa731e) and benchmarks/project,
// read from the working directory, which is the repository's root when the
// tests run (as tests/compiler/test_conventions.cpp reads them). Sorted by
// path.
std::vector<SourceFile> engine_test_sources();
// Every .pet under the directory named by the environment variable
// PETRICHOR_CORPUS_DIR, recursively; empty when it is not set. The corpus
// runs of B1's criteria set it; CI does not.
std::vector<SourceFile> corpus_sources();

// A project's interners for one test.
struct Tables {
	base::ProjectTables tables;

	base::FileId file(const std::string &p_path) { return tables.paths.intern(p_path); }
	base::NameId name(const std::string &p_name) { return tables.names.intern(p_name); }
};

// Parses `p_text` as the file `p_path` ("res://test.pet" by default).
std::shared_ptr<const syntax::ParsedFile> parse_text(Tables &r_tables, const std::string &p_text, const std::string &p_path = "res://test.pet");

// "line:column: message" for each diagnostic, columns in code points: the form
// the old tests compare (helpers errors_of()), so that ported expectations
// keep their text.
std::vector<std::string> diagnostic_lines(const syntax::ParsedFile &p_file);

} // namespace petrichor::tests
