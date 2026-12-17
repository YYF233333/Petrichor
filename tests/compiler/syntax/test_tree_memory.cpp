// One of the two tests of the new pipeline that include the old compiler
// (chunks.md §1): it measures the old parser beside the new with the same
// counter, so that the two figures compare.

#include "base/support.h"
#include "compiler/parser.h"
#include "compiler/syntax/parser.h"
#include "doctest.h"

#include <cstdint>
#include <cstdio>
#include <string>
#include <vector>

namespace petrichor::tests {

#ifndef ASAN_ENABLED

namespace {

std::string fixed(double p_value) {
	char text[32];
	std::snprintf(text, sizeof(text), "%.2f", p_value);
	return text;
}

std::string per_byte(int64_t p_bytes, size_t p_source_bytes) {
	return fixed(double(p_bytes) / double(p_source_bytes ? p_source_bytes : 1));
}

// What the new parser keeps of each file, counted two ways: the bytes that
// operator new gave out during parse() and that the result still holds, and
// what the result says it owns (parser.h ParsedFile::heap_bytes()).
struct Measured {
	size_t files = 0;
	size_t source_bytes = 0;
	int64_t live = 0;
	size_t heap = 0;
	size_t tokens = 0;
	size_t tree = 0;
	size_t lines = 0;
	// The file with the most live bytes per source byte.
	std::string worst_path;
	double worst = 0;

	void add(const SourceFile &p_source) {
		Tables tables;
		const base::FileId file = tables.file(p_source.path);
		const std::shared_ptr<const base::SourceText> text = base::SourceText::make(p_source.text);
		const int64_t before = int64_t(live_bytes());
		const std::shared_ptr<const syntax::ParsedFile> parsed = syntax::parse(file, text);
		const int64_t kept = int64_t(live_bytes()) - before;
		files++;
		source_bytes += p_source.text.size();
		live += kept;
		heap += parsed->heap_bytes();
		tokens += parsed->tokens.heap_bytes();
		tree += parsed->tree.heap_bytes();
		lines += parsed->lines.heap_bytes();
		const double ratio = double(kept) / double(p_source.text.empty() ? 1 : p_source.text.size());
		if (ratio > worst) {
			worst = ratio;
			worst_path = p_source.path;
		}
	}

	std::string report() const {
		return std::to_string(files) + " files, " + std::to_string(source_bytes) + " bytes: per source byte " + per_byte(live, source_bytes) + " live, " + per_byte(int64_t(heap), source_bytes) + " owned (tokens " + per_byte(int64_t(tokens), source_bytes) + ", tree " + per_byte(int64_t(tree), source_bytes) + ", line table " + per_byte(int64_t(lines), source_bytes) + "); most live per byte " + fixed(worst) + " in " + worst_path;
	}
};

// What the old parse() keeps of a file: its ClassDecl, whose SourceFile holds
// a copy of the text.
int64_t old_kept(const SourceFile &p_source) {
	const std::string text = p_source.text;
	const int64_t before = int64_t(live_bytes());
	std::vector<compiler::Diagnostic> errors;
	const compiler::ClassDecl parsed = compiler::parse(text, errors);
	return int64_t(live_bytes()) - before;
}

} // namespace

// B1's memory criterion (rewrite plan B1; open.md §3): the bytes per source
// byte, which the design put at about 3 for tokens and tree together and the
// old parser at 147 or 200 by two earlier counts. The bound only keeps a
// regression from passing unseen.
TEST_CASE("the parse of a file keeps a few bytes per byte of its source, measured beside the old parser's") {
	// Tables that either parser fills on its first use are not the file's.
	Tables warm_tables;
	syntax::parse(warm_tables.file("res://warm.pet"), base::SourceText::make("var x := 1\n"));
	old_kept({ "res://warm.pet", "var x := 1\n" });

	Measured fresh;
	int64_t old_live = 0;
	for (const SourceFile &source : engine_test_sources()) {
		if (source.path.rfind("tests/engine/", 0) != 0) {
			continue;
		}
		fresh.add(source);
		old_live += old_kept(source);
	}
	REQUIRE(fresh.files > 20);
	MESSAGE("The engine tests' scripts, new parser: ", fresh.report());
	MESSAGE("The same, old parser: per source byte ", per_byte(old_live, fresh.source_bytes), " live, ", per_byte(old_live - int64_t(fresh.source_bytes), fresh.source_bytes), " without its copy of the text.");
	CHECK(fresh.live < 32 * int64_t(fresh.source_bytes));

	// The corpus, when given, without the old parser, which needs about 1 GB
	// for its largest file (EraLife's 7 MB script) and would pass the test
	// binary's limit.
	const std::vector<SourceFile> corpus = corpus_sources();
	if (!corpus.empty()) {
		Measured all;
		const SourceFile *largest = &corpus[0];
		for (const SourceFile &source : corpus) {
			all.add(source);
			if (source.text.size() > largest->text.size()) {
				largest = &source;
			}
		}
		Measured one;
		one.add(*largest);
		MESSAGE("The corpus, new parser: ", all.report());
		MESSAGE("Its largest script, new parser: ", one.report());
	}
}

#endif

} // namespace petrichor::tests
