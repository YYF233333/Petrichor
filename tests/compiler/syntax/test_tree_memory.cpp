#include "base/support.h"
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

} // namespace

// B1's memory criterion (rewrite plan B1; open.md §3): the bytes per source
// byte, which the design put at about 3 for tokens and tree together. The
// bound only keeps a regression from passing unseen.
TEST_CASE("the parse of a file keeps a few bytes per byte of its source") {
	// Tables that the parser fills on its first use are not the file's.
	Tables warm_tables;
	syntax::parse(warm_tables.file("res://warm.pet"), base::SourceText::make("var x := 1\n"));

	Measured fresh;
	for (const SourceFile &source : real_code_sources()) {
		fresh.add(source);
	}
	REQUIRE(fresh.files > 20);
	MESSAGE("The scripts of the syntax inputs and the benchmark: ", fresh.report());
	CHECK(fresh.live < 32 * int64_t(fresh.source_bytes));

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
		MESSAGE("The corpus: ", all.report());
		MESSAGE("Its largest script: ", one.report());
	}
}

#endif

} // namespace petrichor::tests
