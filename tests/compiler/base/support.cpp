// getenv() is what reads the corpus's directory here, without the warning
// MSVC gives in favour of its own _dupenv_s().
#define _CRT_SECURE_NO_WARNINGS

#include "base/support.h"

#include "doctest.h"

#include <algorithm>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <sstream>
#include <system_error>

namespace petrichor::tests {

static FuzzSettings fuzz_given;

void set_fuzz(FuzzSettings p_settings) {
	fuzz_given = p_settings;
}

FuzzSettings fuzz_settings() {
	return fuzz_given;
}

// Without exceptions, the error_code overloads, which end no run on an
// unreadable directory.
static void add_sources(const std::filesystem::path &p_root, std::vector<SourceFile> &r_sources) {
	std::error_code error;
	for (std::filesystem::recursive_directory_iterator at(p_root, std::filesystem::directory_options::skip_permission_denied, error), end; !error && at != end; at.increment(error)) {
		if (at->path().extension() != ".pet" || !at->is_regular_file(error)) {
			continue;
		}
		std::ifstream file(at->path(), std::ios::binary);
		std::stringstream text;
		text << file.rdbuf();
		r_sources.push_back({ at->path().generic_string(), text.str() });
	}
}

static std::vector<SourceFile> sorted(std::vector<SourceFile> p_sources) {
	std::sort(p_sources.begin(), p_sources.end(), [](const SourceFile &p_a, const SourceFile &p_b) { return p_a.path < p_b.path; });
	return p_sources;
}

std::vector<SourceFile> real_code_sources() {
	std::vector<SourceFile> sources;
	add_sources("tests/compiler/syntax-inputs", sources);
	add_sources("benchmarks/project", sources);
	CHECK_MESSAGE(!sources.empty(), "no .pet under tests/compiler/syntax-inputs or benchmarks/project; the tests run from the repository's root");
	return sorted(std::move(sources));
}

std::vector<SourceFile> corpus_sources() {
	const char *root = std::getenv("PETRICHOR_CORPUS_DIR");
	std::vector<SourceFile> sources;
	if (root && *root) {
		add_sources(root, sources);
		CHECK_MESSAGE(!sources.empty(), "no .pet under PETRICHOR_CORPUS_DIR=", root);
	}
	return sorted(std::move(sources));
}

std::shared_ptr<const syntax::ParsedFile> parse_text(Tables &r_tables, const std::string &p_text, const std::string &p_path) {
	return syntax::parse(r_tables.file(p_path), base::SourceText::make(p_text));
}

std::vector<std::string> diagnostic_lines(const syntax::ParsedFile &p_file) {
	std::vector<std::string> lines;
	for (const base::Diagnostic &diagnostic : p_file.diagnostics) {
		const base::SourcePosition at = p_file.lines.position(p_file.text().text(), diagnostic.location.span.begin);
		lines.push_back(std::to_string(at.line) + ":" + std::to_string(at.column) + ": " + diagnostic.message);
	}
	return lines;
}

} // namespace petrichor::tests
