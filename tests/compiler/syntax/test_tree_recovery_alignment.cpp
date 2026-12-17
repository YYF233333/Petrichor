// One of the tests of the new pipeline that include the old compiler
// (chunks.md §1), for comparison only: it goes with the old code in B9. Not
// with compiler/navigation.h, whose function outline() would clash with the
// namespace of the new outline.

#include "compiler/ast.h"
#include "compiler/parser.h"
#include "doctest.h"
#include "syntax/conventions.h"

#include <cstdint>
#include <set>
#include <string>
#include <type_traits>
#include <vector>

namespace petrichor::tests {

namespace {

// Where the old parser's statements begin: its Stmt nodes, which the old
// recovery check required (old conventions.cpp:147-182).
class OldStatements {
	const compiler::SourceFile &file;

	template <typename T>
	void visit(const T &p_node) {
		if constexpr (std::is_same_v<T, compiler::Stmt>) {
			starts.insert(file.begin(p_node.range));
		}
		compiler::for_each_child(p_node, [&](const auto &p_child) { visit(p_child); });
	}

public:
	std::set<uint32_t> starts;

	explicit OldStatements(const compiler::ClassDecl &p_class) :
			file(*p_class.source) {
		visit(p_class);
	}
};

std::set<uint32_t> old_statements(const std::string &p_text) {
	std::vector<compiler::Diagnostic> errors;
	const compiler::ClassDecl parsed = compiler::parse(p_text, errors);
	return OldStatements(parsed).starts;
}

} // namespace

// The recovery check on the corpus fails only where the new parser does
// worse than the old: a statement the new one loses on a cut and the old one
// keeps, or does not have. Losses the old parser has too are only counted.
// The cuts' token and tree invariants fail as everywhere.
TEST_CASE("cutting a line of a corpus script loses no statement that the old parser keeps") {
	const std::vector<SourceFile> corpus = corpus_sources();
	if (corpus.empty()) {
		MESSAGE("PETRICHOR_CORPUS_DIR is not set: no corpus checked.");
		return;
	}
	size_t shared_cuts = 0;
	size_t shared_statements = 0;
	size_t worse_cuts = 0;
	for (const SourceFile &source : corpus) {
		const std::vector<LostStatements> losses = lost_statements(source);
		if (losses.empty()) {
			continue;
		}
		const std::set<uint32_t> before = old_statements(source.text);
		for (const LostStatements &lost : losses) {
			const std::set<uint32_t> after = old_statements(source.text.substr(0, lost.cut) + source.text.substr(lost.end));
			std::string kept;
			for (const std::pair<uint32_t, uint32_t> &statement : lost.statements) {
				const uint32_t begin = statement.second < lost.cut ? statement.second : statement.second - (lost.end - lost.cut);
				if (before.count(statement.second) && !after.count(begin)) {
					shared_statements++;
				} else {
					kept += (kept.empty() ? "" : ", ") + std::to_string(statement.first);
				}
			}
			CHECK_MESSAGE(kept.empty(), "the statements of lines ", kept, " are lost, which the old parser keeps: ", source.path, " with line ", lost.line, " cut");
			(kept.empty() ? shared_cuts : worse_cuts)++;
		}
	}
	MESSAGE(corpus.size(), " scripts of the corpus cut line by line: ", shared_cuts, " cuts lose only statements that the old parser loses too (", shared_statements, " statements in all); ", worse_cuts, " cuts lose statements it keeps.");
}

} // namespace petrichor::tests
