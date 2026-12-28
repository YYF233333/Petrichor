#include "base/support.h"
#include "compiler/base/stack.h"
#include "compiler/syntax/cst.h"
#include "compiler/syntax/parser.h"
#include "doctest.h"

#include <algorithm>
#include <string>
#include <utility>
#include <vector>

using namespace petrichor;
using namespace petrichor::tests;

// Spec §2.7: code nests at most 256 levels, so that no pass of the compiler,
// which recurses along the code's structure, overflows its stack. The port of
// tests/compiler/test_nesting.cpp to the parser alone: the reversal,
// migration and bytecode parts belong to later batches (chunks.md).

namespace {

constexpr int LIMIT = 256;

std::string repeat(const std::string &p_text, int p_count) {
	std::string result;
	for (int i = 0; i < p_count; i++) {
		result += p_text;
	}
	return result;
}

// A source whose deepest part is at `p_levels`, and where nesting it one level
// past the limit is reported: the first token at that level, or the operator
// that puts what comes before it there.
struct Nesting {
	std::string source;
	size_t past = 0;
};

// A statement of a function's body is at level 1, its expression at 2.
Nesting expression_in_body(const std::string &p_open, const std::string &p_leaf, const std::string &p_close, int p_levels) {
	const int count = p_levels - 2;
	Nesting nesting;
	nesting.source = "extends Node\n\nfunc f() -> void:\n\tvar c := true\n\tvar s := \"a\"\n\tvar x = " + repeat(p_open, count) + p_leaf + repeat(p_close, count) + "\n\tprint(x)\n";
	return nesting;
}

// What `p_leaf` starts with, the last time it is written in the source.
Nesting past_at_last(Nesting p_nesting, const std::string &p_text) {
	p_nesting.past = p_nesting.source.rfind(p_text);
	return p_nesting;
}

const std::vector<std::pair<const char *, Nesting (*)(int)>> &nestings() {
	static const std::vector<std::pair<const char *, Nesting (*)(int)>> all = {
		{ "brackets", [](int p_levels) { return past_at_last(expression_in_body("(", "1", ")", p_levels), "1"); } },
		{ "arrays", [](int p_levels) { return past_at_last(expression_in_body("[", "1", "]", p_levels), "1"); } },
		{ "dictionaries", [](int p_levels) { return past_at_last(expression_in_body("{0: ", "1", "}", p_levels), "0: 1"); } },
		{ "calls", [](int p_levels) { return past_at_last(expression_in_body("absi(", "1", ")", p_levels), "(1"); } },
		{ "prefix operators", [](int p_levels) { return past_at_last(expression_in_body("not ", "c", "", p_levels), "c\n"); } },
		{ "a chain of casts", [](int p_levels) { return past_at_last(expression_in_body("", "1", " as int", p_levels), "as"); } },
		{ "a chain of members", [](int p_levels) { return past_at_last(expression_in_body("", "s", ".x", p_levels), "."); } },
		{ "a chain of subscripts", [](int p_levels) { return past_at_last(expression_in_body("", "s", "[0]", p_levels), "["); } },
		{ "a chain of conditionals", [](int p_levels) { return past_at_last(expression_in_body("1 if c else ", "1", "", p_levels), "if"); } },
		{ "a chain of methods", [](int p_levels) {
			 // The name and the call are a link each.
			 Nesting nesting = expression_in_body("", p_levels % 2 ? "s.x" : "s", "", p_levels);
			 nesting.source.insert(nesting.source.find("\n\tprint"), repeat(".to_upper()", (p_levels - 2) / 2));
			 return past_at_last(nesting, "()\n\tprint");
		 } },
		{ "casts after calls", [](int p_levels) {
			 const int calls = 100;
			 Nesting nesting = expression_in_body("absi(", "1", ")", calls + 2);
			 nesting.source.insert(nesting.source.find("\n\tprint"), repeat(" as int", p_levels - calls - 2));
			 return past_at_last(nesting, "as");
		 } },
		{ "lambdas", [](int p_levels) {
			 // Each lambda is an expression and its return a statement inside
			 // it; a class's member is at level 0, its value at 1.
			 Nesting nesting;
			 nesting.source = p_levels % 2 == 0 ? "extends Node\n\nfunc f() -> void:\n\tvar x = " : "extends Node\n\nvar x = ";
			 nesting.source += repeat("func(): return ", (p_levels - (p_levels % 2 == 0 ? 2 : 1)) / 2) + "1\n";
			 return past_at_last(nesting, "1");
		 } },
		{ "blocks", [](int p_levels) {
			 Nesting nesting;
			 nesting.source = "extends Node\n\nfunc f() -> void:\n\tvar c := true\n";
			 for (int i = 1; i < p_levels; i++) {
				 nesting.source += repeat("\t", i) + "if c:\n";
			 }
			 nesting.source += repeat("\t", p_levels) + "pass\n";
			 return past_at_last(nesting, "c:");
		 } },
		{ "types", [](int p_levels) {
			 Nesting nesting;
			 nesting.source = "extends Node\n\nvar x: " + repeat("Array[", p_levels - 1) + "int" + repeat("]", p_levels - 1) + "\n";
			 return past_at_last(nesting, "int");
		 } },
		{ "patterns", [](int p_levels) {
			 // The match is at level 1, its pattern at 2 and a value pattern's
			 // expression one deeper.
			 Nesting nesting;
			 nesting.source = "extends Node\n\nfunc f(a: Array) -> void:\n\tmatch a:\n\t\t" + repeat("[", p_levels - 3) + "1" + repeat("]", p_levels - 3) + ":\n\t\t\tpass\n";
			 return past_at_last(nesting, "1");
		 } },
		{ "inner classes", [](int p_levels) {
			 Nesting nesting;
			 nesting.source = "extends Node\n";
			 for (int i = 1; i < p_levels; i++) {
				 nesting.source += repeat("\t", i - 1) + "class C" + std::to_string(i) + ":\n";
			 }
			 nesting.source += repeat("\t", p_levels - 1) + "var x := 1\n";
			 return past_at_last(nesting, "1");
		 } },
	};
	return all;
}

std::string message() {
	return "This is nested more than 256 levels deep. Move a part of it into a variable or a function.";
}

std::string position(const std::string &p_source, size_t p_offset) {
	const size_t line_start = p_source.rfind('\n', p_offset - 1) + 1;
	const size_t line = std::count(p_source.begin(), p_source.begin() + ptrdiff_t(p_offset), '\n') + 1;
	return std::to_string(line) + ":" + std::to_string(p_offset - line_start + 1);
}

std::vector<std::string> errors_of(const std::string &p_source) {
	Tables tables;
	return diagnostic_lines(*parse_text(tables, p_source));
}

} // namespace

TEST_CASE("the parser takes code nested to the limit and reports one level more where it passes the limit") {
	for (const auto &[name, nesting] : nestings()) {
		const std::string label = name;
		INFO(label);
		const Nesting at_limit = nesting(LIMIT);
		CHECK(errors_of(at_limit.source).empty());
		const Nesting past = nesting(LIMIT + 1);
		CHECK(errors_of(past.source) == std::vector<std::string>{ position(past.source, past.past) + ": " + message() });
	}
}

TEST_CASE("the parser reports code nested far past the limit once, without a crash") {
	const std::string body = "extends Node\n\nfunc f() -> void:\n\tvar c := true\n\tvar x = ";
	std::string blocks = "extends Node\n\nfunc f() -> void:\n\tvar c := 0\n";
	for (int i = 1; i < 5000; i++) {
		blocks += repeat("\t", i) + "if c == " + std::to_string(i) + ":\n";
	}
	blocks += repeat("\t", 5000) + "pass\n";
	// Each nests deeper than the stack of the editor's main thread took before
	// the limit.
	const std::string sources[] = {
		body + repeat("(", 20000) + "1" + repeat(")", 20000) + "\n",
		body + "1" + repeat(" as int", 20000) + "\n",
		body + "\"a\"" + repeat(".to_upper()", 5000) + "\n",
		// Not in the old test; a ternary chain past the limit goes on flat,
		// and is reported once as the old parser reported it
		// (parser.cpp:455-476, 131-147).
		body + repeat("1 if c else ", 2000) + "1\n",
		blocks,
	};
	for (const std::string &source : sources) {
		INFO(source.substr(0, 120));
		Tables tables;
		const std::shared_ptr<const syntax::ParsedFile> file = parse_text(tables, source);
		REQUIRE(file->diagnostics.size() == 1);
		CHECK(file->diagnostics[0].message == message());
		CHECK(file->tree.size() > 0);
	}
}

// Spec 01 §1.1 item 5.
TEST_CASE("the operands of a chain of one level all stand equally deep") {
	const std::string body = "func f(x: int) -> void:\n\tx = ";
	const std::string deep = repeat("(", LIMIT - 3) + "1" + repeat(")", LIMIT - 3);
	CHECK(errors_of(body + "1" + repeat(" + 1", 20000) + " - " + deep + "\n").empty());
	CHECK(errors_of(body + deep + repeat(" not in x", 300) + "\n").empty());
	CHECK(errors_of(body + "1 + (" + deep + ")\n").size() == 1);
}

// B1 criterion (rewrite plan): a chain of 10,000 elif parses and is walked on
// a 512 KiB thread. Each elif is a branch of one IfStmt, all of them one level
// (spec 01 §1.1 item 5), so what is in the last may nest as deep as in the first.
TEST_CASE("10,000 elif are one IfStmt of 10,001 branches at one level, parsed and walked on a small stack") {
	const std::string source = "extends Node\n\nfunc f() -> void:\n\tvar c := 0\n\tif c == 0:\n\t\tpass\n" + repeat("\telif c == 1:\n\t\tpass\n", 9999) + "\telif c == 1:\n\t\tc = " + repeat("(", LIMIT - 3) + "1" + repeat(")", LIMIT - 3) + "\n";
	Tables tables;
	std::shared_ptr<const syntax::ParsedFile> file;
	uint32_t branches = 0;
	uint32_t entered = 0;
	uint32_t too_deep = 0;
	syntax::NodeKind last_condition = syntax::NodeKind::Missing;
	const bool ran = base::run_on_stack(base::TEST_STACK_BYTES, [&] {
		file = parse_text(tables, source);
		syntax::Walker walker(file->tree, file->tree.root());
		syntax::Walker::Step step;
		while (walker.next(step)) {
			if (step.exit) {
				continue;
			}
			entered++;
			too_deep += file->tree.kind(step.node) == syntax::NodeKind::TooDeep ? 1 : 0;
			if (file->tree.kind(step.node) == syntax::NodeKind::IfStmt) {
				for (const syntax::NodeIndex branch : file->tree.children(step.node)) {
					if (file->tree.kind(branch) == syntax::NodeKind::IfBranch) {
						branches++;
						last_condition = file->tree.kind(file->tree.slot(branch, syntax::slot::Branch::Condition));
					}
				}
			}
		}
	});
	REQUIRE(ran);
	CHECK(branches == 10001);
	CHECK(entered == file->tree.size());
	CHECK(too_deep == 0);
	CHECK(last_condition == syntax::NodeKind::BinaryChain);
	CHECK(diagnostic_lines(*file).empty());
}
