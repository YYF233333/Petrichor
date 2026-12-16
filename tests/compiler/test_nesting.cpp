#include "compiler/formatter.h"
#include "compiler/migration.h"
#include "compiler/reverse.h"
#include "doctest.h"
#include "helpers.h"

using namespace petrichor;
using namespace petrichor::tests;

// Spec §2.7: code nests at most 256 levels, so that no pass of the compiler,
// which recurses along the code's structure, overflows its stack.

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
		{ "calls", [](int p_levels) { return past_at_last(expression_in_body("absi(", "1", ")", p_levels), "1"); } },
		{ "prefix operators", [](int p_levels) { return past_at_last(expression_in_body("not ", "c", "", p_levels), "c\n"); } },
		{ "a chain of operators", [](int p_levels) { return past_at_last(expression_in_body("", "1", " + 1", p_levels), "+"); } },
		{ "a chain of methods", [](int p_levels) { return past_at_last(expression_in_body("", "s", ".to_upper()", p_levels), "."); } },
		{ "a chain of subscripts", [](int p_levels) { return past_at_last(expression_in_body("", "s", "[0]", p_levels), "["); } },
		{ "a chain of conditionals", [](int p_levels) { return past_at_last(expression_in_body("1 if c else ", "1", "", p_levels), "if"); } },
		{ "operators after calls", [](int p_levels) {
			 const int calls = 100;
			 Nesting nesting = expression_in_body("absi(", "1", ")", calls + 2);
			 nesting.source.insert(nesting.source.find("\n\tprint"), repeat(" + 1", p_levels - calls - 2));
			 return past_at_last(nesting, "+");
		 } },
		{ "lambdas", [](int p_levels) {
			 // Each lambda is an expression and its return a statement inside
			 // it; a class's member is at level 0, its value at 1.
			 Nesting nesting;
			 nesting.source = p_levels % 2 == 0 ? "extends Node\n\nfunc f() -> void:\n\tvar x = " : "extends Node\n\nvar x = ";
			 nesting.source += repeat("func(): return ", (p_levels - (p_levels % 2 == 0 ? 2 : 1)) / 2) + "1\n";
			 return past_at_last(nesting, "1");
		 } },
		{ "elif", [](int p_levels) {
			 Nesting nesting;
			 nesting.source = "extends Node\n\nfunc f() -> void:\n\tvar c := true\n\tif c:\n\t\tpass\n" + repeat("\telif c:\n\t\tpass\n", p_levels - 2);
			 return past_at_last(nesting, "c:");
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
	return "Code nested more than 256 levels deep would overflow the compiler's stack; split it up, as into variables or functions.";
}

std::string position(const std::string &p_source, size_t p_offset) {
	const size_t line_start = p_source.rfind('\n', p_offset - 1) + 1;
	const size_t line = std::count(p_source.begin(), p_source.begin() + ptrdiff_t(p_offset), '\n') + 1;
	return std::to_string(line) + ":" + std::to_string(p_offset - line_start + 1);
}

} // namespace

TEST_CASE("code nested to the limit is taken, one level more is an error where it passes the limit") {
	for (const auto &[name, nesting] : nestings()) {
		INFO(std::string(name));
		const Nesting at_limit = nesting(LIMIT);
		const compiler::CompileResult result = compiler::compile(at_limit.source, fake_engine());
		CHECK_MESSAGE(result.errors.empty(), messages(result));
		CHECK(compiler::format(at_limit.source));
		const Nesting past = nesting(LIMIT + 1);
		CHECK(errors_of(past.source) == std::vector<std::string>{ position(past.source, past.past) + ": " + message() });
	}
	// The conversions, at the deepest their stack goes for a level: reversing
	// arrays, migrating calls.
	FakeProject project;
	project.add_script("res://deep.pet", nestings()[1].second(LIMIT).source);
	CHECK(compiler::reverse(fake_engine(), project, {}).texts.size() == 1);
	FakeProject legacy;
	legacy.sources["res://deep.gd"] = nestings()[3].second(LIMIT).source;
	CHECK(compiler::migrate(fake_engine(), legacy, { "res://deep.gd" }, 10).texts.size() == 1);
}

TEST_CASE("code nested far past the limit is one error, not a crash") {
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
		body + "1" + repeat(" + 1", 20000) + "\n",
		body + "\"a\"" + repeat(".to_upper()", 5000) + "\n",
		"extends Node\n\nfunc f() -> void:\n\tvar c := 0\n\tif c == 0:\n\t\tpass\n" + repeat("\telif c == 1:\n\t\tpass\n", 20000),
		blocks,
	};
	for (const std::string &source : sources) {
		INFO(source.substr(0, 120));
		const compiler::CompileResult result = compiler::compile(source, fake_engine());
		REQUIRE(result.errors.size() == 1);
		CHECK(result.errors[0].message == message());
	}
}

// The bytecode of inner classes nested to the limit, which the compiler
// writes, is read back.
TEST_CASE("inner classes nested to the limit are read back from bytecode") {
	const compiler::CompileResult result = compiler::compile(nestings().back().second(LIMIT).source, fake_engine());
	REQUIRE_MESSAGE(result.errors.empty(), messages(result));
	const std::vector<uint8_t> data = bytecode::serialize(result.module);
	bytecode::Module copy;
	std::string error;
	CHECK_MESSAGE(bytecode::deserialize(data.data(), data.size(), copy, error), error);
}
