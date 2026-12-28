// What holds of lines, blocks and brackets whatever the code (docs/spec/01
// §1.1 items 3 to 5, §1.2): a line break inside brackets says nothing, a `\`
// joins lines, a lambda is the same in every bracket, and a mistake in one
// declaration leaves the others alone. Each is checked on every place of the
// texts below, and with a fixed seed on the scripts of the repository.

#include "doctest.h"
#include "syntax/conventions.h"
#include "syntax/tree_text.h"

#include <algorithm>
#include <random>
#include <string>
#include <vector>

using namespace petrichor::tests;

namespace {

struct Read {
	std::string tree;
	std::string errors;
};

Read read(const std::string &p_text) {
	Tables tables;
	const auto file = parse_text(tables, p_text);
	std::string errors;
	for (const std::string &line : diagnostic_lines(*file)) {
		errors += line + "\n";
	}
	return { tree_text(*file, 0), errors };
}

// `p_text` reads without an error as the tree that `p_plain` makes.
void check_same(const std::string &p_text, const std::string &p_plain, const std::string &p_tree) {
	const Read found = read(p_text);
	CHECK_MESSAGE((found.errors.empty() && found.tree == p_tree), p_text, "\ngives\n", found.errors, found.tree, "\nand not, as\n", p_plain, "\ngives\n", p_tree);
}

// Declarations with every kind of bracket and what stands in it.
const std::vector<std::string> &declarations() {
	static const std::vector<std::string> all = {
		"func f[T: A & B, U](x: Array[T], y = 0, ...rest: Array[U]) -> T: pass",
		"signal hit(x: int, y: bool)",
		"enum E { A, B(b: A[T]), C(x: int, y: (T)) }",
		"enum { A, B = (2) }",
		"struct S:\n var x: Dictionary[T, Array[A]] = {}",
		"var x: (func(A, ...B) -> C)?",
		"var x = g[func(int) -> bool](a)",
		"var x = g[(func(int) -> bool)?](a)",
		"var x = g[async func(int) -> bool, Array[T]](a)",
		"var x = g[func() -> (T)](a, 1)",
		"var x = g[func() -> async.C[T]](a)",
		"var x = g[Array[func(int) -> Array[String]]](a)",
		"var x = (func(int) -> bool)?.try_from(a)",
		"var x = (func() -> func())?.try_from(a)",
		"var x = await ((func()))?.try_from(a)",
		"var x = (await g(a?)[i]?)",
		"var x = g(x = 1, y = [2, -3], z = +w)",
		"var x = [1, [2, {}], $a/%b/\"c\", ^\"d\", &\"e\"]",
		"var x = {1: {2: 3}, \"a\" + b: 5}",
		"var x = {x = 1, y = 2}",
		"var x = (a if not b else c as T) is not D",
		"var x = g(a.b.c, [p[i], q[j]], a.func(), 1 .x)",
		"@export(func(int) -> bool) var x",
		"@export_range(0, 1, \"or_greater\") var x",
		"@owner(A[B].C)\n@icon(\"a\")",
		"var x:\n get(): return (a)\n set(v): g(v)",
		"var x = g(func(a: int, b = 0) -> int: return a * (b + 1), y)",
		"var x = [func(): return 1 if a else 2]",
		"var x = [a if (func(): return b) else c]",
		"var x = a[func():\n match b:\n  1, 2: pass]",
		"var x = g(func():\n var y = [\n  1]\n return y\n, 1)",
		"func f(g = func(a: int): pass): pass",
		"func f():\n assert(a, \"b\")\n super.m[T](x)\n super[T](x)",
		"func f():\n match(1, 2)\n match a:\n  X[T](x = Some(var b), y = _, ..), (X(1, 2)): pass\n  {1: var b, ..}, [1, var c, ..] when (b): pass",
	};
	return all;
}

// Where a syntax token begins that is no line break: a place for a `\`. In
// brackets and not in the body of a lambda there, it is one for a line break,
// but at the start of a line, whose indentation may say where a lambda ends.
struct Place {
	uint32_t offset;
	bool in_brackets;
};

std::vector<Place> places(const std::string &p_text) {
	Tables tables;
	const auto file = parse_text(tables, p_text);
	const syntax::TokenArray &tokens = file->tokens;
	const syntax::SyntaxTree &tree = file->tree;
	// Brackets and bodies from their second token on, the outer ones first.
	struct Range {
		uint32_t begin, end;
		bool brackets;
	};
	std::vector<Range> ranges;
	std::vector<uint32_t> open;
	for (uint32_t token = 0; token < tokens.size(); token++) {
		if (syntax::is_opening(tokens.kind(token))) {
			open.push_back(token);
		} else if (syntax::is_closing(tokens.kind(token)) && !open.empty()) {
			ranges.push_back({ open.back() + 1, token + 1, true });
			open.pop_back();
		}
	}
	for (syntax::NodeIndex node = 0; node < tree.size(); node++) {
		if (tree.kind(node) == syntax::NodeKind::Lambda) {
			const syntax::NodeIndex body = tree.slot(node, syntax::slot::Func::Body);
			ranges.push_back({ tree.begin_token(body), tree.end_token(body), false });
		}
	}
	std::sort(ranges.begin(), ranges.end(), [](const Range &p_a, const Range &p_b) { return p_a.begin != p_b.begin ? p_a.begin < p_b.begin : p_a.end > p_b.end; });
	std::vector<bool> in_brackets(tokens.size(), false);
	for (const Range &range : ranges) {
		std::fill(in_brackets.begin() + range.begin, in_brackets.begin() + range.end, range.brackets);
	}
	std::vector<Place> result;
	for (uint32_t token = 0; token < tokens.size(); token++) {
		const syntax::TokenKind kind = tokens.kind(token);
		if (syntax::is_trivia(kind) || kind == syntax::TokenKind::Newline || kind == syntax::TokenKind::EndOfFile) {
			continue;
		}
		const uint32_t offset = tokens.offset(token);
		const size_t before = offset == 0 ? std::string::npos : p_text.find_last_not_of(" \t", offset - 1);
		const bool line_begins = before == std::string::npos || p_text[before] == '\n';
		result.push_back({ offset, in_brackets[token] && !line_begins });
	}
	return result;
}

// A `\` with what may stand between it and the next line of code, and line
// breaks alike.
const char *const JOINS[] = { "\\\n\t ", "\\\r\n\n# c\n", "\\\n \\\n" };
const char *const BREAKS[] = { "\n", "\n\t ", "\n\n # c\n\t\t" };

// `p_text` with some of its brackets' lines broken and lines joined, chosen by
// `p_random`.
std::string laid_out(const std::string &p_text, const std::vector<Place> &p_places, std::mt19937_64 &p_random) {
	std::string result;
	uint32_t end = 0;
	for (const Place &place : p_places) {
		result += p_text.substr(end, place.offset - end);
		end = place.offset;
		const uint64_t choice = p_random() % 12;
		if (choice < 3) {
			result += JOINS[choice];
		} else if (choice < 6 && place.in_brackets) {
			result += BREAKS[choice - 3];
		}
	}
	return result + p_text.substr(end);
}

std::string replaced(std::string p_text, const std::string &p_what, const std::string &p_by) {
	for (size_t at = p_text.find(p_what); at != std::string::npos; at = p_text.find(p_what, at + p_by.size())) {
		p_text.replace(at, p_what.size(), p_by);
	}
	return p_text;
}

} // namespace

TEST_CASE("a line break in brackets and a backslash anywhere leave the tree as it is") {
	size_t breaks = 0;
	for (const std::string &text : declarations()) {
		const Read plain = read(text + "\n");
		REQUIRE_MESSAGE(plain.errors.empty(), text, "\n", plain.errors);
		for (const Place &place : places(text)) {
			for (const char *join : JOINS) {
				check_same(std::string(text).insert(place.offset, join) + "\n", text, plain.tree);
			}
			for (const char *line_break : BREAKS) {
				if (place.in_brackets) {
					check_same(std::string(text).insert(place.offset, line_break) + "\n", text, plain.tree);
					breaks++;
				}
			}
		}
	}
	CHECK(breaks > 1000);
}

TEST_CASE("the scripts of the syntax inputs and the benchmark keep their trees when lines are broken in brackets and joined") {
	size_t changed = 0;
	for (const SourceFile &source : real_code_sources()) {
		const Read plain = read(source.text);
		if (!plain.errors.empty()) {
			continue;
		}
		const std::vector<Place> all = places(source.text);
		std::mt19937_64 random(base::fingerprint_of(source.text).low);
		for (int i = 0; i < 3; i++) {
			INFO(source.path);
			check_same(laid_out(source.text, all, random), source.path, plain.tree);
			changed++;
		}
	}
	CHECK(changed > 200);
}

// §1.2 items 3 and 4.
TEST_CASE("a lambda reads and formats the same in every bracket") {
	const char *const bodies[] = {
		" pass",
		"\n  pass",
		" pass; return 1",
		" if a: pass\nelse: pass",
		" if a: pass\nelif b: pass\nelse: pass",
		" if a:\n  pass\nelse: pass",
		" while a: if b: pass",
		" match a:\n  1: pass",
		" match a:\n  1, 2: pass\n  _: pass",
		" match(a)",
		" match[1]",
		" match(a) == b",
		" match(a) == func():\n  pass",
		"\n  match a:\n    1, 2: pass",
		"\n  @warning_ignore(\"x\") match a:\n    1, 2: pass",
		"\n  if a:\n    while b:\n      pass",
		" return g(func():\n  pass)",
		" return func():\n  pass",
		" return a[func(): match b:\n  1, 2: pass]",
		" return $x/a",
	};
	const char *const lines[] = {
		"var q = g(~, 1)",
		"var q = [~, 1]",
		"var q = (~)",
		"var q = [\n~\n]",
		"var q = {a: ~, b: 1}",
		"var q = {~\n: 1}",
		"var q = {a = ~}",
		"var q = x[~]",
		"var q = x.y[~]",
		"var q = x[0][~]",
		"var q = x()[~]",
		"var q = [~\n.call()]",
		"var q = [~\n .call()]",
		"var q = [~\n+ 1, 2]",
		"var q = [a if ~\nelse b]",
		"var q = [~\nif a else b]",
		"var q = [func(): return [~]]",
		"@export(~, 1) var q",
		"func f(x = ~, y = 1): pass",
		"enum X { A = ~, B = 1 }",
		"func f(): assert(~, \"ok\")",
		"func f(): super(~, 1)",
		"func f(): if x: g(~)\nelse: pass",
	};
	for (const std::string &body : bodies) {
		const std::string lambda = "func():" + body;
		const std::string whole = read("var q = " + lambda + "\n").tree;
		const std::string before = "File(VarDecl:q(Initializer=";
		REQUIRE(whole.substr(0, before.size()) == before);
		const std::string tree = whole.substr(before.size(), whole.size() - before.size() - 2);
		for (const std::string &line : lines) {
			// After a block the next line has the indentation of one around it.
			if (line.find("\n .") != std::string::npos && body.find('\n') != std::string::npos) {
				continue;
			}
			const std::string source = replaced(line, "~", lambda) + "\n";
			const Read found = read(source);
			CHECK_MESSAGE((found.errors.empty() && found.tree.find(tree) != std::string::npos), source, "\ngives\n", found.errors, found.tree, "\nwithout\n", tree);
			check_formatting(source);
		}
	}
}

// §1.2 item 3: an `else` goes to the `if` of its own lambda and its own branch
// of a `match`, as it does when that `if` has a block.
TEST_CASE("an if outside brackets or a match takes no elif or else from inside") {
	const char *const outer[] = { "", "if a: ", "if a: pass\n elif b: ", "if a: pass\n else: ", "while a: ", "for x in y: " };
	const char *const inner[] = {
		"match x:\n  1: @\n  ~",
		"g(func(): @\n ~)",
		"var q = [func(): @\n ~]",
		"assert(func(): @\n ~)",
		"while y:\n  @\n  ~",
	};
	for (const std::string &before : outer) {
		for (const std::string &each : inner) {
			for (const char *branch : { "else: pass", "elif d: pass" }) {
				const std::string text = "func f():\n " + before + replaced(each, "~", branch) + "\n";
				const std::string line = replaced(text, "@", "if c: pass");
				const std::string block = replaced(text, "@", "if c:\n    pass");
				const Read plain = read(block);
				REQUIRE_MESSAGE(plain.errors.empty(), block, "\n", plain.errors);
				check_same(line, block, plain.tree);
				check_formatting(line);
			}
		}
	}
}

// parser.h: what fails in one declaration leaves the next ones whole.
TEST_CASE("a bracket changed or left out keeps the declarations after it") {
	const std::string after = "var marker = 42\nfunc last(): pass\n";
	const std::string tree = "VarDecl:marker(Initializer=42) FuncDecl:last(Params=List Body=Block(PassStmt)))";
	for (const std::string &text : declarations()) {
		for (size_t i = 0; i < text.size(); i++) {
			if (std::string("()[]{}").find(text[i]) == std::string::npos) {
				continue;
			}
			for (const char *by : { "", "(", ")", "[", "]", "{", "}" }) {
				const std::string changed = std::string(text).replace(i, 1, by) + "\n" + after;
				if (by[0] == text[i]) {
					continue;
				}
				const Read found = read(changed);
				CHECK_MESSAGE((found.tree.size() >= tree.size() && found.tree.compare(found.tree.size() - tree.size(), tree.size(), tree) == 0), changed, "\ngives\n", found.errors, found.tree);
			}
		}
	}
}

TEST_CASE("a bracket never closed leaves the brackets of other declarations paired") {
	const std::string others[] = {
		"var ok = [\n [\n], 1]\n",
		"var ok = (\n g(\n), 1)\n",
		"var ok = g(\n (\n))\n",
		"var ok = {\n a: {\n}, b: 1}\n",
		"var ok = [\n(\n {\n}\n)\n]\n",
		"func ok():\n g([\n ], func():\n  pass\n , {\n })\n",
	};
	for (const std::string &other : others) {
		const Read plain = read(other);
		// The odd ones have an error of their own; it must stay the only one.
		const std::string tree = plain.tree.substr(5, plain.tree.size() - 6);
		for (const char *line : { "a(", "a[", "a = {", "a([", "a(1, [2, {", "a = \\\n[" }) {
			const std::string bad = std::string("func bad():\n ") + line + "\n";
			for (const std::string &text : { bad + other, other + bad, bad + other + bad }) {
				const Read found = read(text);
				CHECK_MESSAGE(found.tree.find(tree) != std::string::npos, text, "\ngives\n", found.errors, found.tree, "\nwithout\n", tree);
				CHECK_MESSAGE(found.errors.find("closes nothing") == std::string::npos, text, "\ngives\n", found.errors);
			}
		}
	}
}

// §1.1 item 3. The indentation of the `\` is that of the line.
TEST_CASE("the formatter takes a backslash on a line of its own before any line") {
	const auto check_lines = [](const std::string &p_text, const std::vector<size_t> &p_lines) {
		std::string text = p_text;
		for (size_t i = p_lines.size(); i-- > 0;) {
			const size_t code = p_text.find_first_not_of(" \t", p_lines[i]);
			text.insert(p_lines[i], p_text.substr(p_lines[i], code - p_lines[i]) + "\\\n");
		}
		const Read plain = read(p_text);
		check_same(text, p_text, plain.tree);
		check_formatting(text);
	};
	const auto lines_of_code = [](const std::string &p_text) {
		std::vector<size_t> lines;
		for (const Place &place : places(p_text)) {
			const size_t before = place.offset == 0 ? std::string::npos : p_text.find_last_not_of(" \t", place.offset - 1);
			if (before == std::string::npos || p_text[before] == '\n') {
				lines.push_back(before == std::string::npos ? 0 : before + 1);
			}
		}
		return lines;
	};
	for (const std::string &text : declarations()) {
		const std::string source = " # c\n" + text + "\n";
		for (const size_t line : lines_of_code(source)) {
			check_lines(source, { line });
		}
		check_lines(source, lines_of_code(source));
	}
	for (const SourceFile &source : real_code_sources()) {
		if (!read(source.text).errors.empty()) {
			continue;
		}
		INFO(source.path);
		std::mt19937_64 random(base::fingerprint_of(source.text).low);
		std::vector<size_t> chosen;
		for (const size_t line : lines_of_code(source.text)) {
			if (random() % 4 == 0) {
				chosen.push_back(line);
			}
		}
		check_lines(source.text, chosen);
	}
}
