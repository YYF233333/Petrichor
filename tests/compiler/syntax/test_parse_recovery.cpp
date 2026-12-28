#include "base/support.h"
#include "compiler/syntax/cst.h"
#include "compiler/syntax/lexer.h"
#include "compiler/syntax/parser.h"
#include "compiler/syntax/parser_internal.h"
#include "doctest.h"
#include "syntax/conventions.h"
#include "syntax/tree_text.h"

#include <memory>
#include <string>
#include <vector>

using namespace petrichor;
using namespace petrichor::tests;
using syntax::NodeIndex;
using syntax::NodeKind;

// Recovery by line (parser.h): what the old tests pin of it, as the new tree
// has it, and the old syntax diagnostics with their text and places.

namespace {

using Errors = std::vector<std::string>;
using Kinds = std::vector<NodeKind>;

struct Parsed {
	Tables tables;
	std::shared_ptr<const syntax::ParsedFile> file;

	explicit Parsed(const std::string &p_text) :
			file(parse_text(tables, p_text)) {
		check_syntax({ "res://test.pet", p_text });
	}

	const syntax::SyntaxTree &tree() const { return file->tree; }
	Kinds kinds(NodeIndex p_node) const {
		Kinds kinds;
		for (const NodeIndex child : tree().children(p_node)) {
			kinds.push_back(tree().kind(child));
		}
		return kinds;
	}
	NodeIndex child(NodeIndex p_node, NodeKind p_kind, uint32_t p_nth = 0) const {
		for (const NodeIndex child : tree().children(p_node)) {
			if (tree().kind(child) == p_kind && p_nth-- == 0) {
				return child;
			}
		}
		return syntax::NO_NODE;
	}
	// The body of the file's only function.
	NodeIndex body() const {
		const NodeIndex function = child(tree().root(), NodeKind::FuncDecl);
		REQUIRE(function != syntax::NO_NODE);
		REQUIRE(tree().has(function, syntax::slot::Func::Body));
		return tree().slot(function, syntax::slot::Func::Body);
	}
	std::string text(NodeIndex p_node) const {
		const base::Span span = tree().span(file->tokens, p_node);
		return std::string(file->text().text().substr(span.begin, span.size()));
	}
};

Errors errors_of(const std::string &p_text) {
	Tables tables;
	return diagnostic_lines(*parse_text(tables, p_text));
}

std::string joined(const Errors &p_lines) {
	std::string text;
	for (const std::string &line : p_lines) {
		text += line + "\n";
	}
	return text;
}

std::string repeat(const std::string &p_text, int p_count) {
	std::string result;
	for (int i = 0; i < p_count; i++) {
		result += p_text;
	}
	return result;
}

// A node and what is under it, by kind, slots, attributes and text, for
// comparing the same code parsed in two files.
std::string shape(const syntax::ParsedFile &p_file, NodeIndex p_node) {
	const syntax::SyntaxTree &tree = p_file.tree;
	std::string result;
	syntax::Walker walker(tree, p_node);
	syntax::Walker::Step step;
	while (walker.next(step)) {
		if (step.exit) {
			result += ")";
			continue;
		}
		const base::Span span = tree.span(p_file.tokens, step.node);
		result += std::string(syntax::node_kind_name(tree.kind(step.node))) + "/" + std::to_string(tree.slot_mask(step.node)) + "/" + std::to_string(tree.attrs(step.node)) + "[" + std::string(p_file.text().text().substr(span.begin, span.size())) + "](";
	}
	return result;
}

} // namespace

// The port of tests/compiler/test_conventions.cpp cases 3-7. Architecture
// §2.1: recovery works by line.
TEST_CASE("an error keeps what its line parsed, with a Missing part where the rest is lacking") {
	const Parsed parsed("func f():\n\tx = a + \n\ty = 1\n");
	CHECK(parsed.file->diagnostics.size() == 1);
	const NodeIndex body = parsed.body();
	REQUIRE(parsed.kinds(body) == Kinds{ NodeKind::AssignStmt, NodeKind::AssignStmt });
	const NodeIndex value = parsed.tree().slot(parsed.child(body, NodeKind::AssignStmt), syntax::slot::Assign::Value);
	REQUIRE(parsed.tree().kind(value) == NodeKind::BinaryChain);
	CHECK(parsed.kinds(value) == Kinds{ NodeKind::Name, NodeKind::Missing });
}

TEST_CASE("the block under a header in error is kept") {
	const Parsed parsed("func f():\n\tif x y:\n\t\tpass\n\treturn\n");
	CHECK(parsed.file->diagnostics.size() == 1);
	const NodeIndex body = parsed.body();
	REQUIRE(parsed.kinds(body) == Kinds{ NodeKind::IfStmt, NodeKind::ReturnStmt });
	const NodeIndex branch = parsed.child(parsed.child(body, NodeKind::IfStmt), NodeKind::IfBranch);
	REQUIRE(branch != syntax::NO_NODE);
	CHECK(parsed.kinds(parsed.tree().slot(branch, syntax::slot::Branch::Body)) == Kinds{ NodeKind::PassStmt });
}

TEST_CASE("an indented block that nothing opens is kept in an Error node") {
	const Parsed parsed("func f():\n\tx = 1\n\t\ty = 2\n");
	CHECK(parsed.file->diagnostics.size() == 1);
	const NodeIndex body = parsed.body();
	REQUIRE(parsed.kinds(body) == Kinds{ NodeKind::AssignStmt, NodeKind::Error });
	const NodeIndex error = parsed.child(body, NodeKind::Error);
	REQUIRE(parsed.kinds(error) == Kinds{ NodeKind::Block });
	CHECK(parsed.kinds(parsed.child(error, NodeKind::Block)) == Kinds{ NodeKind::AssignStmt });
}

TEST_CASE("a bracket left open ends at the next line indented no deeper than its own") {
	const Parsed parsed("func f():\n\tprint(\"a\",\n\tset_process(true)\n\tx = 1\n");
	CHECK(parsed.file->diagnostics.size() == 1);
	const NodeIndex body = parsed.body();
	REQUIRE(parsed.kinds(body) == Kinds{ NodeKind::ExprStmt, NodeKind::ExprStmt, NodeKind::AssignStmt });
	const NodeIndex print = parsed.tree().slot(parsed.child(body, NodeKind::ExprStmt), syntax::slot::Single::Value);
	REQUIRE(parsed.tree().kind(print) == NodeKind::PostfixChain);
	CHECK(parsed.kinds(parsed.child(print, NodeKind::CallLink)) == Kinds{ NodeKind::Literal, NodeKind::Missing });
	const NodeIndex call = parsed.tree().slot(parsed.child(body, NodeKind::ExprStmt, 1), syntax::slot::Single::Value);
	REQUIRE(parsed.tree().kind(call) == NodeKind::PostfixChain);
	CHECK(parsed.text(parsed.tree().first_child(call)) == "set_process");
}

// Also where the bracket stands on a line that a `\` joins to its statement's.
TEST_CASE("a bracket left open in a method leaves the next one a method") {
	for (const char *open : { "(", "[", "{", "a(", "\\\n[", "\\\n(", "\\\n  {", "1 + \\\n\\\n[" }) {
		const std::string source = std::string("class C:\n func f():\n  var x = ") + open + "\n func g(): pass\n";
		INFO(source);
		const Parsed parsed(source);
		CHECK(parsed.file->diagnostics.size() == 1);
		const NodeIndex body = parsed.tree().slot(parsed.child(parsed.tree().root(), NodeKind::ClassDecl), syntax::slot::Class::Body);
		CHECK(parsed.kinds(body) == Kinds{ NodeKind::FuncDecl, NodeKind::FuncDecl });
	}
}

TEST_CASE("a function header left open still takes the body under it") {
	const Parsed parsed("func f(a: int\n\tvar x := a\n\treturn\n");
	CHECK(parsed.file->diagnostics.size() == 1);
	const NodeIndex function = parsed.child(parsed.tree().root(), NodeKind::FuncDecl);
	CHECK(parsed.kinds(parsed.tree().slot(function, syntax::slot::Func::Params)) == Kinds{ NodeKind::Param });
	CHECK(parsed.kinds(parsed.body()) == Kinds{ NodeKind::VarDecl, NodeKind::ReturnStmt });
}

// The port of the syntax cases of tests/compiler/test_diagnostics.cpp: syntax
// errors as one meets them while typing, each reported once, where the
// mistake is, in its own words. CPython 3.10's messages and rustc's are the
// reference: an unclosed bracket at the bracket, a missing comma where it goes.
TEST_CASE("a bracket that is never closed is reported at the bracket, once") {
	CHECK(errors_of("func f():\n\tprint(\"ready \",\n\tset_process(true)\n\tvar n := 1\n") == Errors{ "2:7: \"(\" is never closed." });
	CHECK(errors_of("func f():\n\tfoo(a\n\tx = 1\n") == Errors{ "2:5: \"(\" is never closed." });
	CHECK(errors_of("func f():\n\tfoo(bar(1)\n\tx = 1\n") == Errors{ "2:5: \"(\" is never closed." });
	CHECK(errors_of("func f():\n\tvar a = [1, 2\n\tvar b = 3\n") == Errors{ "2:10: \"[\" is never closed." });
	CHECK(errors_of("func f():\n\tfoo(") == Errors{ "2:5: \"(\" is never closed." });
	// A header whose body, indented deeper, is read into the bracket at first.
	CHECK(errors_of("func set_y(\n\ty = value\n\tprint(y)\n") == Errors{ "1:11: \"(\" is never closed." });
	CHECK(errors_of("func f(a: int\n\tvar x := a\n\treturn\n") == Errors{ "1:7: \"(\" is never closed." });
	// A lambda's block that has not begun, ended with the bracket.
	CHECK(errors_of("func f():\n\tg(func():\nfunc h():\n\tpass\n") == Errors{ "2:3: \"(\" is never closed." });
}

TEST_CASE("a missing comma is reported where it goes") {
	CHECK(errors_of("func f():\n\tfoo(a b)\n") == Errors{ "2:8: Expected \",\", found \"b\"." });
	CHECK(errors_of("func f():\n\tvar a = [1 2]\n") == Errors{ "2:13: Expected \",\", found \"2\"." });
	CHECK(errors_of("func f(a: int b: int):\n\tpass\n") == Errors{ "1:15: Expected \",\", found \"b\"." });
	CHECK(errors_of("func f():\n\tvar d = {\n\t\t\"a\": 1\n\t\t\"b\": 2,\n\t}\n") == Errors{ "4:3: Expected \",\", found \"b\"." });
}

// What is in brackets that do close keeps their lines, and each line tells its
// own first error.
TEST_CASE("after an error in brackets the parser goes on after their next comma, or after the bracket that closes them") {
	const auto check = [](const std::string &p_text, const Errors &p_errors, const std::string &p_tree) {
		INFO(p_text);
		Tables tables;
		const auto file = parse_text(tables, p_text);
		CHECK(diagnostic_lines(*file) == p_errors);
		CHECK(tree_text(*file, 0) == "File(" + p_tree + ")");
	};
	check("func f():\n\tg(a b, pass, c)\n\th()\n", { "2:6: Expected \",\", found \"b\"." }, "FuncDecl:f(Params=List Body=Block(ExprStmt(PostfixChain(g CallLink!(a b Missing c))) ExprStmt(PostfixChain(h CallLink))))");
	check("var x = [\n\t1 pass,\n\t2,\n\t3 pass,\n\t4,\n]\n", { "2:4: Expected \"]\", found \"pass\".", "4:4: Expected \"]\", found \"pass\"." }, "VarDecl:x(Initializer=ArrayLiteral!(1 2 3 4))");
	check("var x = {\n\t\"a\": [\n\t\t1,\n\t\tsuper \"b\",\n\t],\n\t\"c\": 2,\n}\n", { "4:3: \"super\" can only be called, as in \"super()\" or \"super.step()\"." }, "VarDecl:x(Initializer=DictLiteral(DictEntry(Key=\"a\" Value=ArrayLiteral(1 super \"b\")) DictEntry(Key=\"c\" Value=2)))");
	check("var x = {, a: 1, , {}: func(, int, , bool)}\nvar y\n", { "1:10: Expected an expression, found \",\"." }, "VarDecl:x(Initializer=DictLiteral(Missing DictEntry(Key=a Value=1) Missing DictEntry(Key=DictLiteral Value=Lambda:-(Params=List(Param:int Param:bool) Body=Missing)))) VarDecl:y");
	// The lambda after it, and the block and the rest of the line after them.
	check("func f():\n\tg(a.,\n\t\tfunc():\n\t\t\th())\n", { "2:6: Expected a member name, found \",\"." }, "FuncDecl:f(Params=List Body=Block(ExprStmt(PostfixChain(g CallLink(PostfixChain(a .-) Lambda:-(Params=List Body=Block(ExprStmt(PostfixChain(h CallLink)))))))))");
	check("func f():\n\tif (a pass).b:\n\t\tc()\n", { "2:8: Expected \")\", found \"pass\"." }, "FuncDecl:f(Params=List Body=Block(IfStmt(IfBranch(Condition=PostfixChain(Paren!(a) .b) Body=Block(ExprStmt(PostfixChain(c CallLink)))))))");
	check("@export(a b) var x := 1\n@export @onready(1 2) var y := 2\n", { "1:11: Expected \",\", found \"b\".", "2:20: Expected \",\", found \"2\"." }, "VarDecl!:x{INFERRED}(Initializer=1) VarDecl:y{INFERRED}(Annotations=List!(Annotation:export) Initializer=2)");
	check("func f(a: int, 1, b: int) -> int:\n\treturn a\n", { "1:16: Expected a parameter name, found \"1\"." }, "FuncDecl:f(Params=List(Param:a(Type=int) Param!:- Param:b(Type=int)) Return=int Body=Block(ReturnStmt(a)))");
}

TEST_CASE("a bracket is not closed by one of another shape that closes another") {
	CHECK(errors_of("func f():\n\tfoo(a[1)\n\tx = 1\n") == Errors{ "2:7: \"[\" is never closed." });
	CHECK(errors_of("var a: Array[f(int]\nvar b = 1\n") == Errors{ "1:15: \"(\" is never closed." });
	CHECK(errors_of("func f():\n\tfoo(a]\n\tx = 1\n") == Errors{ "2:7: Expected \")\", found \"]\"." });
	CHECK(errors_of("func f():\n\tfoo(\n\t\tfunc(:\n\t\t\tg(1)\n\t)\n\tx = 1\n") == Errors{ "3:7: \"(\" is never closed." });
	CHECK(errors_of("func f():\n\tfoo(\n\t\ta[1,\n\t\tb,\n\t)\n\tx = 1\n") == Errors{ "3:4: \"[\" is never closed." });
}

// One wrong value in a long literal without its closing bracket. The tokens are
// read a few times each, however long the literal is.
TEST_CASE("a bracket never closed over thousands of lines is one error and one reading") {
	std::string text = "const TABLE = {\n";
	for (int i = 0; i < 3886; i++) {
		text += "\t\"entry " + std::to_string(i) + "\": [" + std::to_string(i) + ", \"text\"],\n";
		text += i == 1000 ? "\t\"wrong\": super \"value\",\n" : "";
	}
	text += "\nfunc f():\n\tpass\n";
	CHECK(errors_of(text) == Errors{ "1:15: \"{\" is never closed." });
	Tables tables;
	for (const std::string &each : { text, text + "}\n", "var a = [\n" + text + "]\n" }) {
		syntax::LexResult lexed = syntax::lex(tables.file("res://test.pet"), base::SourceText::make(each));
		syntax::Parser parser(tables.file("res://test.pet"), lexed);
		parser.run_file();
		CHECK(parser.lines().reads() < 4 * uint64_t(lexed.tokens.size()));
	}
}

TEST_CASE("a closing bracket that closes none is reported as unmatched") {
	CHECK(errors_of("func f():\n\tfoo(a, b))\n") == Errors{ "2:11: This \")\" closes nothing." });
}

TEST_CASE("one cause gives one error") {
	CHECK(errors_of("func f():\n\tif x:\n\t\tpass\n\t  y = 1\n") == Errors{ "4:1: This file is indented with tabs, and this line has spaces." });
	CHECK(errors_of("func f():\n\tpass\n    pass\n") == Errors{ "3:1: This file is indented with tabs, and this line has spaces." });
	CHECK(errors_of("func f():\n    if x:\n        pass\n  y = 1\n") == Errors{ "4:1: The indentation of this line matches no block before it." });
	CHECK(errors_of("func f():\n\tif x > 0\n\t\tpass\n") == Errors{ "2:10: Expected \":\", found the end of the line." });
	CHECK(errors_of("func f()\n\tpass\n") == Errors{ "1:9: Expected \":\", found the end of the line." });
}

TEST_CASE("the lines under what failed keep their statements and report nothing") {
	const Parsed parsed("@rpc\n\tx = 1\n\ty = 2 3\n");
	CHECK(errors_of("@rpc\n\tx = 1\n\ty = 2 3\n") == Errors{ "1:2: @rpc is for functions." });
	const NodeIndex under = parsed.child(parsed.tree().root(), NodeKind::Error, 1);
	REQUIRE(under != syntax::NO_NODE);
	CHECK(parsed.kinds(parsed.child(under, NodeKind::Block)) == Kinds{ NodeKind::AssignStmt, NodeKind::AssignStmt, NodeKind::Error });
}

TEST_CASE("a mistake within a line is reported where it is") {
	CHECK(errors_of("func f():\n\tx = a +\n\ty = 1\n") == Errors{ "2:9: Expected an expression, found the end of the line." });
	// A string goes on to the next lines, as in GDScript (spec §2.2).
	CHECK(errors_of("func f():\n\tvar s = \"abc\n\ty = 1\n") == Errors{ "2:10: Unterminated string." });
	CHECK(errors_of("func f():\n\tvar s = \"abc") == Errors{ "2:10: Unterminated string." });
	CHECK(errors_of("func f():\n\tx = 1\n\t\ty = 2\n") == Errors{ "3:3: This line is indented deeper, but the one before it begins no block." });
}

// Spec §2.2: a string that lacks its closing quote goes on through the code
// after it, up to the next quote, as in GDScript.
TEST_CASE("a syntax error right after a string that spans lines names the line the string starts on") {
	CHECK(joined(errors_of("func f():\n\tlabel.text = \"Hello\n\tprint(\"done\")\n")) == "3:9: Expected the end of the line, found \"done\". The string before it starts on line 2.\n3:13: Unterminated string.\n");
	CHECK(joined(errors_of("func f():\n\tsay(\"Hello\n\tworld\" 2)\n")) == "3:9: Expected \",\", found \"2\". The string before it starts on line 2.\n");
	// Not where the error does not follow the string, nor after one on a line.
	CHECK(joined(errors_of("func f():\n\tsay(\"Hello\n\tworld\")\n\tx = = 1\n")) == "4:6: Expected an expression, found \"=\".\n");
	CHECK(joined(errors_of("func f():\n\tsay(\"Hello world\" 2)\n")) == "2:20: Expected \",\", found \"2\".\n");
}

// B1 criterion (rewrite plan, "按规范的恢复测试"): a syntax error inside a
// function's body ends with that body, and every declaration after it
// parses as it does without the error (parser.h).
TEST_CASE("a syntax error in a function body stays in the body, and the declarations after it parse as without it") {
	const std::string before = "extends Node\n\n\nfunc f() -> void:\n";
	const std::string after = "\n\nvar a := 1\n\n\nfunc g(x: int) -> int:\n\treturn x\n\n\nclass Inner:\n\tvar b := 2\n\n\tfunc h() -> void:\n\t\tpass\n\n\nsignal hit(amount: int)\nenum Kind { NEAR, FAR }\nconst LIMIT := 3\n";
	const std::string clean = "\tvar n := 1\n\tprint(n)";
	const std::string broken[] = {
		"\tvar n := \n\tprint(n)", // an operand missing
		"\tvar n := 1\n\tif n > 0\n\t\tprint(n)", // a colon missing
		"\tvar n := 1\n\tprint(n", // a bracket never closed, at the body's end
		"\tvar n := 1\n\tprint(n,\n\t\tn", // one whose lines go on deeper
		"\tvar n := 1\n\t\t\tprint(n)", // an unexpected indent
		"\tvar = 1\n\tprint(n)", // a name missing
		"\tvar n := 1\n\tprint(n n)", // a comma missing
		"\tfor in [1]:\n\t\tpass", // a loop variable missing
		"\tmatch 1:\n\t\t1 2:\n\t\t\tpass", // a pattern cut short
		"\tvar n := 1 +* 2\n\tprint(n)", // an operator out of place
	};
	const Parsed reference(before + clean + after);
	REQUIRE(reference.file->diagnostics.empty());
	const syntax::SyntaxTree &tree = reference.tree();
	const NodeIndex f = reference.child(tree.root(), NodeKind::FuncDecl);
	std::vector<std::string> expected;
	for (NodeIndex item = f + tree.subtree_size(f); item < tree.size(); item += tree.subtree_size(item)) {
		expected.push_back(shape(*reference.file, item));
	}
	REQUIRE(expected.size() == 6);
	for (const std::string &body : broken) {
		const std::string source = before + body + after;
		INFO(source);
		const Parsed parsed(source);
		CHECK(!parsed.file->diagnostics.empty());
		for (const base::Diagnostic &diagnostic : parsed.file->diagnostics) {
			CHECK(diagnostic.location.span.begin <= uint32_t(before.size() + body.size()));
		}
		const NodeIndex function = parsed.child(parsed.tree().root(), NodeKind::FuncDecl);
		REQUIRE(function != syntax::NO_NODE);
		std::vector<std::string> items;
		for (NodeIndex item = function + parsed.tree().subtree_size(function); item < parsed.tree().size(); item += parsed.tree().subtree_size(item)) {
			items.push_back(shape(*parsed.file, item));
		}
		CHECK(items == expected);
	}
}

// A line in a match block whose only pattern is a value or a call of values
// and that ends without a colon is a statement, as the first line of a
// branch's body is once the branch's own line is cut away (old
// parser.cpp:1124-1146, which
// tests/compiler/syntax-inputs/project/language/release_check.pet meets in the
// recovery check).
TEST_CASE("a value or a call where a match expects a branch, without a colon, is kept as a statement") {
	const Parsed call("func f():\n\tmatch x:\n\t\t\n\t\t\tnotes.append(\"arm\")\n\tnotes.append(\"after\")\n");
	CHECK(diagnostic_lines(*call.file) == Errors{ "4:23: Expected \":\", found the end of the line." });
	const NodeIndex branches = call.tree().slot(call.child(call.body(), NodeKind::MatchStmt), syntax::slot::Match::Branches);
	REQUIRE(call.kinds(branches) == Kinds{ NodeKind::Error });
	CHECK(call.kinds(call.child(branches, NodeKind::Error)) == Kinds{ NodeKind::ExprStmt, NodeKind::Block });
	// The block under it is the old branch's body, its errors reported.
	const Parsed value("func f():\n\tmatch x:\n\t\tcount\n\t\t\tvar y = = 1\n");
	CHECK(diagnostic_lines(*value.file) == Errors{ "3:8: Expected \":\", found the end of the line.", "4:12: Expected an expression, found \"=\"." });
	const NodeIndex kept = value.child(value.tree().slot(value.child(value.body(), NodeKind::MatchStmt), syntax::slot::Match::Branches), NodeKind::Error);
	REQUIRE(value.kinds(kept) == Kinds{ NodeKind::ExprStmt, NodeKind::Block });
	CHECK(value.kinds(value.child(kept, NodeKind::Block)) == Kinds{ NodeKind::VarDecl });
	// A pattern that is no value stays a pattern of its branch.
	const Parsed bind("func f():\n\tmatch x:\n\t\tSome(var y)\n\t\t\tpass\n");
	CHECK(diagnostic_lines(*bind.file) == Errors{ "3:14: Expected \":\", found the end of the line." });
	const NodeIndex branch = bind.tree().slot(bind.child(bind.body(), NodeKind::MatchStmt), syntax::slot::Match::Branches);
	CHECK(bind.kinds(branch) == Kinds{ NodeKind::MatchBranch });
}

// A branch whose body on its line fails at the line's end, not inside a
// statement, leaves the line break to the branches, and the old parser began
// a branch there (parser.cpp:1112-1147), of one pattern that took nothing: its
// Missing node fills the slot. In corpus v2, five scripts with the line of a
// branch cut, as while typing, met this (feedback.pet:98 of Legacy_SM63Redux,
// chat_service.pet:276 of godot-tiny-mmo among them): the cut leaves a string
// open, which takes the lines after it up to the next quote. The last two
// sources are those two cuts, made small.
TEST_CASE("a branch begun where a failed line left its line break has one pattern, a Missing one") {
	const Parsed parsed("func f():\n\tmatch x:\n\t\t1: a b\n\t\t2:\n\t\t\tpass\n");
	CHECK(diagnostic_lines(*parsed.file) == Errors{ "3:8: Expected the end of the line, found \"b\"." });
	const NodeIndex branches = parsed.tree().slot(parsed.child(parsed.body(), NodeKind::MatchStmt), syntax::slot::Match::Branches);
	REQUIRE(parsed.kinds(branches) == Kinds{ NodeKind::MatchBranch, NodeKind::MatchBranch, NodeKind::MatchBranch });
	CHECK(parsed.kinds(parsed.child(branches, NodeKind::MatchBranch, 1)) == Kinds{ NodeKind::Missing, NodeKind::Block });

	const Parsed pattern_cut("func f(x):\n\tmatch x:\n\t\t\"Ne\n\t\t\ty = \":a: Negative\"\n\t\t\"Neutral\":\n\t\t\ty = 2\n\tprint(y)\n");
	CHECK(!pattern_cut.file->diagnostics.empty());
	CHECK(pattern_cut.kinds(pattern_cut.tree().slot(pattern_cut.child(pattern_cut.body(), NodeKind::MatchStmt), syntax::slot::Match::Branches)) == Kinds{ NodeKind::MatchBranch, NodeKind::MatchBranch });

	const Parsed body_cut("func f(channel):\n\tmatch channel:\n\t\t1: return \"World\"\n\t\t_: return \"C\n\tvar out = \"x\"\n");
	CHECK(!body_cut.file->diagnostics.empty());
	CHECK(body_cut.kinds(body_cut.tree().slot(body_cut.child(body_cut.body(), NodeKind::MatchStmt), syntax::slot::Match::Branches)) == Kinds{ NodeKind::MatchBranch, NodeKind::MatchBranch, NodeKind::MatchBranch });
}

// Brackets left open are recovered by lexing again where the parser asks,
// each time at a line break no earlier run asked at (parser.h). Here every
// line opens a bracket that swallows the next, deeper line, so each line needs
// a run of its own; the parse ends, and each bracket is reported once.
TEST_CASE("brackets left open on every line are recovered line by line, each reported once") {
	const int lines = 100;
	std::string source = "func f():\n";
	Errors expected;
	for (int i = 1; i <= lines; i++) {
		source += repeat("\t", i) + "f(b c\n";
		expected.push_back(std::to_string(i + 1) + ":" + std::to_string(i + 2) + ": \"(\" is never closed.");
	}
	CHECK(errors_of(source) == expected);
}
