#include "base/support.h"
#include "compiler/base/stack.h"
#include "compiler/syntax/cst.h"
#include "compiler/syntax/parser.h"
#include "doctest.h"
#include "syntax/conventions.h"

#include <algorithm>
#include <memory>
#include <string>
#include <utility>
#include <vector>

namespace petrichor::tests {

namespace {

using syntax::BinaryOp;
using syntax::NodeIndex;
using syntax::NodeKind;
using syntax::ParsedFile;
using syntax::SyntaxTree;
using syntax::UnaryOp;

const char *const NESTED_TOO_DEEP = "Code nested more than 256 levels deep would overflow the compiler's stack; split it up, as into variables or functions.";

std::string repeat(const std::string &p_text, int p_count) {
	std::string result;
	result.reserve(p_text.size() * size_t(p_count));
	for (int i = 0; i < p_count; i++) {
		result += p_text;
	}
	return result;
}

// The old tests' in_function() (tests/compiler/helpers.cpp:379-395).
std::string in_function(const std::string &p_body) {
	std::string result = "extends Node\n\nfunc f() -> void:\n";
	size_t start = 0;
	while (start <= p_body.size()) {
		const size_t end = p_body.find('\n', start);
		result += "\t" + p_body.substr(start, end == std::string::npos ? std::string::npos : end - start) + "\n";
		if (end == std::string::npos) {
			break;
		}
		start = end + 1;
	}
	return result;
}

std::shared_ptr<const ParsedFile> file_of(const std::string &p_text) {
	Tables tables;
	return parse_text(tables, p_text);
}

std::shared_ptr<const ParsedFile> expression_of(const std::string &p_text) {
	Tables tables;
	return syntax::parse_expression(tables.file("res://expression"), base::SourceText::make(p_text));
}

std::string messages(const ParsedFile &p_file) {
	std::string text;
	for (const std::string &line : diagnostic_lines(p_file)) {
		text += line + "\n";
	}
	return text;
}

bool has_message(const std::string &p_source, const std::string &p_text) {
	return messages(*file_of(p_source)).find(p_text) != std::string::npos;
}

std::vector<std::string> plain_messages(const ParsedFile &p_file) {
	std::vector<std::string> result;
	for (const base::Diagnostic &diagnostic : p_file.diagnostics) {
		result.push_back(diagnostic.message);
	}
	return result;
}

std::vector<NodeIndex> parts_of(const SyntaxTree &p_tree, NodeIndex p_node) {
	std::vector<NodeIndex> parts;
	if (p_node == syntax::NO_NODE) {
		return parts;
	}
	for (const NodeIndex child : p_tree.children(p_node)) {
		if (p_tree.kind(child) != NodeKind::Error) {
			parts.push_back(child);
		}
	}
	return parts;
}

// The expression that parse_expression() parsed: the File's first part.
NodeIndex root_expression(const ParsedFile &p_file) {
	const std::vector<NodeIndex> parts = parts_of(p_file.tree, p_file.tree.root());
	return parts.empty() ? syntax::NO_NODE : parts[0];
}

// The first node of a kind, in preorder.
NodeIndex first_of(const ParsedFile &p_file, NodeKind p_kind) {
	for (NodeIndex node = 0; node < p_file.tree.size(); node++) {
		if (p_file.tree.kind(node) == p_kind) {
			return node;
		}
	}
	return syntax::NO_NODE;
}

std::string shape(const ParsedFile &p_file, NodeIndex p_node) {
	return p_node == syntax::NO_NODE ? std::string("none") : sexpr(p_file, p_node);
}

// The attribute bytes of the nodes of a kind, in preorder.
std::vector<uint8_t> attrs_of(const ParsedFile &p_file, NodeKind p_kind) {
	std::vector<uint8_t> attrs;
	for (NodeIndex node = 0; node < p_file.tree.size(); node++) {
		if (p_file.tree.kind(node) == p_kind) {
			attrs.push_back(p_file.tree.attrs(node));
		}
	}
	return attrs;
}

// The parts of the body of the file's first function.
std::vector<NodeIndex> function_body(const ParsedFile &p_file) {
	const NodeIndex function = first_of(p_file, NodeKind::FuncDecl);
	if (function == syntax::NO_NODE || !p_file.tree.has(function, syntax::slot::Func::Body)) {
		return {};
	}
	return parts_of(p_file.tree, p_file.tree.slot(function, syntax::slot::Func::Body));
}

const char *binary_text(BinaryOp p_op) {
	switch (p_op) {
		case BinaryOp::Or:
			return "or";
		case BinaryOp::And:
			return "and";
		case BinaryOp::In:
		case BinaryOp::NotIn:
			return "in";
		case BinaryOp::Equal:
			return "==";
		case BinaryOp::NotEqual:
			return "!=";
		case BinaryOp::Less:
			return "<";
		case BinaryOp::LessEqual:
			return "<=";
		case BinaryOp::Greater:
			return ">";
		case BinaryOp::GreaterEqual:
			return ">=";
		case BinaryOp::BitOr:
			return "|";
		case BinaryOp::BitXor:
			return "^";
		case BinaryOp::BitAnd:
			return "&";
		case BinaryOp::ShiftLeft:
			return "<<";
		case BinaryOp::ShiftRight:
			return ">>";
		case BinaryOp::Add:
			return "+";
		case BinaryOp::Subtract:
			return "-";
		case BinaryOp::Multiply:
			return "*";
		case BinaryOp::Divide:
			return "/";
		case BinaryOp::Modulo:
			return "%";
		case BinaryOp::Power:
			return "**";
	}
	return "?";
}

// An expression with each operation in parentheses, as parsed, in the form of
// the old test (tests/compiler/test_conventions.cpp:116-138), so that its
// expectations carry over unchanged: the old tree had `!` as `not`, `a not in
// b` as `not (a in b)`, a call as one node and no node for parentheses.
std::string grouped(const ParsedFile &p_file, NodeIndex p_node) {
	if (p_node == syntax::NO_NODE) {
		return "(none)";
	}
	const SyntaxTree &tree = p_file.tree;
	const std::vector<NodeIndex> parts = parts_of(tree, p_node);
	const auto part = [&](size_t p_index) { return p_index < parts.size() ? grouped(p_file, parts[p_index]) : std::string("(none)"); };
	switch (tree.kind(p_node)) {
		case NodeKind::BinaryChain: {
			std::string text = part(0);
			for (uint32_t i = 1; i < parts.size(); i++) {
				const BinaryOp op = syntax::binary_operator(tree, p_file.tokens, p_node, i);
				text = "(" + text + " " + binary_text(op) + " " + part(i) + ")";
				if (op == BinaryOp::NotIn) {
					text = "(not " + text + ")";
				}
			}
			return text;
		}
		case NodeKind::Unary: {
			const UnaryOp op = syntax::unary_operator(tree, p_file.tokens, p_node);
			const char *prefix = op == UnaryOp::Not ? "not " : (op == UnaryOp::Negate ? "-" : (op == UnaryOp::Plus ? "+" : "~"));
			return "(" + std::string(prefix) + part(0) + ")";
		}
		case NodeKind::Await:
			return "(await " + part(0) + ")";
		case NodeKind::TypeTest:
			return "(" + part(0) + " is T)";
		case NodeKind::Cast:
			return "(" + part(0) + " as T)";
		case NodeKind::TernaryChain: {
			std::string text = part(parts.size() - 1);
			for (size_t link = parts.size() / 2; link-- > 0;) {
				text = "(" + part(2 * link) + " if " + part(2 * link + 1) + " else " + text + ")";
			}
			return text;
		}
		case NodeKind::PostfixChain: {
			std::string text = part(0);
			for (size_t i = 1; i < parts.size(); i++) {
				if (tree.kind(parts[i]) == NodeKind::MemberLink) {
					const syntax::TokenIndex name = syntax::name_token(tree, p_file.tokens, parts[i]);
					text += "." + (name == syntax::NO_TOKEN ? std::string() : std::string(p_file.tokens.text(name)));
				} else {
					text += tree.kind(parts[i]) == NodeKind::CallLink ? "()" : "[]";
				}
			}
			return text;
		}
		case NodeKind::Paren:
			return part(0);
		default: {
			const base::Span span = tree.span(p_file.tokens, p_node);
			return std::string(p_file.text().text().substr(span.begin, span.size()));
		}
	}
}

} // namespace

// GDScript takes a prefix operator wherever an operand starts, and the
// operator takes what follows by its own precedence: `not` and `!` up to an
// `and`, an `or` or a conditional, a sign and `~` up to a `**`, `await` only
// calls, members and subscripts (modules/gdscript/gdscript_parser.cpp:2799-2810,
// 2948-2990, 3009-3017, 3226-3240; 6b1d992). The cases and their trees are
// the old test's (tests/compiler/test_conventions.cpp:147-180).
TEST_CASE("a prefix operator starts any operand and takes what follows as in GDScript (spec §1.2)") {
	const std::pair<const char *, const char *> trees[] = {
		{ "a == not b", "(a == (not b))" },
		{ "a == not b == c", "(a == (not (b == c)))" },
		{ "a != !b", "(a != (not b))" },
		{ "a < not b in c", "(a < (not (b in c)))" },
		{ "a not in not b", "(not (a in (not b)))" },
		{ "a + not b * c", "(a + (not (b * c)))" },
		{ "a % not b.c()", "(a % (not b.c()))" },
		{ "a | not b << c", "(a | (not (b << c)))" },
		{ "a ** not b", "(a ** (not b))" },
		{ "a == not b and c == not d or e", "(((a == (not b)) and (c == (not d))) or e)" },
		{ "a == not b if c else d", "((a == (not b)) if c else d)" },
		{ "a == not b as T", "((a == (not b)) as T)" },
		{ "a == not not b", "(a == (not (not b)))" },
		{ "-not b == c", "(-(not (b == c)))" },
		{ "a * ~!b", "(a * (~(not b)))" },
		{ "a ** -b ** c", "(a ** (-(b ** c)))" },
		{ "a ** await b ** c", "((a ** (await b)) ** c)" },
		{ "await not b", "(await (not b))" },
		{ "await b ** c", "((await b) ** c)" },
		{ "await b.c() is T", "((await b.c()) is T)" },
		{ "-await b ** c", "(-((await b) ** c))" },
		{ "await -b ** c", "(await (-(b ** c)))" },
		{ "not a is T", "(not (a is T))" },
		{ "a + +b ** c", "(a + (+(b ** c)))" },
		{ "a ** +not b", "(a ** (+(not b)))" },
	};
	for (const auto &[source, tree] : trees) {
		const auto file = expression_of(source);
		CHECK((file->has_errors() ? source + std::string(": ") + file->diagnostics.front().message : grouped(*file, root_expression(*file))) == std::string(tree));
	}
}

// Spec §2.4, §3.11; the syntax errors of tests/compiler/test_lambdas.cpp:42-53
// and 121, and the function types the spec writes.
TEST_CASE("a function type leaves out only its last parameters, never has default values, and may be None only in parentheses") {
	CHECK(has_message(in_function("var f: func(int = ..., String) = func(a := 0, b := \"\"): pass"), "Only the last parameters of a function type may be left out"));
	CHECK(has_message(in_function("var f: func(int = 1) = func(a := 0): pass"), "Expected \"...\", as a function type has no default values"));
	CHECK(has_message("extends Node\nvar f: func(int)? = null\n", "A function type that may be None is written in parentheses, as (func(int))?."));

	const auto elided = file_of(in_function("var f: func(int, String = ...) = func(a: int, b := \"\"): pass"));
	CHECK(messages(*elided).empty());
	CHECK(attrs_of(*elided, NodeKind::FuncTypeParam) == std::vector<uint8_t>{ 0, syntax::attr::ELIDED });

	const auto written = file_of("extends Node\nvar filter: (func(Enemy) -> bool)? = None\nvar load_level: async func(String) -> Level\n");
	CHECK(messages(*written).empty());
	CHECK(shape(*written, first_of(*written, NodeKind::ParenType)) == "ParenType(FuncType(List(FuncTypeParam(TypeName(Enemy))) TypeName(bool)))");
	CHECK(attrs_of(*written, NodeKind::ParenType) == std::vector<uint8_t>{ 1 });
	CHECK(attrs_of(*written, NodeKind::FuncType) == std::vector<uint8_t>{ 0, syntax::attr::ASYNC });
}

// The layouts of tests/compiler/test_lambdas.cpp:172-179: blocks inside
// brackets, several statements on one line, a lambda's block that ends with
// the bracket around it.
TEST_CASE("lambdas over several lines inside brackets, and several on one line (spec §3.11)") {
	const std::string sources[] = {
		in_function("var fs: Array[Callable] = [\n\tfunc():\n\t\treturn 1,\n\tfunc():\n\t\treturn 2,\n]\nprint(fs.size())"),
		in_function("var f := func():\n\tprint(1)\n\tprint(2)\nf.call()"),
		in_function("var f := func(): print(1); print(2)\nf.call()"),
		in_function("child_entered_tree.connect(func(node):\n\tif node.name == &\"a\":\n\t\tprint(1)\n\tchild_entered_tree.connect(func(other):\n\t\tprint(other.name)\n\t)\n)\nprint(2)"),
		in_function("child_entered_tree.connect(func(node):\n\tprint(node.name))\nprint(2)"),
		"extends Node\nvar on_hit := func(amount: int): print(amount)\nfunc f() -> void:\n\ton_hit.call(3)\n",
	};
	for (const std::string &source : sources) {
		CAPTURE(source);
		CHECK(messages(*file_of(source)).empty());
		check_syntax({ "lambdas", source });
	}
}

// GDScript ends the expression around a lambda at the end of its block, so
// the next line begins a statement, as after a lambda on one line followed by
// `pass` (modules/gdscript/gdscript_parser.cpp:2027-2045, 2820; 6b1d992). The
// cases are tests/compiler/test_lambdas.cpp:214-246. Besides the errors, the
// body has a statement for the next line in both forms, so that nothing on it
// joined the lambda's expression, which `-1` would without an error.
TEST_CASE("the block of a lambda ends the expression around it, and the next line begins a statement (spec §3.11)") {
	const auto parse = [](const std::string &p_lambda, const std::string &p_next) {
		return file_of("extends Node\n\nvar items: Array = []\n\n\nfunc f(c: bool) -> void:\n\tvar g: Callable\n" + p_lambda + p_next);
	};
	const std::pair<std::string, std::string> lambdas[] = {
		{ "\tvar h := func(x: int) -> void:\n\t\tprint(x)\n", "\tvar h := func(x: int) -> void: print(x)\n\tpass\n" },
		{ "\tg = func(x: int) -> void:\n\t\tprint(x)\n", "\tg = func(x: int) -> void: print(x)\n\tpass\n" },
	};
	const char *const next_lines[] = {
		"\tif c:\n\t\tprint(g)\n",
		"\tif c:\n\t\tpass\n\telif not c:\n\t\tpass\n\telse:\n\t\tprint(g)\n",
		"\t%Hud.hide()\n",
		"\t(items).append(g)\n",
		"\t[items].clear()\n",
		"\t.call(1)\n",
		"\t-1\n",
		"\t* 2\n",
		"\tnot in items\n",
		"\tis Node\n",
		"\tas Node\n",
		"\t?\n",
		"\telse:\n\t\tpass\n",
	};
	for (const std::pair<std::string, std::string> &forms : lambdas) {
		for (const std::string next : next_lines) {
			CAPTURE(forms.first);
			CAPTURE(next);
			const auto with_block = parse(forms.first, next);
			const auto with_line = parse(forms.second, next);
			CHECK(diagnostic_lines(*with_block) == diagnostic_lines(*with_line));
			CHECK(function_body(*with_block).size() + 1 == function_body(*with_line).size());
		}
	}
	// An `else` after the block belongs to the `if` around the lambda.
	CHECK(messages(*parse("\tif c:\n\t\tg = func(x: int) -> void:\n\t\t\tprint(x)\n", "\telse:\n\t\tprint(g)\n")).empty());
}

// Spec §5.6: `..` stands for the rest of an array or a dictionary, so it comes
// last (tests/compiler/test_match.cpp:51-63).
TEST_CASE("`..` ends an array pattern") {
	const std::string head = "func f(a: Array[int], d: Dictionary[String, int], h: Dictionary[float, String], p: PackedStringArray, s: String) -> int:\n";
	CHECK(has_message(head + "\tmatch a:\n\t\t[.., 1]:\n\t\t\tpass\n\treturn 0\n", "`..` ends an array pattern."));
	CHECK(has_message(head + "\tmatch a:\n\t\tHit(.., damage = 1):\n\t\t\tpass\n\treturn 0\n", "`..` ends a constructor pattern."));
	CHECK(has_message(head + "\tmatch a:\n\t\tHit(.., ..):\n\t\t\tpass\n\treturn 0\n", "`..` ends a constructor pattern."));
	const auto broken = file_of(head + "\tmatch a:\n\t\tHit[1](x):\n\t\t\tpass\n\treturn 0\n");
	CHECK(shape(*broken, first_of(*broken, NodeKind::ConstructorPattern)) == "ConstructorPattern(TypeName(TypeSegment(Missing Error)) List(ValuePattern(x)))");
	const auto valid = file_of(head + "\tmatch a:\n\t\t[1, var x, ..]:\n\t\t\treturn x\n\tmatch d:\n\t\t{\"hp\": var hp, \"mp\"}:\n\t\t\treturn hp\n\tmatch h:\n\t\t{1: var name}:\n\t\t\treturn name.length()\n\treturn 0\n");
	CHECK(messages(*valid).empty());
	CHECK(shape(*valid, first_of(*valid, NodeKind::ArrayPattern)) == "ArrayPattern(ValuePattern(1) var x ..)");
	CHECK(shape(*valid, first_of(*valid, NodeKind::DictPattern)) == "DictPattern(DictPatternEntry(\"hp\" var hp) DictPatternEntry(\"mp\"))");
}

// Spec 01 §1.4.2: one style per literal, and a key before "=" is an
// identifier or a String literal.
TEST_CASE("a dictionary is written with \":\" or \"=\" after every key, not both") {
	CHECK(has_message(in_function("var d: Dictionary[String, int] = {a = 1, \"b\": 2}"), "not both"));
	CHECK(has_message(in_function("var d: Dictionary[String, int] = {\"b\": 2, a = 1}"), "not both"));
	for (const char *key : { "1", "&\"a\"", "^\"a\"", "(\"a\")", "a.b" }) {
		CHECK(has_message(in_function("var d = {" + std::string(key) + " = 2}"), "A key written with \"=\" is a name or a string, as in { key = value }."));
	}
	const std::pair<const char *, const char *> literals[] = {
		{ "{ A = 1, \"b\" = 2, r'c' = A }", "DictLiteral(NamedEntry(1) NamedEntry(2) NamedEntry(A))" },
		{ "{ A: 1, \"b\": A }", "DictLiteral(DictEntry(A 1) DictEntry(\"b\" A))" },
	};
	for (const auto &[source, tree] : literals) {
		const auto file = expression_of(source);
		CHECK((file->has_errors() ? messages(*file) : shape(*file, root_expression(*file))) == std::string(tree));
	}
}

// Spec §7.1: `$` and `%` begin a node path where an operand begins, whose
// parts may have whitespace between them (tests/compiler/test_formatter.cpp:110,
// 116, 119); after an operand `%` is the remainder.
TEST_CASE("a node path after $ or % may have whitespace between its parts") {
	const auto paths = expression_of("$Head / Camera.position+%Name . position+$\"../Level\".position");
	CHECK(messages(*paths).empty());
	CHECK(shape(*paths, root_expression(*paths)) == "BinaryChain(PostfixChain($Head / Camera .position) PostfixChain(%Name . position) PostfixChain($\"../Level\" .position))");
	const auto remainder = expression_of("x%2+7 % A.N");
	CHECK(messages(*remainder).empty());
	CHECK(shape(*remainder, root_expression(*remainder)) == "BinaryChain(BinaryChain(x 2) BinaryChain(7 PostfixChain(A .N)))");
	CHECK(messages(*expression_of("$")) == "1:2: Expected a node path after \"$\", found line break.\n");
}

// A call takes the place of the name or member it calls, as before
// (src/compiler/parser.cpp:680-695): what other values give is not called.
// The old parser kept no node for parentheses (parser.cpp:834-839), so a name
// or member in them is called too, as GDScript calls `(int)(x)`; real scripts
// write such C-style casts (corpus v3, e.g. GodotTactics
// Scripts/Controller/ExperienceManager.gd:29).
TEST_CASE("a call follows only a name or a member, in parentheses or not") {
	const std::pair<const char *, const char *> calls[] = {
		{ "a.b(x)", "PostfixChain(a .b CallLink(x))" },
		{ "super(x).f().g[0]", "PostfixChain(super CallLink(x) .f () .g SubscriptLink(0))" },
		{ "(int)(x)", "PostfixChain(Paren(int) CallLink(x))" },
		{ "(a.b)(x)", "PostfixChain(Paren(PostfixChain(a .b)) CallLink(x))" },
		{ "((f))(x)", "PostfixChain(Paren(Paren(f)) CallLink(x))" },
		// The brackets may hold a type argument (spec 01 §1.4.2).
		{ "a[b](x)", "PostfixChain(a SubscriptLink(b) CallLink(x))" },
		{ "a[b.c[d]?](x)", "PostfixChain(a SubscriptLink(PostfixChain(b .c SubscriptLink(d) ?)) CallLink(x))" },
	};
	for (const auto &[source, tree] : calls) {
		const auto file = expression_of(source);
		CHECK((file->has_errors() ? source + std::string(": ") + messages(*file) : shape(*file, root_expression(*file))) == std::string(tree));
	}
	const std::pair<const char *, const char *> not_calls[] = {
		{ "f()()", "1:4: \"(\" calls only a name, a member or what has type arguments; a function value is called with .call(...).\n" },
		{ "a[0](x)", "1:5: \"(\" calls only a name, a member or what has type arguments; a function value is called with .call(...).\n" },
		{ "a[b + 1](x)", "1:9: \"(\" calls only a name, a member or what has type arguments; a function value is called with .call(...).\n" },
		{ "a[b][c](x)", "1:8: \"(\" calls only a name, a member or what has type arguments; a function value is called with .call(...).\n" },
		{ "a[0][1](x)", "1:8: \"(\" calls only a name, a member or what has type arguments; a function value is called with .call(...).\n" },
		{ "(f())(x)", "1:6: \"(\" calls only a name, a member or what has type arguments; a function value is called with .call(...).\n" },
		{ "(a + b)(x)", "1:8: \"(\" calls only a name, a member or what has type arguments; a function value is called with .call(...).\n" },
	};
	for (const auto &[source, error] : not_calls) {
		CHECK(source + std::string(": ") + messages(*expression_of(source)) == source + std::string(": ") + error);
	}
}

// B1's criterion (rewrite plan B1): a chain is a list whatever its length,
// parsed and walked on a 512 KiB thread, and spec §2.7 still counts its links,
// so a chain past the limit is one error.
TEST_CASE("chains of 100,000 links are lists that parse and walk on a small stack, with one error each") {
	const std::string head = "extends Node\n\nfunc f() -> void:\n\tvar c := true\n\tvar x = ";
	struct Chain {
		NodeKind kind;
		std::string source;
		uint32_t children;
	};
	const Chain chains[] = {
		{ NodeKind::BinaryChain, head + "1" + repeat(" + 1", 99999) + "\n", 100000 },
		{ NodeKind::PostfixChain, head + "\"a\"" + repeat(".to_upper()", 50000) + "\n", 100001 },
		{ NodeKind::TernaryChain, head + repeat("1 if c else ", 100000) + "1\n", 200001 },
	};
	for (const Chain &chain : chains) {
		CAPTURE(syntax::node_kind_name(chain.kind));
		std::shared_ptr<const ParsedFile> file;
		uint32_t children = 0;
		uint32_t walked = 0;
		const bool ran = base::run_on_stack(base::TEST_STACK_BYTES, [&] {
			file = file_of(chain.source);
			const NodeIndex found = first_of(*file, chain.kind);
			children = found == syntax::NO_NODE ? 0 : file->tree.child_count(found);
			syntax::Walker walker(file->tree, file->tree.root());
			syntax::Walker::Step step;
			while (walker.next(step)) {
				walked += step.exit ? 0 : 1;
			}
		});
		REQUIRE(ran);
		CHECK(children == chain.children);
		CHECK(walked == file->tree.size());
		CHECK(plain_messages(*file) == std::vector<std::string>{ NESTED_TOO_DEEP });
	}
}

// Code nested past spec §2.7's limit is one error, and what lies past it one
// TooDeep node, so no path in the tree is longer than MAX_TREE_DEPTH (cst.h).
// A cast or a type test is a node around what it applies to, not a list, so
// past the limit the rest of the line is not parsed (old parser.cpp:131-147).
// A ternary chain goes on flat past the limit, and brackets nested past it in
// a later part follow from the same error: the old parser skipped the rest of
// the line after it.
TEST_CASE("code nested far past the limit is one error and keeps the tree's depth bounded") {
	const std::string head = "extends Node\n\nfunc f() -> void:\n\tvar c := true\n\tvar x = ";
	const std::pair<std::string, int> sources[] = {
		{ head + repeat("(", 20000) + "1" + repeat(")", 20000) + "\n", 1 },
		{ head + "1" + repeat(" as int", 20000) + "\n", 0 },
		{ head + "1" + repeat(" is int", 20000) + "\n", 0 },
		{ head + repeat("1 if c else ", 300) + repeat("(", 255) + "1" + repeat(")", 255) + "\n", 1 },
	};
	for (const std::pair<std::string, int> &nesting : sources) {
		CAPTURE(nesting.first.substr(0, 120));
		std::shared_ptr<const ParsedFile> file;
		int too_deep = 0;
		size_t depth = 0;
		const bool ran = base::run_on_stack(base::TEST_STACK_BYTES, [&] {
			file = file_of(nesting.first);
			syntax::Walker walker(file->tree, file->tree.root());
			syntax::Walker::Step step;
			while (walker.next(step)) {
				if (!step.exit) {
					too_deep += file->tree.kind(step.node) == NodeKind::TooDeep ? 1 : 0;
					depth = std::max(depth, walker.open().size());
				}
			}
		});
		REQUIRE(ran);
		CHECK(plain_messages(*file) == std::vector<std::string>{ NESTED_TOO_DEEP });
		CHECK(too_deep == nesting.second);
		CHECK(depth <= syntax::MAX_TREE_DEPTH);
	}
}

// The parser's own share of the stack budget (rewrite plan B0, B6b): code at
// spec §2.7's limit, in the shapes of tests/compiler/test_nesting.cpp that
// recurse deepest in the parser, parses on a 512 KiB thread.
TEST_CASE("brackets, calls and lambdas nested to the limit parse on a 512 KiB stack") {
	const auto in_body = [](const std::string &p_open, const std::string &p_close) {
		return "extends Node\n\nfunc f() -> void:\n\tvar c := true\n\tvar s := \"a\"\n\tvar x = " + repeat(p_open, 254) + "1" + repeat(p_close, 254) + "\n\tprint(x)\n";
	};
	const std::string sources[] = {
		in_body("(", ")"),
		in_body("absi(", ")"),
		in_body("[", "]"),
		// Each lambda is an expression and its return a statement inside it.
		"extends Node\n\nfunc f() -> void:\n\tvar x = " + repeat("func(): return ", 127) + "1\n",
	};
	for (const std::string &source : sources) {
		CAPTURE(source.substr(0, 120));
		std::shared_ptr<const ParsedFile> file;
		const bool ran = base::run_on_stack(base::TEST_STACK_BYTES, [&] { file = file_of(source); });
		REQUIRE(ran);
		CHECK(messages(*file).empty());
	}
}

} // namespace petrichor::tests
