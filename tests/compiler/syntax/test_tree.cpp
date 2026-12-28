#include "base/support.h"
#include "compiler/base/stack.h"
#include "compiler/syntax/cst.h"
#include "compiler/syntax/tree_builder.h"
#include "doctest.h"
#include "syntax/conventions.h"
#include "syntax/tree_text.h"

#include <algorithm>
#include <memory>
#include <set>
#include <string>
#include <utility>
#include <vector>

namespace petrichor::tests {

namespace {

using syntax::NodeIndex;
using syntax::NodeKind;
using syntax::TokenIndex;
using syntax::TokenKind;
using syntax::TreeBuilder;

// A file whose tokens are given by hand, so that the builder's tests need no
// lexer and no parser.
std::unique_ptr<syntax::ParsedFile> by_hand(const std::string &p_text, const std::vector<std::pair<TokenKind, uint32_t>> &p_tokens) {
	auto file = std::make_unique<syntax::ParsedFile>();
	std::vector<TokenKind> kinds;
	std::vector<uint32_t> offsets;
	for (const std::pair<TokenKind, uint32_t> &token : p_tokens) {
		kinds.push_back(token.first);
		offsets.push_back(token.second);
	}
	file->tokens = syntax::TokenArray(base::SourceText::make(p_text), std::move(kinds), std::move(offsets));
	file->lines = base::LineTable(p_text);
	return file;
}

// A node that takes the tokens up to `p_end` and no child.
TreeBuilder::Done leaf(TreeBuilder &r_builder, NodeKind p_kind, TokenIndex p_end) {
	const TreeBuilder::Marker marker = r_builder.open();
	r_builder.consume_until(p_end);
	return r_builder.close(marker, p_kind);
}

// Each node in preorder: its kind, token range and subtree size.
std::string layout(const syntax::SyntaxTree &p_tree) {
	std::string text;
	for (NodeIndex node = 0; node < p_tree.size(); node++) {
		text += (node ? " " : "") + std::string(syntax::node_kind_name(p_tree.kind(node))) + "[" + std::to_string(p_tree.begin_token(node)) + "," + std::to_string(p_tree.end_token(node)) + ")" + std::to_string(p_tree.subtree_size(node));
	}
	return text;
}

constexpr uint8_t bit(uint8_t p_slot) {
	return uint8_t(1u << p_slot);
}

// The block of a function that has only this statement, as text.
std::string statement(const std::string &p_text) {
	Tables tables;
	const auto parsed = parse_text(tables, "func f():\n\t" + p_text + "\n");
	const syntax::SyntaxTree &tree = parsed->tree;
	NodeIndex block = 0;
	while (block + 1 < tree.size() && tree.kind(block) != NodeKind::Block) {
		block++;
	}
	return tree_text(*parsed, block);
}

} // namespace

TEST_CASE("the text of a tree says its names, literals, operators and what the parser skipped") {
	CHECK(statement("a = -b * 2 + c.if") == "Block(AssignStmt:=(Target=a Value=BinaryChain(BinaryChain(Unary:-(b) * 2) + PostfixChain(c .if))))");
	CHECK(statement("x >>= a not in b in c") == "Block(AssignStmt:>>=(Target=x Value=BinaryChain(a not in b in c)))");
	CHECK(statement("return -9223372036854775808") == "Block(ReturnStmt(Unary:-(2^63)))");
	CHECK(statement("return 0xFFFFFFFFFFFFFFFF") == "Block(ReturnStmt(-1))");
	CHECK(statement("f(.5, \"a\\u00e9\\n\", &\"s\", ^\"p\", true, null, None)") == "Block(ExprStmt(PostfixChain(f CallLink(0.500000 \"a\xC3\xA9\n\" &\"s\" ^\"p\" true null None))))");
	CHECK(statement("super.g($A/\"../b c\"/%D, %E, k = $/root)") == "Block(ExprStmt(PostfixChain(super .g CallLink($\"A/../b c/%D\" $\"%E\" NamedArg:k($\"/root\")))))");
	CHECK(statement("x = {a = 1, \"b\\t\" = 2, r\"c\\t\" = 3}") == "Block(AssignStmt:=(Target=x Value=DictLiteral(NamedEntry:\"a\"(1) NamedEntry:\"b\t\"(2) NamedEntry:\"c\\t\"(3))))");
	CHECK(statement("var x: A.B[C]? = y as (func(D = ...) -> E)?\?") == "Block(VarDecl:x(Type=A.B[C]? Initializer=Cast(Operand=y Type=(FuncType(Params=List(FuncTypeParam{ELIDED}(D)) Return=E))?\?)))");
	CHECK(statement("a if b else c if d else e") == "Block(ExprStmt(TernaryChain(a b c d e)))");
	CHECK(statement("a; return") == "Block(ExprStmt(a) ReturnStmt)");
	// A part that is not there, tokens skipped in an expression and in a
	// block, names and a path that break off.
	CHECK(statement("a +") == "Block(ExprStmt(BinaryChain(a + Missing)))");
	CHECK(statement("f(a pass)") == "Block(ExprStmt(PostfixChain(f CallLink!(a))))");
	CHECK(statement("a.") == "Block(ExprStmt(PostfixChain(a .-)))");
	CHECK(statement("var x: A.") == "Block(VarDecl:x(Type=A.!))");
	CHECK(statement("a = $") == "Block(AssignStmt:=(Target=a Value=$cut))");
	CHECK(statement("a\n\t\tb") == "Block(ExprStmt(a) Error)");
}

TEST_CASE("a chain made a parent after its first part is laid out in preorder before it") {
	const auto file = by_hand("a + b as T\n", { { TokenKind::Identifier, 0 }, { TokenKind::Plus, 2 }, { TokenKind::Identifier, 4 }, { TokenKind::As, 6 }, { TokenKind::Identifier, 9 }, { TokenKind::Newline, 10 }, { TokenKind::EndOfFile, 11 } });
	TreeBuilder builder(file->tokens);
	const TreeBuilder::Marker root = builder.open();
	const TreeBuilder::Marker statement = builder.open();
	const TreeBuilder::Marker sum = builder.precede(leaf(builder, NodeKind::Name, 1));
	builder.consume_until(2);
	leaf(builder, NodeKind::Name, 3);
	const TreeBuilder::Done chain = builder.close(sum, NodeKind::BinaryChain);
	CHECK(chain.kind == NodeKind::BinaryChain);
	const TreeBuilder::Marker cast = builder.precede(chain);
	builder.consume_until(4);
	leaf(builder, NodeKind::TypeName, 5);
	CHECK(builder.open_depth() == 3);
	builder.close(cast, NodeKind::Cast, bit(syntax::slot::Typed::Operand) | bit(syntax::slot::Typed::Type));
	builder.close(statement, NodeKind::ExprStmt, bit(syntax::slot::Single::Value));
	builder.consume_until(7);
	builder.close(root, NodeKind::File);
	CHECK(builder.position() == 7);
	file->tree = builder.finish();

	const syntax::SyntaxTree &tree = file->tree;
	CHECK(layout(tree) == "File[0,7)7 ExprStmt[0,5)6 Cast[0,5)5 BinaryChain[0,3)3 Name[0,1)1 Name[2,3)1 TypeName[4,5)1");
	CHECK(sexpr(*file, tree.root()) == "File(ExprStmt(Cast(BinaryChain(a b) T)))");
	CHECK(syntax::binary_operator(tree, file->tokens, 3, 1) == syntax::BinaryOp::Add);
	CHECK(syntax::binary_operator_token(tree, file->tokens, 3, 1) == 1);
	CHECK(syntax::lead_token(tree, file->tokens, 2) == 3);
	CHECK(tree.slot(2, syntax::slot::Typed::Type) == 6);
	CHECK(tree.span(file->tokens, 2) == base::Span{ 0, 10 });
}

TEST_CASE("an abandoned node leaves its children and tokens to its parent") {
	const auto file = by_hand("a\n", { { TokenKind::Identifier, 0 }, { TokenKind::Newline, 1 }, { TokenKind::EndOfFile, 2 } });
	const auto build = [&](int p_way) {
		TreeBuilder builder(file->tokens);
		const TreeBuilder::Marker root = builder.open();
		switch (p_way) {
			case 0: { // With a child.
				const TreeBuilder::Marker dropped = builder.open();
				leaf(builder, NodeKind::Name, 1);
				builder.abandon(dropped);
				break;
			}
			case 1: // Before anything else.
				builder.abandon(builder.open());
				leaf(builder, NodeKind::Name, 1);
				break;
			case 2: { // Made by precede(), after taking a token.
				const TreeBuilder::Marker dropped = builder.precede(leaf(builder, NodeKind::Name, 1));
				builder.consume_until(2);
				builder.abandon(dropped);
				break;
			}
			default: { // Made by precede(), and made again.
				const TreeBuilder::Done name = leaf(builder, NodeKind::Name, 1);
				builder.abandon(builder.precede(name));
				builder.close(builder.precede(name), NodeKind::ExprStmt, bit(syntax::slot::Single::Value));
				break;
			}
		}
		builder.consume_until(3);
		builder.close(root, NodeKind::File);
		return layout(builder.finish());
	};
	CHECK(build(0) == "File[0,3)2 Name[0,1)1");
	CHECK(build(1) == "File[0,3)2 Name[0,1)1");
	CHECK(build(2) == "File[0,3)2 Name[0,1)1");
	CHECK(build(3) == "File[0,3)3 ExprStmt[0,1)2 Name[0,1)1");
}

TEST_CASE("a missing part is an empty Missing node at the token before which it was expected, and fills its slot") {
	const auto file = by_hand("x = \n", { { TokenKind::Identifier, 0 }, { TokenKind::Equal, 2 }, { TokenKind::Newline, 4 }, { TokenKind::EndOfFile, 5 } });
	TreeBuilder builder(file->tokens);
	const TreeBuilder::Marker root = builder.open();
	const TreeBuilder::Marker assign = builder.open();
	leaf(builder, NodeKind::Name, 1);
	builder.consume_until(2);
	CHECK(builder.missing().kind == NodeKind::Missing);
	builder.close(assign, NodeKind::AssignStmt, bit(syntax::slot::Assign::Target) | bit(syntax::slot::Assign::Value));
	builder.consume_until(4);
	builder.close(root, NodeKind::File);
	file->tree = builder.finish();
	const syntax::SyntaxTree &tree = file->tree;
	CHECK(layout(tree) == "File[0,4)4 AssignStmt[0,2)3 Name[0,1)1 Missing[2,2)1");
	CHECK(sexpr(*file, tree.root()) == "File(AssignStmt(x Missing))");
	CHECK(tree.is_empty(3));
	CHECK(tree.slot(1, syntax::slot::Assign::Value) == 3);
	CHECK(tree.span(file->tokens, 3) == base::Span{ 4, 4 });
	CHECK(syntax::assign_operator_token(tree, file->tokens, 1) == 1);
	CHECK(syntax::lead_token(tree, file->tokens, 3) == syntax::NO_TOKEN);

	// Before every token of its parent.
	const auto first = by_hand("= 1\n", { { TokenKind::Equal, 0 }, { TokenKind::Int, 2 }, { TokenKind::Newline, 3 }, { TokenKind::EndOfFile, 4 } });
	TreeBuilder again(first->tokens);
	const TreeBuilder::Marker top = again.open();
	const TreeBuilder::Marker statement = again.open();
	again.missing();
	again.consume_until(1);
	leaf(again, NodeKind::Literal, 2);
	again.close(statement, NodeKind::AssignStmt, bit(syntax::slot::Assign::Target) | bit(syntax::slot::Assign::Value));
	again.consume_until(4);
	again.close(top, NodeKind::File);
	first->tree = again.finish();
	CHECK(layout(first->tree) == "File[0,4)4 AssignStmt[0,2)3 Missing[0,0)1 Literal[1,2)1");
	CHECK(sexpr(*first, 0) == "File(AssignStmt(Missing 1))");
}

TEST_CASE("Error nodes stand anywhere among a node's children, and the slots pass over them") {
	const auto file = by_hand("var x: @ int ! = 1 )\n", { { TokenKind::Var, 0 }, { TokenKind::Identifier, 4 }, { TokenKind::Colon, 5 }, { TokenKind::At, 7 }, { TokenKind::Identifier, 9 }, { TokenKind::Bang, 13 }, { TokenKind::Equal, 15 }, { TokenKind::Int, 17 }, { TokenKind::ParenClose, 19 }, { TokenKind::Newline, 20 }, { TokenKind::EndOfFile, 21 } });
	TreeBuilder builder(file->tokens);
	const TreeBuilder::Marker root = builder.open();
	const TreeBuilder::Marker var = builder.open();
	builder.consume_until(3);
	leaf(builder, NodeKind::Error, 4);
	leaf(builder, NodeKind::TypeName, 5);
	leaf(builder, NodeKind::Error, 6);
	builder.consume_until(7);
	leaf(builder, NodeKind::Literal, 8);
	leaf(builder, NodeKind::Error, 9);
	builder.close(var, NodeKind::VarDecl, bit(syntax::slot::Var::Type) | bit(syntax::slot::Var::Initializer));
	builder.consume_until(11);
	builder.close(root, NodeKind::File);
	file->tree = builder.finish();
	const syntax::SyntaxTree &tree = file->tree;
	CHECK(layout(tree) == "File[0,11)7 VarDecl[0,9)6 Error[3,4)1 TypeName[4,5)1 Error[5,6)1 Literal[7,8)1 Error[8,9)1");
	CHECK(sexpr(*file, 0) == "File(VarDecl(Error int Error 1 Error))");
	CHECK(tree.child_count(1) == 5);
	CHECK(tree.first_child(1) == 2);
	CHECK(tree.child(1, 3) == 5);
	CHECK(tree.child(1, 5) == syntax::NO_NODE);
	CHECK(tree.has(1, syntax::slot::Var::Type));
	CHECK_FALSE(tree.has(1, syntax::slot::Var::Annotations));
	CHECK(tree.slot(1, syntax::slot::Var::Annotations) == syntax::NO_NODE);
	CHECK(tree.slot(1, syntax::slot::Var::Type) == 3);
	CHECK(tree.slot(1, syntax::slot::Var::Initializer) == 5);
	CHECK(tree.slot(1, syntax::slot::Var::Accessors) == syntax::NO_NODE);
	CHECK(syntax::lead_token(tree, file->tokens, 1) == 0);
	CHECK(syntax::name_token(tree, file->tokens, 1) == 1);
}

TEST_CASE("modifiers come before a declaration's keyword, and the name after it") {
	const auto file = by_hand("pub static var x\n", { { TokenKind::Identifier, 0 }, { TokenKind::Static, 4 }, { TokenKind::Var, 11 }, { TokenKind::Identifier, 15 }, { TokenKind::Newline, 16 }, { TokenKind::EndOfFile, 17 } });
	TreeBuilder builder(file->tokens);
	const TreeBuilder::Marker root = builder.open();
	const TreeBuilder::Marker var = builder.open();
	builder.consume_until(4);
	builder.close(var, NodeKind::VarDecl, 0, syntax::attr::PUB | syntax::attr::STATIC);
	builder.consume_until(6);
	builder.close(root, NodeKind::File);
	file->tree = builder.finish();
	CHECK(file->tree.attrs(1) == (syntax::attr::PUB | syntax::attr::STATIC));
	CHECK(syntax::lead_token(file->tree, file->tokens, 1) == 2);
	CHECK(syntax::name_token(file->tree, file->tokens, 1) == 3);
}

TEST_CASE("trivia before a node's first syntax token is its parent's, and the root covers all") {
	const auto file = by_hand("# c\nx # d\n", { { TokenKind::Comment, 0 }, { TokenKind::Identifier, 4 }, { TokenKind::Comment, 6 }, { TokenKind::Newline, 9 }, { TokenKind::EndOfFile, 10 } });
	TreeBuilder builder(file->tokens);
	const TreeBuilder::Marker root = builder.open();
	const TreeBuilder::Marker statement = builder.open();
	leaf(builder, NodeKind::Name, 2);
	builder.consume_until(3);
	builder.close(statement, NodeKind::ExprStmt, bit(syntax::slot::Single::Value));
	builder.consume_until(5);
	builder.close(root, NodeKind::File);
	file->tree = builder.finish();
	CHECK(layout(file->tree) == "File[0,5)3 ExprStmt[1,2)2 Name[1,2)1");
	CHECK(file->tree.span(file->tokens, 1) == base::Span{ 4, 5 });
}

TEST_CASE("the path to a place ends at the node that contains it or that ends right before it") {
	const auto file = by_hand("x = ab\n", { { TokenKind::Identifier, 0 }, { TokenKind::Equal, 2 }, { TokenKind::Identifier, 4 }, { TokenKind::Newline, 6 }, { TokenKind::EndOfFile, 7 } });
	TreeBuilder builder(file->tokens);
	const TreeBuilder::Marker root = builder.open();
	const TreeBuilder::Marker assign = builder.open();
	leaf(builder, NodeKind::Name, 1);
	builder.consume_until(2);
	leaf(builder, NodeKind::Name, 3);
	builder.close(assign, NodeKind::AssignStmt, bit(syntax::slot::Assign::Target) | bit(syntax::slot::Assign::Value));
	builder.consume_until(5);
	builder.close(root, NodeKind::File);
	file->tree = builder.finish();
	const auto path = [&](uint32_t p_offset) { return syntax::path_to(file->tree, file->tokens, p_offset); };
	CHECK(path(0) == std::vector<NodeIndex>{ 0, 1, 2 });
	CHECK(path(1) == std::vector<NodeIndex>{ 0, 1, 2 });
	CHECK(path(3) == std::vector<NodeIndex>{ 0, 1 });
	CHECK(path(5) == std::vector<NodeIndex>{ 0, 1, 3 });
	CHECK(path(6) == std::vector<NodeIndex>{ 0, 1, 3 });
	CHECK(path(7) == std::vector<NodeIndex>{ 0 });
	CHECK(syntax::parents_of(file->tree) == std::vector<NodeIndex>{ syntax::NO_NODE, 0, 1, 1 });

	// Entered, then exited after its children; skipped children are not entered.
	std::string steps;
	syntax::Walker walker(file->tree, 0);
	syntax::Walker::Step step;
	while (walker.next(step)) {
		steps += (step.exit ? "-" : "+") + std::to_string(step.node) + "/" + std::to_string(walker.open().size()) + " ";
		if (!step.exit && step.node == 1) {
			walker.skip_children();
		}
	}
	CHECK(steps == "+0/1 +1/2 -1/1 -0/0 ");
	std::string all;
	syntax::Walker whole(file->tree, 1);
	while (whole.next(step)) {
		all += (step.exit ? "-" : "+") + std::to_string(step.node) + " ";
	}
	CHECK(all == "+1 +2 -2 +3 -3 -1 ");
}

// The B1 criterion for lists: the tree's own functions do not recurse, so a
// list of any length and nesting of any depth (the parser keeps it below
// MAX_TREE_DEPTH; these go far past it) are built, walked and searched on
// the stack of the tests.
TEST_CASE("a list of 100,000 elements and nesting 100,000 deep are built, walked and searched on a small stack") {
	constexpr uint32_t COUNT = 100000;
	struct Result {
		uint32_t nodes = 0;
		uint32_t enters = 0;
		uint32_t exits = 0;
		size_t deepest = 0;
		uint32_t children = 0;
		std::vector<NodeIndex> path;
		NodeIndex parent = 0;
		size_t sexpr_size = 0;
	};
	const auto walk = [](const syntax::ParsedFile &p_file, uint32_t p_offset, NodeIndex p_node, Result &r_result) {
		const syntax::SyntaxTree &tree = p_file.tree;
		r_result.nodes = tree.size();
		syntax::Walker walker(tree, tree.root());
		syntax::Walker::Step step;
		while (walker.next(step)) {
			(step.exit ? r_result.exits : r_result.enters)++;
			r_result.deepest = std::max(r_result.deepest, walker.open().size());
		}
		r_result.path = syntax::path_to(tree, p_file.tokens, p_offset);
		r_result.parent = syntax::parents_of(tree)[p_node];
		r_result.sexpr_size = sexpr(p_file, tree.root()).size();
	};

	// [a, a, ..., a]
	std::string list = "[";
	std::vector<std::pair<TokenKind, uint32_t>> list_tokens = { { TokenKind::BracketOpen, 0 } };
	for (uint32_t i = 0; i < COUNT; i++) {
		list_tokens.push_back({ TokenKind::Identifier, uint32_t(list.size()) });
		list += "a";
		if (i + 1 < COUNT) {
			list_tokens.push_back({ TokenKind::Comma, uint32_t(list.size()) });
			list += ", ";
		}
	}
	list_tokens.push_back({ TokenKind::BracketClose, uint32_t(list.size()) });
	list += "]";
	list_tokens.push_back({ TokenKind::Newline, uint32_t(list.size()) });
	list += "\n";
	list_tokens.push_back({ TokenKind::EndOfFile, uint32_t(list.size()) });
	const auto wide = by_hand(list, list_tokens);
	Result listed;
	const bool ran_list = base::run_on_stack(base::TEST_STACK_BYTES, [&] {
		TreeBuilder builder(wide->tokens);
		const TreeBuilder::Marker root = builder.open();
		const TreeBuilder::Marker statement = builder.open();
		const TreeBuilder::Marker array = builder.open();
		for (uint32_t i = 0; i < COUNT; i++) {
			builder.consume_until(1 + 2 * i);
			leaf(builder, NodeKind::Name, 2 + 2 * i);
		}
		builder.consume_until(2 * COUNT + 1);
		builder.close(array, NodeKind::ArrayLiteral);
		builder.close(statement, NodeKind::ExprStmt, bit(syntax::slot::Single::Value));
		builder.consume_until(2 * COUNT + 3);
		builder.close(root, NodeKind::File);
		wide->tree = builder.finish();
		listed.children = wide->tree.child_count(2);
		walk(*wide, 1 + 3 * 50000, 3 + 50000, listed);
	});
	REQUIRE(ran_list);
	CHECK(listed.nodes == COUNT + 3);
	CHECK(listed.enters == COUNT + 3);
	CHECK(listed.exits == COUNT + 3);
	CHECK(listed.deepest == 4);
	CHECK(listed.children == COUNT);
	CHECK(listed.path == std::vector<NodeIndex>{ 0, 1, 2, 3 + 50000 });
	CHECK(listed.parent == 2);
	CHECK(listed.sexpr_size == std::string("File(ExprStmt(ArrayLiteral()))").size() + 2 * COUNT - 1);

	// ((...(a)...))
	const std::string nested = std::string(COUNT, '(') + "a" + std::string(COUNT, ')') + "\n";
	std::vector<std::pair<TokenKind, uint32_t>> nested_tokens;
	for (uint32_t i = 0; i < COUNT; i++) {
		nested_tokens.push_back({ TokenKind::ParenOpen, i });
	}
	nested_tokens.push_back({ TokenKind::Identifier, COUNT });
	for (uint32_t i = 0; i < COUNT; i++) {
		nested_tokens.push_back({ TokenKind::ParenClose, COUNT + 1 + i });
	}
	nested_tokens.push_back({ TokenKind::Newline, 2 * COUNT + 1 });
	nested_tokens.push_back({ TokenKind::EndOfFile, 2 * COUNT + 2 });
	const auto deep = by_hand(nested, nested_tokens);
	Result walked;
	const bool ran_nested = base::run_on_stack(base::TEST_STACK_BYTES, [&] {
		TreeBuilder builder(deep->tokens);
		const TreeBuilder::Marker root = builder.open();
		const TreeBuilder::Marker statement = builder.open();
		std::vector<TreeBuilder::Marker> parens;
		for (uint32_t i = 0; i < COUNT; i++) {
			parens.push_back(builder.open());
			builder.consume_until(i + 1);
		}
		leaf(builder, NodeKind::Name, COUNT + 1);
		for (uint32_t i = 0; i < COUNT; i++) {
			builder.consume_until(COUNT + 2 + i);
			builder.close(parens[COUNT - 1 - i], NodeKind::Paren, bit(syntax::slot::Single::Value));
		}
		builder.close(statement, NodeKind::ExprStmt, bit(syntax::slot::Single::Value));
		builder.consume_until(2 * COUNT + 3);
		builder.close(root, NodeKind::File);
		deep->tree = builder.finish();
		walk(*deep, COUNT, COUNT + 2, walked);
	});
	REQUIRE(ran_nested);
	CHECK(walked.nodes == COUNT + 3);
	CHECK(walked.enters == COUNT + 3);
	CHECK(walked.exits == COUNT + 3);
	CHECK(walked.deepest == COUNT + 3);
	CHECK(walked.path.size() == COUNT + 3);
	CHECK(walked.parent == COUNT + 1);
	CHECK(walked.sexpr_size == std::string("File(ExprStmt(a))").size() + std::string("Paren()").size() * COUNT);
}

TEST_CASE("each operator of a chain of 100,000 operands is read in time independent of the chain's length") {
	constexpr uint32_t COUNT = 100000;
	// a + a - a + a - ... a: the operator before operand k is `+` for odd k.
	std::string text = "a";
	std::vector<std::pair<TokenKind, uint32_t>> tokens = { { TokenKind::Identifier, 0 } };
	for (uint32_t k = 1; k < COUNT; k++) {
		tokens.push_back({ k % 2 ? TokenKind::Plus : TokenKind::Minus, uint32_t(text.size() + 1) });
		tokens.push_back({ TokenKind::Identifier, uint32_t(text.size() + 3) });
		text += k % 2 ? " + a" : " - a";
	}
	tokens.push_back({ TokenKind::Newline, uint32_t(text.size()) });
	text += "\n";
	tokens.push_back({ TokenKind::EndOfFile, uint32_t(text.size()) });
	const auto file = by_hand(text, tokens);
	uint32_t operators = 0;
	uint32_t right = 0;
	TokenIndex after_last = 0;
	const bool ran = base::run_on_stack(base::TEST_STACK_BYTES, [&] {
		TreeBuilder builder(file->tokens);
		const TreeBuilder::Marker root = builder.open();
		const TreeBuilder::Marker statement = builder.open();
		const TreeBuilder::Marker chain = builder.precede(leaf(builder, NodeKind::Name, 1));
		for (uint32_t k = 1; k < COUNT; k++) {
			builder.consume_until(2 * k);
			leaf(builder, NodeKind::Name, 2 * k + 1);
		}
		builder.close(chain, NodeKind::BinaryChain);
		builder.close(statement, NodeKind::ExprStmt, bit(syntax::slot::Single::Value));
		builder.consume_until(2 * COUNT + 1);
		builder.close(root, NodeKind::File);
		file->tree = builder.finish();
		const syntax::SyntaxTree &tree = file->tree;
		NodeIndex left = syntax::NO_NODE;
		for (const NodeIndex operand : tree.children(2)) {
			if (left != syntax::NO_NODE) {
				operators++;
				const syntax::BinaryOp expected = operators % 2 ? syntax::BinaryOp::Add : syntax::BinaryOp::Subtract;
				if (syntax::binary_operator_after(tree, file->tokens, 2, left) == expected && syntax::binary_operator_token_after(tree, file->tokens, 2, left) == 2 * operators - 1) {
					right++;
				}
			}
			left = operand;
		}
		after_last = syntax::binary_operator_token_after(tree, file->tokens, 2, left);
	});
	REQUIRE(ran);
	CHECK(operators == COUNT - 1);
	CHECK(right == COUNT - 1);
	CHECK(after_last == syntax::NO_TOKEN);
	CHECK(syntax::binary_operator(file->tree, file->tokens, 2, 1) == syntax::BinaryOp::Add);
	CHECK(syntax::binary_operator(file->tree, file->tokens, 2, 2) == syntax::BinaryOp::Subtract);
	CHECK(syntax::binary_operator_token(file->tree, file->tokens, 2, COUNT - 1) == 2 * (COUNT - 1) - 1);

	// An Error node between an operand and its operator is passed over.
	const auto broken = by_hand("a ) + b\n", { { TokenKind::Identifier, 0 }, { TokenKind::ParenClose, 2 }, { TokenKind::Plus, 4 }, { TokenKind::Identifier, 6 }, { TokenKind::Newline, 7 }, { TokenKind::EndOfFile, 8 } });
	TreeBuilder builder(broken->tokens);
	const TreeBuilder::Marker root = builder.open();
	const TreeBuilder::Marker statement = builder.open();
	const TreeBuilder::Marker chain = builder.precede(leaf(builder, NodeKind::Name, 1));
	leaf(builder, NodeKind::Error, 2);
	builder.consume_until(3);
	leaf(builder, NodeKind::Name, 4);
	builder.close(chain, NodeKind::BinaryChain);
	builder.close(statement, NodeKind::ExprStmt, bit(syntax::slot::Single::Value));
	builder.consume_until(6);
	builder.close(root, NodeKind::File);
	broken->tree = builder.finish();
	CHECK(layout(broken->tree) == "File[0,6)6 ExprStmt[0,4)5 BinaryChain[0,4)4 Name[0,1)1 Error[1,2)1 Name[3,4)1");
	CHECK(syntax::binary_operator_token_after(broken->tree, broken->tokens, 2, 3) == 2);
	CHECK(syntax::binary_operator(broken->tree, broken->tokens, 2, 1) == syntax::BinaryOp::Add);
	CHECK(syntax::binary_operator_token_after(broken->tree, broken->tokens, 2, 5) == syntax::NO_TOKEN);
}

// Port of test_conventions.cpp:16-32, with mutants of a fixed seed when
// --fuzz gives none: the B1 criterion that the tree gives the text back byte
// for byte.
TEST_CASE("the scripts of the syntax inputs and the benchmark keep the conventions of the syntax tree, also cut line by line and mutated") {
	const FuzzSettings given = fuzz_settings();
	if (given.count == 0) {
		set_fuzz({ 1, 2 });
	}
	size_t count = 0;
	for (const SourceFile &source : real_code_sources()) {
		check_syntax(source);
		check_syntax_mutants(source);
		count++;
	}
	set_fuzz(given);
	CHECK(count > 20);
}

// Each source is cut at `--fuzz`'s count of its tokens, spread evenly (8 without
// the flag).
TEST_CASE("the syntax inputs and the benchmark have every kind of node, and cut short at a token keep the conventions of the syntax tree") {
	std::vector<SourceFile> sources = real_code_sources();
	// What none of them holds.
	sources.push_back({ "res://kinds.pet", "@tool\n@owner(A.B)\nextends \"res://a.pet\"\n\"note\"\nconst X := 1\nfunc f[T: Node](d):\n\tmatch d:\n\t\t{\"k\": var v, ..}, [_, ..], A.B(1, c = _):\n\t\t\tbreakpoint\n\t\t\tassert(d[T, T], {k = \"m\"})\n\tawait d\n\tfor i: int in d is not A: continue\n" });
	sources.push_back({ "res://deep.pet", "func f():\n\ty = \n\tx = " + std::string(300, '(') + "1" + std::string(300, ')') + "\n\t\ty = \n" });
	const uint32_t cuts = fuzz_settings().count ? uint32_t(fuzz_settings().count) : 8;
	std::set<NodeKind> kinds;
	for (const SourceFile &source : sources) {
		Tables tables;
		const std::shared_ptr<const syntax::ParsedFile> file = parse_text(tables, source.text, source.path);
		for (NodeIndex node = 0; node < file->tree.size(); node++) {
			kinds.insert(file->tree.kind(node));
		}
		const syntax::TokenArray &tokens = file->tokens;
		const uint32_t step = std::max(1u, tokens.size() / cuts);
		for (TokenIndex token = step / 2; token < tokens.size(); token += step) {
			INFO("cut at byte ", tokens.offset(token));
			check_syntax_conventions({ source.path, source.text.substr(0, tokens.offset(token)) });
		}
	}
	for (uint8_t kind = 0; kind <= uint8_t(NodeKind::TooDeep); kind++) {
		CHECK_MESSAGE(kinds.count(NodeKind(kind)), "no source has a ", std::string(syntax::node_kind_name(NodeKind(kind))));
	}
}

// Port of the tree half of test_conventions.cpp:34-47, whose token half is
// in test_lexer.cpp.
TEST_CASE("an empty file, unclosed strings, bad numbers, mixed indentation and NUL keep the conventions of the syntax tree") {
	for (const char *text : { "", "x", "# only\n\n", "\"unterminated\nx = 1\n", "'''a\nb", "x = 0b12 + 12px\n", "func f():\n\tpass\n    pass\n" }) {
		check_syntax({ "res://edge.pet", text });
	}
	check_syntax({ "res://edge.pet", std::string("a\0b\n", 4) });
}

TEST_CASE("the scripts of the corpus keep the conventions of the syntax tree") {
	const std::vector<SourceFile> corpus = corpus_sources();
	if (corpus.empty()) {
		MESSAGE("PETRICHOR_CORPUS_DIR is not set: no corpus checked.");
		return;
	}
	for (const SourceFile &source : corpus) {
		check_syntax_conventions(source);
	}
	MESSAGE(corpus.size(), " scripts of the corpus checked.");
}

} // namespace petrichor::tests
