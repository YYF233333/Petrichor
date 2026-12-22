// The bytes in which a tree goes to the Lean front end. lean/Front/TreeWire.lean
// says what they are. Here they are read back without the tree and compared
// with it; `lake exe syntax-check` holds them to Lean's account, on the file
// that PETRICHOR_SYNTAX_BYTES names.

// getenv() and fopen() without MSVC's warnings in favour of its own.
#define _CRT_SECURE_NO_WARNINGS

#include "base/support.h"
#include "compiler/outline/outline.h"
#include "compiler/syntax/cst.h"
#include "doctest.h"
#include "syntax/tree_text.h"

#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <memory>
#include <set>
#include <string>
#include <vector>

namespace petrichor::tests {

using syntax::NodeIndex;
using syntax::NodeKind;
using syntax::TokenIndex;
using syntax::TokenKind;
using syntax::TreePart;

namespace {

// Where the encoded trees go for `lake exe syntax-check`: each its length in
// four bytes, then its bytes.
class Record {
public:
	Record() {
		if (const char *path = std::getenv("PETRICHOR_SYNTAX_BYTES")) {
			file_ = std::fopen(path, "wb");
			CHECK_MESSAGE(file_, "cannot write ", path);
		}
	}
	~Record() {
		if (file_) {
			std::fclose(file_);
		}
	}
	Record(const Record &) = delete;
	Record &operator=(const Record &) = delete;

	void add(const std::vector<uint8_t> &p_bytes) {
		if (file_) {
			const uint32_t size = uint32_t(p_bytes.size());
			const uint8_t length[4] = { uint8_t(size), uint8_t(size >> 8), uint8_t(size >> 16), uint8_t(size >> 24) };
			std::fwrite(length, 1, sizeof(length), file_);
			std::fwrite(p_bytes.data(), 1, p_bytes.size(), file_);
		}
	}

private:
	std::FILE *file_ = nullptr;
};

bool keeps_errors(NodeKind p_kind) {
	return p_kind == NodeKind::Block || p_kind == NodeKind::File;
}

// How the subtree of `p_root` differs from the rows of its bytes, or "". Each
// node has a row, but for what is inside an Error node, and for the Error nodes
// themselves where their parent is neither a block nor the file: they mark it.
std::string difference(const syntax::SyntaxTree &p_tree, const syntax::TokenArray &p_tokens, const std::vector<NodeIndex> &p_parents, NodeIndex p_root, const std::vector<WireRow> &p_rows) {
	const uint32_t first = p_tree.begin_token(p_root);
	const NodeIndex end = p_root + p_tree.subtree_size(p_root);
	size_t row = 0;
	for (NodeIndex node = p_root; node < end;) {
		const NodeKind kind = p_tree.kind(node);
		if (kind == NodeKind::Error && !keeps_errors(p_tree.kind(p_parents[node]))) {
			node += p_tree.subtree_size(node);
			continue;
		}
		bool damaged = false;
		for (const NodeIndex child : p_tree.children(node)) {
			damaged = damaged || (p_tree.kind(child) == NodeKind::Error && kind != NodeKind::Error && !keeps_errors(kind));
		}
		if (row == p_rows.size()) {
			return "no row for node " + std::to_string(node);
		}
		const WireRow &given = p_rows[row++];
		if (given.kind != kind || given.attrs != p_tree.attrs(node) || given.slots != p_tree.slot_mask(node) || given.damaged != uint8_t(damaged) || given.id != node - p_root || given.first != p_tree.begin_token(node) - first || given.stop != p_tree.end_token(node) - first) {
			return "row " + std::to_string(row - 1) + " is not node " + std::to_string(node) + ", " + syntax::node_kind_name(kind);
		}
		const TokenIndex name = syntax::name_token(p_tree, p_tokens, node);
		if (given.name_token != (name == syntax::NO_TOKEN ? name : name - first)) {
			return "the name of node " + std::to_string(node) + " is another token";
		}
		node += kind == NodeKind::Error ? p_tree.subtree_size(node) : 1;
	}
	return row == p_rows.size() ? "" : "more rows than nodes";
}

TreePart part_of_role(base::BodyRole p_role) {
	switch (p_role) {
		case base::BodyRole::FuncBody:
		case base::BodyRole::Setter:
		case base::BodyRole::Getter:
			return TreePart::Block;
		case base::BodyRole::AnnotationArgs:
			return TreePart::Item;
		default:
			return TreePart::Expression;
	}
}

// Encodes the file, and with `p_parts` each body the outline names, each
// function and accessor and each written type, and checks the bytes of each.
void check_wire(const std::string &p_text, bool p_parts, Record &r_record, std::set<NodeKind> *r_kinds = nullptr) {
	NamedParse parsed(p_text);
	const syntax::SyntaxTree &tree = parsed.file->tree;
	const std::vector<NodeIndex> parents = syntax::parents_of(tree);
	std::vector<uint8_t> bytes;
	std::string problem;
	const auto check = [&](NodeIndex p_root, TreePart p_part) {
		syntax::encode_tree(*parsed.file, parsed.names, p_root, p_part, bytes);
		r_record.add(bytes);
		const WireText read = read_wire(bytes, parsed, p_part);
		std::string found = read.whole ? difference(tree, parsed.file->tokens, parents, p_root, read.rows) : "the bytes are not one tree";
		if (!found.empty() && problem.empty()) {
			problem = "of node " + std::to_string(p_root) + ": " + found;
		}
		for (const WireRow &row : read.rows) {
			if (r_kinds) {
				r_kinds->insert(row.kind);
			}
		}
	};
	check(tree.root(), TreePart::File);
	if (p_parts) {
		for (const compiler::outline::BodyRef &body : compiler::outline::build_outline(*parsed.file, parsed.tables.tables)->bodies) {
			check(body.root, part_of_role(body.id.role));
		}
		for (NodeIndex node = 0; node < tree.size(); node++) {
			switch (tree.kind(node)) {
				case NodeKind::FuncDecl:
					check(node, TreePart::Item);
					break;
				case NodeKind::SetterDecl:
				case NodeKind::GetterDecl:
				case NodeKind::NamedAccessor:
					check(node, TreePart::Accessor);
					break;
				case NodeKind::TypeName:
				case NodeKind::FuncType:
				case NodeKind::ParenType:
					check(node, TreePart::Type);
					break;
				default:
					break;
			}
		}
	}
	CHECK_MESSAGE(problem.empty(), problem, "\nin:\n", p_text);
}

// The bytes of the only statement of a function, as text.
std::string statement(const std::string &p_text) {
	const NamedParse parsed("func f():\n\t" + p_text + "\n");
	const syntax::SyntaxTree &tree = parsed.file->tree;
	NodeIndex block = 0;
	while (block + 1 < tree.size() && tree.kind(block) != NodeKind::Block) {
		block++;
	}
	return tree_text(parsed, block, TreePart::Block);
}

} // namespace

TEST_CASE("the bytes of a tree say its names, literals, operators and what the parser skipped") {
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
	CHECK(statement("f(a b)") == "Block(ExprStmt(PostfixChain(f CallLink!(a))))");
	CHECK(statement("a.") == "Block(ExprStmt(PostfixChain(a .-)))");
	CHECK(statement("var x: A.") == "Block(VarDecl:x(Type=A.!))");
	CHECK(statement("a = $") == "Block(AssignStmt:=(Target=a Value=$cut))");
	CHECK(statement("a\n\t\tb") == "Block(ExprStmt(a) Error)");
	// Bytes that are no UTF-8: a lone continuation, a surrogate, a cut sequence.
	CHECK(statement("\"a\x80\xED\xA0\x80z\xE2\x82\"") == "Block(ExprStmt(\"a\xEF\xBF\xBD\xEF\xBF\xBD\xEF\xBF\xBD\xEF\xBF\xBDz\xEF\xBF\xBD\xEF\xBF\xBD\"))");
}

// Each source also cut short at, and without, `--fuzz`'s count of its tokens,
// spread evenly (8 without the flag).
TEST_CASE("the bytes of every tree of the syntax inputs and the benchmark are the tree's, also of sources cut short or without a token") {
	Record record;
	std::set<NodeKind> kinds;
	const uint32_t cuts = fuzz_settings().count ? uint32_t(fuzz_settings().count) : 8;
	for (const SourceFile &source : real_code_sources()) {
		check_wire(source.text, true, record, &kinds);
		Tables tables;
		const std::shared_ptr<const syntax::ParsedFile> parsed = parse_text(tables, source.text);
		const syntax::TokenArray &tokens = parsed->tokens;
		const uint32_t step = std::max(1u, tokens.size() / cuts);
		for (TokenIndex token = step / 2; token < tokens.size(); token += step) {
			if (!syntax::is_layout(tokens.kind(token))) {
				check_wire(source.text.substr(0, tokens.offset(token)), false, record);
				check_wire(source.text.substr(0, tokens.offset(token)) + source.text.substr(tokens.end(token)), false, record);
			}
		}
	}
	// What no source above holds.
	check_wire("@tool\n@owner(A.B)\nextends \"res://a.pet\"\n\"note\"\nconst X := 1\nfunc f[T: Node](d):\n\tmatch d:\n\t\t{\"k\": var v, ..}, [_, ..], A.B(1, c = _):\n\t\t\tbreakpoint\n\t\t\tassert(d[T, T], {k = \"m\"})\n\tawait d\n\tfor i: int in d is not A: continue\n", true, record, &kinds);
	check_wire("func f():\n\ty = \n\tx = " + std::string(300, '(') + "1" + std::string(300, ')') + "\n\t\ty = \n", false, record, &kinds);
	for (uint8_t kind = 0; kind <= uint8_t(NodeKind::TooDeep); kind++) {
		CHECK_MESSAGE(kinds.count(NodeKind(kind)), "no input has a ", std::string(syntax::node_kind_name(NodeKind(kind))));
	}
}

} // namespace petrichor::tests
