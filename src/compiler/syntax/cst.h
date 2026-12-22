#pragma once

// The concrete syntax tree: every token of the file in a tree of nodes kept as
// flat arrays in preorder, children referred to by position, never by
// pointer. It holds syntax only: no names are resolved, no types, nothing a
// later stage computes (target architecture §3, S1).

#include "compiler/base/decl_id.h"
#include "compiler/base/source.h"
#include "compiler/syntax/token.h"

#include <cstdint>
#include <vector>

namespace petrichor::compiler::syntax {

using NodeIndex = uint32_t;
inline constexpr NodeIndex NO_NODE = 0xFFFFFFFFu;

// The kinds of node. Each is one of two layouts:
// - Slots: up to 8 named parts in a fixed order (the namespaces in `slot`
//   below). A node's slot mask says which are present; its children are the
//   present parts, in slot order. A required part is always present: where the
//   source lacks it, its slot holds a Missing node. An optional part that the
//   source omits is absent from the mask.
// - List: any number of children of the kinds the comment names, in source
//   order. The slot mask is unused (0).
// Keywords, punctuation, names and operators are tokens of the node, not
// nodes: they are the tokens in the node's range that no child covers (its own
// tokens), read through the functions below.
#define PETRICHOR_NODE_KINDS(N) \
	/* The file: a List of class items (below). Its range is every token, \
	   EndOfFile included. */ \
	N(File, List) \
	/* Class items, of the file and of class bodies. */ \
	N(ClassNameClause, Slots) /* `class_name X[T]`; slot::ClassName; the name is its own token */ \
	N(ExtendsClause, Slots) /* `extends Target`; slot::Extends */ \
	N(ImplementsClause, List) /* `implements A, B`: TypeName nodes */ \
	N(Annotation, List) /* `@name` or `@name(args)`: argument expressions, those of `@owner` and `@parent` a TypeOperand; attr::PARENS when written with parentheses */ \
	N(CommentString, Slots) /* a string alone on a line of a class body, which GDScript takes as a comment */ \
	N(ClassDecl, Slots) /* an inner class; slot::Class */ \
	N(VarDecl, Slots) /* a member, struct field, interface property or local; slot::Var */ \
	N(ConstDecl, Slots) /* slot::Var, without Accessors; a `static` before it is an error, which the parser reports */ \
	N(FuncDecl, Slots) /* slot::Func */ \
	N(SignalDecl, Slots) /* slot::Signal */ \
	N(EnumDecl, Slots) /* slot::Enum; the name token is absent for an anonymous enum */ \
	N(EnumValue, Slots) /* slot::EnumValue, at most one of them */ \
	N(Field, Slots) /* `name: T` in an enum value's payload or among what a signal gives; slot::Field */ \
	N(StructDecl, Slots) /* slot::Struct */ \
	N(InterfaceDecl, Slots) /* slot::Interface */ \
	N(TypeParam, List) /* `T` or `T: A & B`, in the List of a TypeParams slot: its constraints, TypeName nodes; the name is its own token */ \
	N(Param, Slots) /* slot::Param */ \
	N(AccessorList, List) /* a property's SetterDecl, GetterDecl and NamedAccessor nodes */ \
	N(SetterDecl, Slots) /* `set(value): body`; slot::Setter */ \
	N(GetterDecl, Slots) /* `get: body`; slot::Getter */ \
	N(NamedAccessor, Slots) /* `set = f` or `get = g`; attr::SETTER; the function's name is its name token */ \
	/* Blocks and lists. */ \
	N(Block, List) /* statements, or class items in a class, struct or interface body */ \
	N(List, List) /* a bracketed or comma-separated sequence that fills a slot */ \
	/* Statements. VarDecl and ConstDecl serve as local declarations; \
	   Annotation nodes in a Block apply to the statement after them. */ \
	N(ExprStmt, Slots) /* slot::Single */ \
	N(AssignStmt, Slots) /* slot::Assign; the operator is its own token */ \
	N(IfStmt, List) /* IfBranch nodes (`if`, then each `elif`), then at most one ElseBranch */ \
	N(IfBranch, Slots) /* slot::Branch */ \
	N(ElseBranch, Slots) /* slot::Else */ \
	N(WhileStmt, Slots) /* slot::Branch */ \
	N(ForStmt, Slots) /* slot::For; the loop variable is its name token */ \
	N(MatchStmt, Slots) /* slot::Match */ \
	N(MatchBranch, Slots) /* slot::MatchBranch */ \
	N(ReturnStmt, Slots) /* slot::Single, optional */ \
	N(AssertStmt, List) /* its argument expressions */ \
	N(PassStmt, Slots) /* also `pass` in class, struct and interface bodies */ \
	N(BreakStmt, Slots) \
	N(ContinueStmt, Slots) \
	N(BreakpointStmt, Slots) \
	/* Expressions. */ \
	N(Name, Slots) /* an identifier, or `super` */ \
	N(SelfExpr, Slots) \
	N(Literal, Slots) /* a number, string, StringName, NodePath, true, false, null or None; its token's kind says which */ \
	N(GetNode, Slots) /* `$path` or `%Name`: its own tokens are the path (token.h node_path_last) */ \
	N(ArrayLiteral, List) /* element expressions */ \
	N(DictLiteral, List) /* DictEntry nodes or NamedEntry nodes; mixing the two is an error, which the parser reports */ \
	N(DictEntry, Slots) /* `key: value`; slot::Entry */ \
	N(NamedEntry, Slots) /* `key = value`, the key its first token: a name, which stands for itself as a string, or a string; slot::Single */ \
	N(Paren, Slots) /* slot::Single; parentheses count as a level (spec §2.7) */ \
	N(Lambda, Slots) /* slot::Func, without Annotations and TypeParams; attr::ASYNC; the name token is optional */ \
	/* A postfix chain (spec §2.7 "a.f().g is (a.f()).g"): its first child \
	   is the base, an expression; the rest are links, applied left to right. \
	   Never fewer than two children. */ \
	N(PostfixChain, List) \
	N(MemberLink, Slots) /* `.name`; the name may be a keyword */ \
	N(CallLink, List) /* `(args)`: expressions and NamedArg nodes */ \
	N(NamedArg, Slots) /* `name = value` in a call; slot::Single */ \
	/* `[e]`; slot::Single. After a name, `e` may be a type argument, which \
	   only the declaration of the name tells (spec 01 §1.4.2). */ \
	N(SubscriptLink, Slots) \
	/* `[T, U]`, `[T,]` or `[func(T) -> U]` after a name, which only types \
	   can be: type nodes (spec 01 §1.4.2). */ \
	N(TypeArgsLink, List) \
	N(TryLink, Slots) /* the postfix `?` */ \
	/* A chain of binary operators of one precedence level, left-associative \
	   (spec §2.7 "a + b + c is (a + b) + c"): its operands, two or more; the \
	   operators are its own tokens between them (binary_operator()). */ \
	N(BinaryChain, List) \
	N(Unary, Slots) /* a prefix `-`, `+`, `~`, `not` or `!`; slot::Single */ \
	N(Await, Slots) /* slot::Single */ \
	N(Cast, Slots) /* `operand as T`; slot::Typed */ \
	N(TypeTest, Slots) /* `operand is T`, `operand is not T`; slot::Typed; attr::NEGATED */ \
	/* `v0 if c0 else v1 if c1 else v2`: v0, c0, v1, c1, ..., vn; an odd \
	   number of children, three or more (spec §2.7 ternary-else chains). */ \
	N(TernaryChain, List) \
	/* A type in the place of an expression, slot::Single: the parenthesized \
	   function type of `(func(int) -> String)?.try_from(v)`, whose `?`s are \
	   the type's, and the argument of `@owner` and `@parent`. What can also \
	   be read as a value, such as `int?.try_from(v)`, is an expression. */ \
	N(TypeOperand, Slots) \
	/* Types. */ \
	N(TypeName, List) /* `A[T, U].B.C`: TypeSegment nodes, one or more; then a Missing node after a last `.` without a name */ \
	N(TypeSegment, List) /* `A` or `A[T, U]`: its type arguments; its name, after a `.` maybe a keyword, is its first token */ \
	N(FuncType, Slots) /* `[async] func(T, U = ...) -> R`; slot::FuncType; attr::ASYNC */ \
	N(FuncTypeParam, Slots) /* slot::Single (the type); attr::REST for `...T`, attr::ELIDED for `= ...` */ \
	N(ParenType, Slots) /* `(T)`, as `(func(int))?`; slot::Single */ \
	/* Patterns of `match`. */ \
	N(WildcardPattern, Slots) /* `_` */ \
	N(BindPattern, Slots) /* `var x` */ \
	/* A `..` before the end is an error, and an Error node. */ \
	N(ArrayPattern, List) /* patterns, the last possibly a RestPattern */ \
	N(DictPattern, List) /* DictPatternEntry nodes, the last possibly a RestPattern */ \
	N(DictPatternEntry, Slots) /* slot::Entry: the key expression, then the optional value pattern */ \
	N(RestPattern, Slots) /* `..` */ \
	N(ConstructorPattern, Slots) /* `A[T].B(...)`; slot::Constructor */ \
	N(FieldPattern, Slots) /* `name = pattern`; slot::Single */ \
	N(ValuePattern, Slots) /* any other expression; slot::Single */ \
	/* Recovery. Whatever the parser could not take is in one of these, so \
	   that every token stays in the tree. */ \
	N(Error, List) /* tokens the parser skipped, and what it could parse inside them (a stray block) */ \
	N(Missing, Slots) /* zero width: a required part the source lacks, at the place it was expected */ \
	/* Code nested deeper than spec §2.7 allows, from the first construct \
	   past the limit to its end (its closing bracket, its line or its \
	   block): tokens only, no children. So no consumer that recurses along \
	   real nesting goes deeper than the limit, while flat chains, which are \
	   lists, are parsed whole. */ \
	N(TooDeep, List)

#define PETRICHOR_NODE_KIND_ENUM(m_name, m_layout) m_name,
enum class NodeKind : uint8_t {
	PETRICHOR_NODE_KINDS(PETRICHOR_NODE_KIND_ENUM)
};

enum class Layout : uint8_t {
	Slots,
	List,
};

const char *node_kind_name(NodeKind p_kind);
Layout layout_of(NodeKind p_kind);

// The slots of each Slots kind, in their order.
namespace slot {
namespace Extends {
enum : uint8_t { Target }; // a TypeName, or a Literal string path
}
namespace ClassName {
enum : uint8_t { TypeParams }; // List of TypeParam, here and below
}
namespace Class {
enum : uint8_t {
	Annotations, // List of Annotation
	TypeParams,
	Extends, // ExtendsClause
	Implements, // ImplementsClause
	Body, // Block
};
}
namespace Var {
enum : uint8_t {
	Annotations, // List of Annotation
	Type, // type
	Initializer, // expression
	Accessors, // AccessorList
};
}
namespace Func {
enum : uint8_t {
	Annotations, // List of Annotation
	TypeParams,
	Params, // List of Param
	Return, // type
	Body, // Block (absent without a colon, as @abstract)
};
}
namespace Signal {
enum : uint8_t {
	Annotations,
	Params, // List of Field; absent without parentheses
};
}
namespace Enum {
enum : uint8_t {
	Annotations,
	TypeParams,
	Values, // List of EnumValue
};
}
namespace EnumValue {
enum : uint8_t {
	Payload, // List of Field
	Value, // expression
};
}
namespace Struct {
enum : uint8_t {
	Annotations,
	TypeParams,
	Body,
};
}
namespace Interface {
enum : uint8_t {
	Annotations,
	TypeParams,
	Extends, // List of types, with the `extends` keyword
	Body,
};
}
namespace Param {
enum : uint8_t {
	Type,
	Default,
};
}
namespace Setter {
enum : uint8_t {
	Params,
	Body,
};
}
namespace Getter {
enum : uint8_t { Body };
}
namespace Single {
enum : uint8_t { Value };
}
namespace Typed { // Cast and TypeTest
enum : uint8_t {
	Operand,
	Type,
};
}
namespace Field {
enum : uint8_t { Type }; // Field
}
namespace Assign {
enum : uint8_t {
	Target,
	Value,
};
}
namespace Branch {
enum : uint8_t {
	Condition,
	Body,
};
}
namespace Else {
enum : uint8_t { Body };
}
namespace For {
enum : uint8_t {
	Type,
	Iterable,
	Body,
};
}
namespace Match {
enum : uint8_t {
	Subject,
	Branches, // List of MatchBranch
};
}
namespace MatchBranch {
enum : uint8_t {
	Patterns, // List
	Guard, // the `when` expression
	Body,
};
}
namespace Entry {
enum : uint8_t {
	Key,
	Value,
};
}
namespace Constructor {
enum : uint8_t {
	Type, // TypeName
	Parts, // List of patterns and FieldPattern, the last possibly a RestPattern
};
}
namespace FuncType {
enum : uint8_t {
	Params, // List of FuncTypeParam
	Return,
};
}
} // namespace slot

// Bits of a node's attribute byte. Which apply depends on the kind; each is
// a fact of the tokens, kept so that no consumer looks at neighbouring tokens
// to learn it (the old checker did, e.g. checker_statements.cpp:741 for `:=`).
namespace attr {
enum : uint8_t {
	PUB = 1 << 0, // `pub` was written (spec §2.3); declarations
	STATIC = 1 << 1, // VarDecl, FuncDecl
	ASYNC = 1 << 2, // FuncDecl, Lambda, FuncType
	INFERRED = 1 << 3, // `:=`: VarDecl, ConstDecl, Param
	REST = 1 << 4, // `...name`: Param; `...T`: FuncTypeParam
	ELIDED = 1 << 5, // `= ...`: Param of an interface method, FuncTypeParam
	NEGATED = 1 << 6, // `is not`: TypeTest
	PARENS = 1 << 7, // Annotation written `@x(...)`
	// Bit 0 again, for a kind that has no PUB:
	SETTER = 1 << 0, // NamedAccessor `set = f` (else `get = g`)
};
} // namespace attr
// For TypeName and ParenType the whole attribute byte is the number of `?`
// written after the type, up to 255 (more are an error the parser reports).
// A FuncType takes none: a function type that may be None is written in
// parentheses (spec §2.4 l.156; old parser.cpp:366), so FuncType's byte holds
// ASYNC only.

// Operators of a BinaryChain, by the token or tokens between two operands.
enum class BinaryOp : uint8_t {
	Or, // `or`, `||`
	And, // `and`, `&&`
	In,
	NotIn, // two tokens
	Equal,
	NotEqual,
	Less,
	LessEqual,
	Greater,
	GreaterEqual,
	BitOr,
	BitXor,
	BitAnd,
	ShiftLeft,
	ShiftRight,
	Add,
	Subtract,
	Multiply,
	Divide,
	Modulo,
	Power,
};

enum class UnaryOp : uint8_t {
	Negate,
	Plus,
	BitNot,
	Not, // `not`, `!`
};

// A tree. Made by the parser (parser.h) and immutable after. Node 0 is the
// root.
//
// Invariants (checked by the port of tests/compiler/conventions.cpp's
// RangeChecker on every source the tests compile):
// - Preorder: a node's descendants are the subtree_size(n) - 1 nodes right
//   after it. So a subtree is a contiguous range of node indices, its first
//   child is n + 1, and the next sibling of a child c is c + subtree_size(c).
// - Each node covers a half-open range of tokens [begin_token, end_token).
//   The root covers every token. A child's range lies within its parent's;
//   siblings' ranges are in order and do not overlap. Only Missing nodes are
//   empty, and an empty node sits at the token before which it was expected.
// - Every token is in the root's range, so the text is the tree's tokens and
//   gaps in order (lossless, token.h). A syntax token skipped in recovery is
//   inside an Error or TooDeep node, never merely between nodes.
// - Depth: no path from the root passes more than MAX_TREE_DEPTH nodes,
//   whatever the input (parser.h: past spec §2.7's limit the parser makes a
//   TooDeep node). Lists do not add depth with their length.
// - A Slots node has popcount(slot mask) children that are not Error nodes,
//   in slot order; a List node's mask is 0. Error nodes may stand among the
//   children of any node, anywhere: they hold what the parser skipped there.
//   slot() and the readers below pass over them; a consumer that walks
//   children meets them and must accept them (S6 is total over any tree:
//   core/verdict.md and theory notes, Hazel's rule).
// - Error nodes are never empty; Missing nodes always are.
// Storage is a structure of arrays; per node 15 bytes (kind, slot mask,
// attributes, begin and end token, subtree size). Accessors are the
// interface: the layout may change after B1's memory measurement without
// changing them.
class SyntaxTree {
public:
	SyntaxTree() = default;

	uint32_t size() const { return uint32_t(kinds_.size()); }
	NodeIndex root() const { return 0; }
	NodeKind kind(NodeIndex p_node) const { return kinds_[p_node]; }
	uint8_t attrs(NodeIndex p_node) const { return attrs_[p_node]; }
	uint8_t slot_mask(NodeIndex p_node) const { return slots_[p_node]; }
	uint32_t subtree_size(NodeIndex p_node) const { return sizes_[p_node]; }
	TokenIndex begin_token(NodeIndex p_node) const { return begin_[p_node]; }
	TokenIndex end_token(NodeIndex p_node) const { return end_[p_node]; }
	bool is_empty(NodeIndex p_node) const { return begin_[p_node] == end_[p_node]; }
	// Bytes from the first token's offset to the last token's end; empty at
	// the next token's offset for an empty node.
	base::Span span(const TokenArray &p_tokens, NodeIndex p_node) const;
	// Whether `p_node` lies in the subtree of `p_ancestor` (or is it).
	bool contains(NodeIndex p_ancestor, NodeIndex p_node) const { return p_ancestor <= p_node && p_node < p_ancestor + sizes_[p_ancestor]; }

	// The present part of a Slots node, or NO_NODE; Error children are not
	// counted. A required part is never NO_NODE (it may be Missing).
	bool has(NodeIndex p_node, uint8_t p_slot) const { return (slots_[p_node] >> p_slot) & 1; }
	NodeIndex slot(NodeIndex p_node, uint8_t p_slot) const;

	// Children of any node, in order. Iterating is O(children); no recursion.
	class ChildIterator {
	public:
		NodeIndex operator*() const { return node_; }
		ChildIterator &operator++() {
			node_ += tree_->sizes_[node_];
			return *this;
		}
		bool operator!=(const ChildIterator &p_other) const { return node_ != p_other.node_; }

	private:
		friend class SyntaxTree;
		ChildIterator(const SyntaxTree *p_tree, NodeIndex p_node) :
				tree_(p_tree), node_(p_node) {}
		const SyntaxTree *tree_;
		NodeIndex node_;
	};
	struct Children {
		ChildIterator first, last;
		ChildIterator begin() const { return first; }
		ChildIterator end() const { return last; }
	};
	Children children(NodeIndex p_node) const { return { { this, p_node + 1 }, { this, p_node + sizes_[p_node] } }; }
	uint32_t child_count(NodeIndex p_node) const;
	// O(p_index).
	NodeIndex child(NodeIndex p_node, uint32_t p_index) const;
	NodeIndex first_child(NodeIndex p_node) const { return sizes_[p_node] > 1 ? p_node + 1 : NO_NODE; }

	size_t heap_bytes() const;

private:
	friend class TreeBuilder; // tree_builder.h
	std::vector<NodeKind> kinds_;
	std::vector<uint8_t> slots_;
	std::vector<uint8_t> attrs_;
	std::vector<TokenIndex> begin_;
	std::vector<TokenIndex> end_;
	std::vector<uint32_t> sizes_;
};

// No path from the root is longer. One level of spec §2.7 adds at most five
// nodes (a match statement in a block: MatchStmt, its List, a MatchBranch,
// its Block, the next statement), so 256 levels stay under 1,300; the parser
// also counts tree depth itself and makes a TooDeep node rather than pass
// this bound, whatever its level count says (parser.h). Consumers that
// recurse along the tree may rely on it.
inline constexpr uint32_t MAX_TREE_DEPTH = 2048;

// Own tokens: the tokens in a node's range that no child covers. Which node
// owns which token is fixed, so that the parser (which makes the ranges) and
// these readers agree:
// - A declaration owns its modifiers (`pub`, `static`, `async`), its keyword,
//   its name and the punctuation of its own syntax (`:`, `:=`, `=`, `->`);
//   its annotations are in its Annotations List, its parameters' parentheses
//   in its Params List.
// - A List, CallLink, SubscriptLink, TypeArgsLink, ArrayLiteral, DictLiteral,
//   ArrayPattern or DictPattern owns its brackets and the commas between its
//   children. A TypeSegment owns its name and the brackets of its arguments, a
//   TypeName the periods between its segments, a TypeParam its name, its `:`
//   and the `&`s between constraints. An interface's Extends List also owns the
//   `extends` before its types, so that it is not empty where the types are
//   missing.
// - A Block owns the layout tokens (Newline, Indent, Dedent) and the `;`
//   around and between its children; a statement or class item does not own
//   the Newline that ends it. A Block runs from the first token after the
//   colon that opens it to its Dedent (indented) or to the Newline that ends
//   its line (inline): the old parser consumed that Newline with the block,
//   and an `elif` or `else` on the next line is found after it. An
//   AccessorList and a MatchStmt's Branches List likewise own the Newline,
//   Indent and Dedent of the block they stand for.
// - A BinaryChain owns the operators between its operands; each link of a
//   PostfixChain owns its `.`, `(` `)`, `[` `]` or `?`; a TernaryChain owns
//   its `if` and `else` tokens.
// - Trivia lies in the range of the innermost node whose first and last
//   syntax tokens enclose it; trivia before a node's first syntax token is
//   its parent's.
// `pub`, `async`, `struct`, `interface`, `set` and `get` are Identifier
// tokens (token.h); where they stand as keywords they are never a name.
//
// The declared name, NO_TOKEN where the source lacks it (an error the parser
// has reported), for an anonymous enum and for an unnamed lambda:
// - ClassDecl, ClassNameClause, VarDecl, ConstDecl, FuncDecl, SignalDecl,
//   EnumDecl, StructDecl, InterfaceDecl, ForStmt, BindPattern, Lambda,
//   Annotation, MemberLink: the first name-like token after the keyword
//   (`class`, `class_name`, `var`, `const`, `func`, `signal`, `enum`,
//   `struct`, `interface`, `for`, `var`, `func`, `@`, `.`), the modifiers
//   before the keyword passed over;
// - Param: its first identifier, after a `...`;
// - EnumValue, Field, TypeParam: its first token;
// - NamedArg, FieldPattern: the identifier before `=`;
// - NamedAccessor: the identifier after `=` (the function it names).
TokenIndex name_token(const SyntaxTree &p_tree, const TokenArray &p_tokens, NodeIndex p_node);
// The node's keyword, after any modifiers (`var` in `pub static var x`), or
// for a node without one (`if`, `elif`, `else`, `return`, `@`, `.`, `(`,
// `[`, `?`, a prefix operator, `as`, `is`, `await` are keywords here) its
// first own syntax token. NO_TOKEN for an empty node.
TokenIndex lead_token(const SyntaxTree &p_tree, const TokenArray &p_tokens, NodeIndex p_node);
// The operator between operand `p_operand` (from 1) and the one before it
// in a BinaryChain, and its first token. O(p_operand): finding the operand
// hops over the ones before it.
BinaryOp binary_operator(const SyntaxTree &p_tree, const TokenArray &p_tokens, NodeIndex p_chain, uint32_t p_operand);
TokenIndex binary_operator_token(const SyntaxTree &p_tree, const TokenArray &p_tokens, NodeIndex p_chain, uint32_t p_operand);
// The same, after the operand node `p_left` of the chain `p_chain`, in time
// independent of the chain's length: what walking a long chain uses, with
// the operands from children(). NodeIndex and the operand's number are both
// uint32_t, so these take their own names rather than overload the above.
BinaryOp binary_operator_after(const SyntaxTree &p_tree, const TokenArray &p_tokens, NodeIndex p_chain, NodeIndex p_left);
TokenIndex binary_operator_token_after(const SyntaxTree &p_tree, const TokenArray &p_tokens, NodeIndex p_chain, NodeIndex p_left);
UnaryOp unary_operator(const SyntaxTree &p_tree, const TokenArray &p_tokens, NodeIndex p_unary);
// The operator token of an AssignStmt: Equal or a compound one.
TokenIndex assign_operator_token(const SyntaxTree &p_tree, const TokenArray &p_tokens, NodeIndex p_assign);
// The names of a TypeName's segments, or of those of the TypeName in a
// ConstructorPattern or an ExtendsClause, in order.
std::vector<TokenIndex> dotted_name(const SyntaxTree &p_tree, NodeIndex p_node);

// Walking a subtree in preorder with an explicit stack: each node is entered,
// then its children are walked, then it is exited. Memory is O(depth); no
// recursion, so any tree is walked on any stack.
class Walker {
public:
	struct Step {
		NodeIndex node = NO_NODE;
		bool exit = false;
	};

	Walker(const SyntaxTree &p_tree, NodeIndex p_root);
	// The next step; false after the root's exit.
	bool next(Step &r_step);
	// Right after entering a node: go to its exit without its children.
	void skip_children();
	// The nodes entered and not yet exited, outermost first; during an exit
	// step the exited node is no longer among them.
	const std::vector<NodeIndex> &open() const { return open_; }

private:
	const SyntaxTree *tree_;
	std::vector<NodeIndex> open_;
	NodeIndex next_ = NO_NODE;
	NodeIndex end_ = NO_NODE;
	bool pending_exit_ = false;
};

// The nodes from the root down to the innermost node whose range contains
// the byte `p_offset` (or touches it from the left, for a caret right after
// a name): what hover and completion start from. Descends by sibling hops.
std::vector<NodeIndex> path_to(const SyntaxTree &p_tree, const TokenArray &p_tokens, uint32_t p_offset);

// The parent of every node, for tools that walk upward from many nodes:
// 4 bytes per node, made only when asked.
std::vector<NodeIndex> parents_of(const SyntaxTree &p_tree);

// A node inside a body, named relative to the body (target architecture
// §8.1 step 4; derivation §3.3: "所属声明 + 局部序号"). The body's root is
// the node the outline records for it (outline.h BodyRef); `local` is the
// node's index minus the root's, which an edit outside the body leaves
// unchanged because the body's nodes are a contiguous range. Results that
// outlive one parse (checked bodies, diagnostics of bodies, the source map of
// later products under either shape of the body pipeline) refer to syntax by
// this, and turn it back into a NodeIndex against the tree at hand.
struct BodyNode {
	base::BodyId body;
	uint32_t local = 0;

	bool operator==(const BodyNode &p_other) const { return body == p_other.body && local == p_other.local; }
};

inline uint32_t local_index(NodeIndex p_body_root, NodeIndex p_node) {
	return p_node - p_body_root;
}
inline NodeIndex node_at_local(NodeIndex p_body_root, uint32_t p_local) {
	return p_body_root + p_local;
}

} // namespace petrichor::compiler::syntax
