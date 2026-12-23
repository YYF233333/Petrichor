#pragma once

// Syntax trees as the bytes that the Lean front end reads. What the bytes are is
// written in lean/Front/TreeWire.lean and InputWire.lean, and what trees there
// are in lean/Front/Tree.lean; `lake exe syntax-check` holds this encoder to
// them.

#include "compiler/base/interner.h"
#include "compiler/syntax/parser.h"

#include <cstdint>
#include <optional>
#include <string>
#include <vector>

namespace petrichor::compiler::syntax {

// The ids of a file's names, interned once after the parse: a body is encoded
// more often than its file is parsed, and interning takes a lock.
class TokenNames {
public:
	TokenNames(const TokenArray &p_tokens, base::NameTable &p_table);

	// Of an identifier or keyword token; invalid for the others.
	base::NameId of(TokenIndex p_token) const { return names_[p_token]; }

private:
	std::vector<base::NameId> names_;
};

// Appends the bytes of the subtree of `p_node`. Its ids and tokens count from
// `p_root`, which is that node or one around it.
//
// Lean's strings are UTF-8. Of a file that is not, an error the lexer reports,
// each byte that is part of no character becomes U+FFFD.
void write_tree(const ParsedFile &p_file, const TokenNames &p_names, NodeIndex p_root, NodeIndex p_node, std::vector<uint8_t> &r_bytes);

// A declaration or a body, from whose node the ids and tokens of all its parts
// count (Out.Piece). Of the class of a file the root is the File, of a setter's
// body the SetterDecl, which holds its parameter and its block, and of any other
// body its own node.
struct Piece {
	const ParsedFile &file;
	const TokenNames &names;
	NodeIndex root;
};

// What a call of the Lean front end gets (admit/front.h): words, and trees that
// are parts of pieces. lean/Front/InputWire.lean says which words and trees each
// input has, and in which order.
class CallInput {
public:
	// Whether a file that the trees are from has a syntax error.
	explicit CallInput(bool p_errors) :
			words_{ p_errors } {}

	void word(uint32_t p_value) { words_.push_back(p_value); }
	void tree(const Piece &p_piece, NodeIndex p_node) {
		write_tree(p_piece.file, p_piece.names, p_piece.root, p_node, trees_);
	}

	// Front.Typing: how the type of a variable, a constant or a field is given, or
	// the result of a function; with `p_param`, that of this parameter. An
	// initializer or default counts from its own node, as a body.
	void typing(const Piece &p_declaration, NodeIndex p_param = NO_NODE);

	// What of a declaration is no body, by the names of its parts in Front.Head;
	// `head` is all of them. The ids and tokens of `init` count from the
	// initializer, which is a body.
	void type_params(const Piece &p_declaration);
	void extends(const Piece &p_declaration);
	void interfaces(const Piece &p_declaration);
	void type(const Piece &p_declaration);
	void params(const Piece &p_declaration);
	void fields(const Piece &p_declaration);
	void accessors(const Piece &p_declaration);
	void init(const Piece &p_declaration);
	void head(const Piece &p_declaration) {
		type_params(p_declaration);
		extends(p_declaration);
		interfaces(p_declaration);
		type(p_declaration);
		params(p_declaration);
		fields(p_declaration);
		accessors(p_declaration);
		init(p_declaration);
	}

	std::vector<uint8_t> bytes() const;

private:
	// The items of a List node, or of none, but for what the parser skipped.
	void list(const Piece &p_piece, NodeIndex p_list);
	void option(const Piece &p_piece, NodeIndex p_node);
	// A node without what it holds (Syntax.Loc).
	void place(const Piece &p_piece, NodeIndex p_node);

	std::vector<uint32_t> words_;
	std::vector<uint8_t> trees_;
};

// The path that a GetNode node writes, such as `A/B` or `%C`. None where the source breaks
// off in it.
std::optional<std::string> path_of(const SyntaxTree &p_tree, const TokenArray &p_tokens, NodeIndex p_node);

} // namespace petrichor::compiler::syntax
