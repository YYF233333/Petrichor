#pragma once

// A syntax tree as the bytes that the Lean front end reads. What the bytes are
// is written in lean/Front/TreeWire.lean, and what trees there are in
// lean/Front/Tree.lean; `lake exe syntax-check` holds this encoder to them.

#include "compiler/base/interner.h"
#include "compiler/syntax/parser.h"

#include <cstdint>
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

// What stands at the root of an encoded tree (Syntax.Root). A Missing or TooDeep
// node does not say what it stands for, so the caller does.
enum class TreePart : uint8_t {
	File,
	Item, // A class item, or a member of a struct or an interface.
	Accessor,
	Block, // Of statements.
	Expression,
	Type,
};

// Replaces `r_bytes` with the encoding of the subtree of `p_root`.
//
// Lean's strings are UTF-8. Of a file that is not, an error the lexer reports,
// each byte that is part of no character becomes U+FFFD.
void encode_tree(const ParsedFile &p_file, const TokenNames &p_names, NodeIndex p_root, TreePart p_part, std::vector<uint8_t> &r_bytes);

} // namespace petrichor::compiler::syntax
