#pragma once

// A tree as text, read back from the bytes that the Lean front end gets
// (compiler/syntax/tree_wire.h) and from nothing else.

#include "base/support.h"
#include "compiler/syntax/tree_wire.h"

#include <cstdint>
#include <map>
#include <string>
#include <vector>

namespace petrichor::tests {

// A parsed text with its interned names.
struct NamedParse {
	Tables tables;
	std::shared_ptr<const syntax::ParsedFile> file;
	syntax::TokenNames names;
	std::map<uint32_t, std::string> texts; // by a name's id

	explicit NamedParse(const std::string &p_text);
};

struct WireRow {
	syntax::NodeKind kind = syntax::NodeKind::File;
	uint8_t attrs = 0, slots = 0, damaged = 0;
	uint32_t id = 0, first = 0, stop = 0;
	// Of a declared name, NO_TOKEN elsewhere.
	uint32_t name_token = syntax::NO_TOKEN;
};

struct WireText {
	// Whether the bytes were trees, each whole, and nothing after them.
	bool whole = false;
	std::vector<WireRow> rows;
	// A node is `Kind`, then `!` when tokens were skipped in it, `:` and what
	// its tokens say, its attributes in braces, and its parts in parentheses,
	// each part of a Slots kind with several slots after its slot's name.
	// `VarDecl:x{PUB}(Type=int Initializer=BinaryChain(1 + a))`. Written as in
	// the source: names, literals, `self`, `.member`, and type paths with their
	// arguments and `?`s, a `.` without a name as `.!`. Trees stand with a space
	// between them.
	std::string text;
};

// Of the trees from the byte `p_from` on.
WireText read_wire(const std::vector<uint8_t> &p_bytes, const NamedParse &p_parse, size_t p_from = 0);

// Of the subtree of `p_root`; "?" in place of a tree whose bytes are not one.
std::string tree_text(const NamedParse &p_parse, syntax::NodeIndex p_root);

} // namespace petrichor::tests
