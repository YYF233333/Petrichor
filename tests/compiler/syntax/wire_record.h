#pragma once

// Encoded trees and inputs of calls in a file for `lake exe syntax-check`
// (lean/SyntaxCheck.lean).

#include "compiler/syntax/tree_wire.h"

#include <cstdint>
#include <cstdio>
#include <vector>

namespace petrichor::tests {

namespace syntax = compiler::syntax;

// What stands at the root of a tree (Syntax.Root). A Missing or TooDeep node
// does not say what it stands for.
enum class TreePart : uint8_t {
	File,
	Item, // A class item, or a member of a struct or an interface.
	Accessor,
	Block, // Of statements.
	Expression,
	Type,
};

// Each record is its size in four bytes, a byte that tells what it is, and its
// bytes: a TreePart, whether the file has errors, and a tree, or one more than
// the last TreePart for the input of an item call, two more for a cycle's, three
// more for a file's.
class WireRecord {
public:
	// Writes nowhere without a path.
	explicit WireRecord(const char *p_path);
	~WireRecord();
	WireRecord(const WireRecord &) = delete;
	WireRecord &operator=(const WireRecord &) = delete;

	void tree(TreePart p_part, bool p_errors, const std::vector<uint8_t> &p_bytes);
	// The input of a file call, for all that the file declares, and with
	// `p_items` the inputs of the item calls. The numbers of the declarations
	// are the order of their nodes.
	void inputs(const syntax::ParsedFile &p_file, const syntax::TokenNames &p_names, bool p_items);

private:
	void add(uint8_t p_what, const std::vector<uint8_t> &p_bytes);

	std::FILE *file_ = nullptr;
	std::vector<uint8_t> buffer_;
};

} // namespace petrichor::tests
