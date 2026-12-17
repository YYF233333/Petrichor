#pragma once

// Building a SyntaxTree (chunks.md: TREE owns it; the parser uses it).

#include "compiler/syntax/cst.h"
#include "compiler/syntax/token.h"

#include <cstdint>
#include <vector>

namespace petrichor::compiler::syntax {

// Builds a SyntaxTree in preorder from a parse that decides some parents
// after their first child (a binary chain after its first operand, a postfix
// chain after its base). It records events and lays the tree out in finish(),
// so no node is ever moved: O(tokens + nodes) time, no recursion.
class TreeBuilder {
public:
	struct Marker {
		uint32_t event = 0xFFFFFFFFu;
	};
	struct Done {
		uint32_t event = 0xFFFFFFFFu;
		NodeKind kind = NodeKind::Missing;
	};

	explicit TreeBuilder(const TokenArray &p_tokens);

	// Starts a node. Its range will begin at the first syntax token consumed
	// while it is open; trivia consumed before that belongs to its parent.
	Marker open();
	// Ends the node of `p_marker`, with its kind, its slot mask (for a Slots
	// kind: which parts were parsed, Missing ones included) and attributes.
	// That the children besides Error nodes are as many as the mask names is
	// an invariant of cst.h, which check_syntax (tests/compiler/syntax/
	// conventions.h) checks on every tree the tests parse.
	Done close(Marker p_marker, NodeKind p_kind, uint8_t p_slots = 0, uint8_t p_attrs = 0);
	// Starts a node that will be the parent of `p_done` and of what follows:
	// how a chain wraps the operand or base already parsed.
	Marker precede(Done p_done);
	// Drops a node that was opened but turned out not to be needed; its
	// children and tokens go to its parent.
	void abandon(Marker p_marker);
	// An empty Missing node at the current position.
	Done missing();
	// Takes tokens into the innermost open node, up to and not including
	// `p_end`, with the trivia among them.
	void consume_until(TokenIndex p_end);
	TokenIndex position() const { return position_; }
	uint32_t open_depth() const { return uint32_t(open_.size()); }

	// The tree, after the root's close; consumes the builder.
	SyntaxTree finish();

private:
	// Each event is a run of words that begins with its tag: an open is the
	// tag with the kind, slot mask and attributes in its upper bytes (filled
	// in by close()), the event of the node that precede() made its parent,
	// and the event of the node it was made to precede; a close is the tag
	// alone; a run of tokens is the tag and the token it ends before.
	enum : uint32_t {
		EVENT_OPEN = 1,
		EVENT_CLOSE,
		EVENT_TOKENS,
		EVENT_DROPPED, // an open that was abandoned, or that finish() has already made
	};
	static constexpr uint32_t OPEN_WORDS = 3;
	static constexpr uint32_t NONE = 0xFFFFFFFFu;

	const TokenArray *tokens_;
	TokenIndex position_ = 0;
	std::vector<uint32_t> events_;
	std::vector<uint32_t> open_;
	// The last event while it is a run of tokens, which consume_until() then
	// extends.
	uint32_t tokens_event_ = NONE;
};

} // namespace petrichor::compiler::syntax
