#include "compiler/syntax/tree_builder.h"

#include <algorithm>
#include <iterator>

namespace petrichor::compiler::syntax {

TreeBuilder::TreeBuilder(const TokenArray &p_tokens) :
		tokens_(&p_tokens) {}

TreeBuilder::Marker TreeBuilder::open() {
	const uint32_t event = uint32_t(events_.size());
	// Error until close() says what it is: a node the parser never closes.
	events_.insert(events_.end(), { EVENT_OPEN | uint32_t(NodeKind::Error) << 8, NONE, NONE });
	open_.push_back(event);
	tokens_event_ = NONE;
	return { event };
}

TreeBuilder::Done TreeBuilder::close(Marker p_marker, NodeKind p_kind, uint8_t p_slots, uint8_t p_attrs) {
	const auto found = std::find(open_.rbegin(), open_.rend(), p_marker.event);
	if (found == open_.rend()) {
		return { NONE, p_kind };
	}
	open_.erase(std::next(found).base());
	events_[p_marker.event] = EVENT_OPEN | uint32_t(p_kind) << 8 | uint32_t(p_slots) << 16 | uint32_t(p_attrs) << 24;
	events_.push_back(EVENT_CLOSE);
	tokens_event_ = NONE;
	return { p_marker.event, p_kind };
}

TreeBuilder::Marker TreeBuilder::precede(Done p_done) {
	const Marker marker = open();
	if (p_done.event < marker.event) {
		// A node that already has a parent from precede() is wrapped with it.
		uint32_t child = p_done.event;
		while (events_[child + 1] != NONE) {
			child = events_[child + 1];
		}
		events_[child + 1] = marker.event;
		events_[marker.event + 2] = child;
	}
	return marker;
}

void TreeBuilder::abandon(Marker p_marker) {
	const auto found = std::find(open_.rbegin(), open_.rend(), p_marker.event);
	if (found == open_.rend()) {
		return;
	}
	open_.erase(std::next(found).base());
	const uint32_t child = events_[p_marker.event + 2];
	if (child != NONE) {
		events_[child + 1] = NONE;
	}
	if (p_marker.event + OPEN_WORDS == events_.size()) {
		events_.resize(p_marker.event);
	} else {
		events_[p_marker.event] = EVENT_DROPPED;
	}
	tokens_event_ = NONE;
}

TreeBuilder::Done TreeBuilder::missing() {
	return close(open(), NodeKind::Missing);
}

void TreeBuilder::consume_until(TokenIndex p_end) {
	p_end = std::min(p_end, tokens_->size());
	if (p_end <= position_) {
		return;
	}
	if (tokens_event_ != NONE) {
		events_[tokens_event_ + 1] = p_end;
	} else {
		tokens_event_ = uint32_t(events_.size());
		events_.insert(events_.end(), { EVENT_TOKENS, p_end });
	}
	position_ = p_end;
}

SyntaxTree TreeBuilder::finish() {
	uint32_t count = 0;
	for (uint32_t at = 0; at < events_.size();) {
		switch (events_[at] & 0xFF) {
			case EVENT_OPEN:
				count++;
				at += OPEN_WORDS;
				break;
			case EVENT_DROPPED:
				at += OPEN_WORDS;
				break;
			case EVENT_TOKENS:
				at += 2;
				break;
			default:
				at++;
				break;
		}
	}
	SyntaxTree tree;
	tree.kinds_.reserve(count);
	tree.slots_.reserve(count);
	tree.attrs_.reserve(count);
	tree.begin_.reserve(count);
	tree.end_.reserve(count);
	tree.sizes_.reserve(count);

	// A node being laid out: the tokens it covers so far, by its own syntax
	// tokens and its children's ranges (none yet while `begin` is NONE), and
	// where it was opened, which is where it stays if it covers nothing.
	struct Laying {
		NodeIndex node;
		TokenIndex begin;
		TokenIndex end;
		TokenIndex opened_at;
	};
	std::vector<Laying> stack;
	TokenIndex position = 0;
	const auto cover = [](Laying &r_node, TokenIndex p_begin, TokenIndex p_end) {
		if (r_node.begin == NONE) {
			r_node.begin = p_begin;
			r_node.end = p_end;
		} else {
			r_node.begin = std::min(r_node.begin, p_begin);
			r_node.end = std::max(r_node.end, p_end);
		}
	};
	const auto start_node = [&](uint32_t p_event) {
		const uint32_t word = events_[p_event];
		stack.push_back({ tree.size(), NONE, NONE, position });
		tree.kinds_.push_back(NodeKind(word >> 8 & 0xFF));
		tree.slots_.push_back(uint8_t(word >> 16));
		tree.attrs_.push_back(uint8_t(word >> 24));
		tree.begin_.push_back(0);
		tree.end_.push_back(0);
		tree.sizes_.push_back(1);
	};
	const auto end_node = [&]() {
		Laying node = stack.back();
		stack.pop_back();
		if (node.begin == NONE) {
			node.begin = node.opened_at;
			node.end = node.opened_at;
		}
		// The root has no parent to take the trivia before its first token.
		if (node.node == 0) {
			node.begin = 0;
		}
		tree.begin_[node.node] = node.begin;
		tree.end_[node.node] = node.end;
		tree.sizes_[node.node] = tree.size() - node.node;
		if (!stack.empty()) {
			cover(stack.back(), node.begin, node.end);
		}
	};
	std::vector<uint32_t> chain;
	for (uint32_t at = 0; at < events_.size();) {
		switch (events_[at] & 0xFF) {
			case EVENT_OPEN: {
				// A node that precede() gave parents opens after them, outermost
				// first; their own opens, later in the events, are then passed.
				chain.clear();
				for (uint32_t event = at; event != NONE; event = events_[event + 1]) {
					chain.push_back(event);
				}
				for (auto event = chain.rbegin(); event != chain.rend(); ++event) {
					start_node(*event);
					if (*event != at) {
						events_[*event] = EVENT_DROPPED;
					}
				}
				at += OPEN_WORDS;
				break;
			}
			case EVENT_DROPPED:
				at += OPEN_WORDS;
				break;
			case EVENT_CLOSE:
				if (!stack.empty()) {
					end_node();
				}
				at++;
				break;
			case EVENT_TOKENS: {
				const TokenIndex until = events_[at + 1];
				if (!stack.empty()) {
					for (TokenIndex token = position; token < until; token++) {
						if (!is_trivia(tokens_->kind(token))) {
							cover(stack.back(), token, token + 1);
						}
					}
				}
				position = until;
				at += 2;
				break;
			}
			default:
				at++;
				break;
		}
	}
	while (!stack.empty()) {
		end_node();
	}
	events_ = {};
	open_ = {};
	tokens_event_ = NONE;
	return tree;
}

} // namespace petrichor::compiler::syntax
