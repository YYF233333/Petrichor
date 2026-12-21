#pragma once

// The side tables of a function body (pipeline memo §5.2): the facts typing
// committed, per node, keyed by the node's index within its body
// (syntax::BodyNode), which survives edits outside the body, and for a
// parameter's default, checked with the function's body, by which body
// (judgment.h NodeKey). There is no
// typed tree: tools read these, and Core-E is built from the same committed
// readings.
//
// Only committed groups enter (add() takes judgment.h Committed), so no
// reading of a dropped round is ever read from here.

#include "compiler/body/judgment.h"
#include "compiler/syntax/cst.h"
#include "compiler/types/type.h"

#include <cstdint>
#include <vector>

namespace petrichor::compiler::body {

// What tools ask of one node: for hover, go to, references and rename, its
// type where it is read, and what it selects.
struct NodeFacts {
	NodeKey node;
	Judgment<Reading> reading;
};

class BodyFacts {
public:
	void add(const Committed &p_group);
	// Null for a node no committed group read.
	const NodeFacts *at(NodeKey p_node) const;
	// In the order of their bodies, then of the nodes' local indices.
	const std::vector<NodeFacts> &all() const { return facts_; }

private:
	std::vector<NodeFacts> facts_;
};

} // namespace petrichor::compiler::body
