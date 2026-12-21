#include "compiler/body/facts.h"

#include <algorithm>

namespace petrichor::compiler::body {

void BodyFacts::add(const Committed &p_group) {
	for (const auto &[node, reading] : p_group.readings()) {
		const auto at = std::lower_bound(facts_.begin(), facts_.end(), node, [](const NodeFacts &p_facts, NodeKey p_node) { return p_facts.node < p_node; });
		if (at != facts_.end() && at->node == node) {
			at->reading = reading;
		} else {
			facts_.insert(at, NodeFacts{ node, reading });
		}
	}
}

const NodeFacts *BodyFacts::at(NodeKey p_node) const {
	const auto at = std::lower_bound(facts_.begin(), facts_.end(), p_node, [](const NodeFacts &p_facts, NodeKey p_key) { return p_facts.node < p_key; });
	return at != facts_.end() && at->node == p_node ? &*at : nullptr;
}

} // namespace petrichor::compiler::body
