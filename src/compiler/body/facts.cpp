#include "compiler/body/facts.h"

#include <algorithm>

namespace petrichor::compiler::body {

void BodyFacts::add(const Committed &p_group) {
	for (const auto &[local, reading] : p_group.readings()) {
		const auto at = std::lower_bound(facts_.begin(), facts_.end(), local, [](const NodeFacts &p_facts, uint32_t p_local) { return p_facts.local < p_local; });
		if (at != facts_.end() && at->local == local) {
			at->reading = reading;
		} else {
			facts_.insert(at, NodeFacts{ local, reading, std::nullopt });
		}
	}
}

const NodeFacts *BodyFacts::at(uint32_t p_local) const {
	const auto at = std::lower_bound(facts_.begin(), facts_.end(), p_local, [](const NodeFacts &p_facts, uint32_t p_local) { return p_facts.local < p_local; });
	return at != facts_.end() && at->local == p_local ? &*at : nullptr;
}

} // namespace petrichor::compiler::body
