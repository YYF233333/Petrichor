#pragma once

#include "compiler/front/answer.h"
#include "front/transcript.h"

#include <map>
#include <variant>

namespace petrichor::tests {

// What the items of a sample were worked out to.
class KnownItems final : public compiler::front::Items {
public:
	explicit KnownItems(const Transcript &p_transcript) {
		for (const Answered &answered : p_transcript.items) {
			answers_.emplace(wire::encode(std::get<wire::Item>(answered.question)), answered.answer);
		}
	}
	const wire::Bytes *find(const wire::Item &p_item) const override {
		const auto found = answers_.find(wire::encode(p_item));
		return found == answers_.end() ? nullptr : &found->second;
	}

private:
	std::map<wire::Bytes, wire::Bytes> answers_;
};

} // namespace petrichor::tests
