#pragma once

#include "compiler/front/answer.h"
#include "front/lean_library.h"

#include <optional>
#include <utility>
#include <variant>

namespace petrichor::tests {

namespace wire = compiler::front::wire;

struct Called {
	int status = -1; // A PetrichorFrontStatus, or still -1 if a question was unreadable.
	wire::Bytes answer;
	wire::Bytes said;
	int results = 0;
	int questions = 0;
	// The first one that got no answer. The result may follow from that (admit/front.h).
	std::optional<wire::Question> unanswered;
};

// Makes one call on this thread. Without facts, or without items, there is no answer to a
// question about one.
inline Called call_here(PetrichorFrontJob p_job, const wire::Bytes &p_input, const compiler::front::Facts *p_facts, const compiler::front::Items *p_items = nullptr) {
	struct NoItems final : public compiler::front::Items {
		const wire::Bytes *find(const wire::Item &) const override { return nullptr; }
	};
	struct Host {
		const compiler::front::Facts *facts;
		const compiler::front::Items &items;
		Called &called;
		wire::Bytes answer; // It has to stay until the next question.
		bool unreadable = false;
	};
	const auto ask = [](void *p_context, const uint8_t *p_question, size_t p_size, PetrichorBytes *r_answer) noexcept {
		Host &host = *static_cast<Host *>(p_context);
		*r_answer = {};
		host.called.questions++;
		host.answer.clear();
		wire::Question question;
		if (!wire::decode(wire::Bytes(p_question, p_question + p_size), question)) {
			host.unreadable = true;
			return;
		}
		bool answered = false;
		if (const wire::Fact *fact = std::get_if<wire::Fact>(&question)) {
			answered = host.facts && !host.facts->answer(*fact, host.items, host.answer);
		} else if (const wire::Bytes *known = host.items.find(std::get<wire::Item>(question))) {
			host.answer = *known;
			answered = true;
		}
		if (answered) {
			*r_answer = { host.answer.data(), host.answer.size() };
		} else if (!host.called.unanswered) {
			host.called.unanswered = std::move(question);
		}
	};
	const auto receive = [](void *p_context, const PetrichorBytes *p_answer, const PetrichorBytes *p_said) noexcept {
		Called &result = static_cast<Host *>(p_context)->called;
		result.results++;
		result.answer.assign(p_answer->data, p_answer->data + p_answer->size);
		result.said.assign(p_said->data, p_said->data + p_said->size);
	};
	const NoItems none;
	Called called;
	Host host{ p_facts, p_items ? *p_items : none, called, {} };
	const int status = lean_front()(p_job, p_input.data(), p_input.size(), ask, &host, receive, &host);
	if (!host.unreadable) {
		called.status = status;
	}
	return called;
}

} // namespace petrichor::tests
