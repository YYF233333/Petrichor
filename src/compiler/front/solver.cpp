#include "compiler/front/solver.h"

#include <iterator>
#include <set>
#include <tuple>
#include <unordered_map>
#include <utility>

namespace petrichor::compiler::front {

namespace {

using wire::Bytes;
using wire::Fact;
using wire::Item;
using wire::Question;

base::Fingerprint fingerprint(const Bytes &p_bytes) {
	base::FingerprintBuilder builder;
	if (!p_bytes.empty()) {
		builder.add_bytes(p_bytes.data(), p_bytes.size());
	}
	return builder.finish();
}

std::string words(const Bytes &p_bytes) {
	wire::Reader from(p_bytes);
	std::string text;
	for (uint32_t word; from.word(word);) {
		text += " " + std::to_string(word);
	}
	return text;
}

// Include the complete wire key, so even two parts of the same
// declaration or two paths through the same class are distinguishable.
std::string missing_item(const Item &p_item, const Bytes &p_key) {
	static constexpr const char *NAMES[] = { "alias", "base", "params", "cls", "iface", "type", "const", "legal", "body", "required", "loaded" };
	static_assert(std::size(NAMES) == std::variant_size_v<decltype(p_item.v)>);
	return std::string("No input for item ") + NAMES[p_item.v.index()] + " (wire words" + words(p_key) + ")";
}

std::string stale_fact(const Fact &p_fact, const Bytes &p_question) {
	static constexpr const char *NAMES[] = {
		"text", "name", "path", "counts", "decl", "members", "named", "global", "hostClass", "hostNames",
		"hostMember", "hostEnum", "builtin", "operators", "resource", "nodes", "sharers", "saved", "autoloads", "headless"
	};
	static_assert(std::size(NAMES) == std::variant_size_v<decltype(p_fact.v)>);
	return std::string("Facts::since is too low for ") + NAMES[p_fact.v.index()] + " (question words" + words(p_question) + ")";
}

// The solver has no PathTable. Keep requests in the order found, using
// the same identity as snapshot::normalize.
using RequestKey = std::tuple<size_t, base::FileId, base::Fingerprint, std::string>;

RequestKey key_of(const snapshot::InputRequest &p_request) {
	if (const auto *foreign = std::get_if<snapshot::ForeignMembersRequest>(&p_request)) {
		return { p_request.index(), foreign->script, foreign->source, {} };
	}
	if (const auto *resource = std::get_if<snapshot::ResourceTypeRequest>(&p_request)) {
		return { p_request.index(), resource->path, resource->content, {} };
	}
	const auto &scene = std::get<snapshot::SceneModelRequest>(p_request);
	return { p_request.index(), scene.path, scene.content, scene.embedded };
}

struct Frame {
	PetrichorFrontJob job = PETRICHOR_FRONT_ITEM;
	Item item;
	Bytes key;
	std::optional<uint32_t> file;
	Bytes input;
	base::Fingerprint hash;
	// Either checking the first 'next' answers of an earlier result, or
	// making the call and keeping what it asked before it had to wait.
	const Result *old = nullptr;
	size_t next = 0;
	std::vector<Asked> asked;
	std::shared_ptr<const Cycle> cycle;

	// These questions cover more than one item. They can justify reuse,
	// but cannot tell which item waits for the next.
	bool indirect() const { return old && (old->of_file || old->cycle); }

	template <typename F>
	void each_key(F p_use) const {
		if (cycle) {
			for (const Item &member : *cycle) {
				p_use(wire::encode(member));
			}
		} else if (job == PETRICHOR_FRONT_ITEM) {
			p_use(key);
		}
	}
};

} // namespace

class Solver::Run final : public Items {
	Solver &solver_;
	Store &store_;
	const Facts &facts_;
	const Inputs &inputs_;
	const StopFlag &stop_;
	const uint64_t revision_;
	std::vector<Frame> stack_;
	std::unordered_map<Bytes, size_t, Store::BytesHash> waiting_;
	std::unordered_set<std::shared_ptr<const Cycle>> tried_;
	std::unordered_map<Bytes, snapshot::InputRequest, Store::BytesHash> blocked_;
	std::set<RequestKey> requested_;
	Needs needs_;
	std::string error_;

	// The question in progress, shared by live calls and replay.
	std::optional<Missing> missing_;
	Bytes fact_answer_;
	std::optional<Result> received_;
	Bytes *output_ = nullptr;

	bool stopped() const { return stop_ != Stop::No || !error_.empty(); }

	const Result *current(const Bytes &p_key) const {
		const Result *item = store_.item(p_key);
		if (!item) {
			return nullptr;
		}
		const Result *owner = item;
		if (item->cycle) {
			owner = store_.item(wire::encode(item->cycle->front()));
			if (!owner || owner->cycle != item->cycle) {
				return nullptr;
			}
		}
		return owner->checked == revision_ ? item : nullptr;
	}

	const Bytes *find(const Item &p_item) const override {
		const Result *result = current(wire::encode(p_item));
		return result ? &result->answer : nullptr;
	}

	const Bytes *answer(const Question &p_question) {
		if (const auto *item = std::get_if<Item>(&p_question)) {
			const Bytes *bytes = find(*item);
			if (!bytes) {
				missing_ = *item;
			}
			return bytes;
		}
		fact_answer_.clear();
		missing_ = facts_.answer(std::get<Fact>(p_question), *this, fact_answer_);
		return missing_ ? nullptr : &fact_answer_;
	}

	static void ask(void *p_context, const uint8_t *p_question, size_t p_size, PetrichorBytes *r_answer) noexcept {
		Run &run = *static_cast<Run *>(p_context);
		*r_answer = {};
		run.solver_.counts_.questions++;
		if (run.missing_ || run.stopped()) {
			return;
		}
		wire::Reader from(p_question, p_size);
		Question question;
		if (!wire::read(from, question) || !from.done()) {
			run.error_ = "Unreadable front end question at byte " + std::to_string(from.at);
			return;
		}
		const Bytes *bytes = run.answer(question);
		if (!bytes || run.stopped()) {
			return;
		}
		*r_answer = { bytes->data(), bytes->size() };
		const Fact *fact = std::get_if<Fact>(&question);
		if (!fact || (fact->kind() != Fact::Kind::Name && fact->kind() != Fact::Kind::Text)) {
			run.stack_.back().asked.push_back({ Bytes(p_question, p_question + p_size), fingerprint(*bytes) });
		}
	}

	static void receive(void *p_context, const PetrichorBytes *p_answer, const PetrichorBytes *p_said) noexcept {
		Run &run = *static_cast<Run *>(p_context);
		if (run.missing_ || run.stopped()) {
			return;
		}
		Result &result = run.received_.emplace();
		if (p_answer->size) {
			result.answer.assign(p_answer->data, p_answer->data + p_answer->size);
		}
		if (p_said->size) {
			result.said.assign(p_said->data, p_said->data + p_said->size);
		}
	}

	void push(Frame p_frame) {
		p_frame.each_key([&](const Bytes &key) { waiting_.emplace(key, stack_.size()); });
		stack_.push_back(std::move(p_frame));
	}

	void pop() {
		stack_.back().each_key([&](const Bytes &key) { waiting_.erase(key); });
		stack_.pop_back();
	}

	void retry(Frame &r_frame) {
		if (r_frame.cycle) {
			r_frame.each_key([&](const Bytes &key) { waiting_.erase(key); });
			r_frame.cycle.reset();
			waiting_.emplace(r_frame.key, stack_.size() - 1);
		}
		r_frame.old = nullptr;
	}

	// Try the whole cycle once, whichever member we reached first. One
	// replaced member (or one removed by retain) breaks the group.
	const Result *old_cycle(const std::shared_ptr<const Cycle> &p_cycle, const Frame &p_entry) {
		if (!tried_.insert(p_cycle).second) {
			return nullptr;
		}
		base::FingerprintBuilder builder;
		for (const Item &member : *p_cycle) {
			const Bytes key = wire::encode(member);
			const Result *result = store_.item(key);
			if (!result || result->cycle != p_cycle || waiting_.count(key) || stopped()) {
				return nullptr;
			}
			if (key == p_entry.key) {
				builder.add(p_entry.hash);
				continue;
			}
			const auto input = inputs_.item(member);
			if (!input) {
				return nullptr;
			}
			builder.add(fingerprint(*input));
		}
		const Result *first = store_.item(wire::encode(p_cycle->front()));
		return first->input == builder.finish() ? first : nullptr;
	}

	void need(const snapshot::InputRequest &p_request) {
		while (!stack_.empty()) {
			Frame &top = stack_.back();
			if (top.indirect()) {
				retry(top);
				return;
			}
			top.each_key([&](const Bytes &key) { blocked_.emplace(key, p_request); });
			pop();
		}
		if (requested_.insert(key_of(p_request)).second) {
			needs_.inputs.push_back(p_request);
		}
	}

	void close_cycle(size_t p_start) {
		// An indirect wait can be anywhere along the path, even between
		// a cycle call and one of its own members.
		for (size_t i = p_start; i < stack_.size(); i++) {
			if (stack_[i].indirect()) {
				while (stack_.size() > i + 1) {
					pop();
				}
				retry(stack_.back());
				return;
			}
		}
		size_t first = p_start;
		for (size_t i = p_start; i < stack_.size(); i++) {
			if (stack_[i].job == PETRICHOR_FRONT_CYCLE) {
				error_ = "A cycle call depends on its own cycle";
				return;
			}
			if (stack_[i].key < stack_[first].key) {
				first = i;
			}
		}
		Frame group;
		group.job = PETRICHOR_FRONT_CYCLE;
		auto members = std::make_shared<Cycle>();
		members->reserve(stack_.size() - p_start);
		base::FingerprintBuilder hash;
		size_t i = first;
		do {
			if (stopped()) {
				return;
			}
			Frame &member = stack_[i];
			members->push_back(member.item);
			hash.add(member.hash);
			if (member.old) {
				const auto &asked = member.old->asked;
				group.asked.insert(group.asked.end(), asked.begin(), asked.begin() + member.next);
			} else {
				group.asked.insert(group.asked.end(), std::make_move_iterator(member.asked.begin()), std::make_move_iterator(member.asked.end()));
			}
			if (++i == stack_.size()) {
				i = p_start;
			}
		} while (i != first);
		while (stack_.size() > p_start) {
			pop();
		}
		group.hash = hash.finish();
		group.input = inputs_.cycle(*members);
		group.cycle = std::move(members);
		push(std::move(group));
	}

	void request(const Item &p_item) {
		Bytes key = wire::encode(p_item);
		if (current(key)) {
			solver_.counts_.reused++;
			return;
		}
		const auto waiting = waiting_.find(key);
		if (waiting != waiting_.end()) {
			close_cycle(waiting->second);
			return;
		}
		const auto blocked = blocked_.find(key);
		if (blocked != blocked_.end()) {
			need(blocked->second);
			return;
		}
		auto input = inputs_.item(p_item);
		if (!input) {
			if (!stack_.empty() && stack_.back().old) {
				retry(stack_.back());
			} else {
				error_ = missing_item(p_item, key);
			}
			return;
		}
		Frame frame;
		frame.item = p_item;
		frame.key = std::move(key);
		frame.input = std::move(*input);
		frame.hash = fingerprint(frame.input);
		if (const Result *old = store_.item(frame.key)) {
			if (old->cycle) {
				frame.old = old_cycle(old->cycle, frame);
				if (frame.old) {
					frame.cycle = old->cycle;
				}
			} else if (old->input == frame.hash) {
				frame.old = old;
			}
		}
		push(std::move(frame));
	}

	void publish_cycle(const Frame &p_frame, Result p_result) {
		const Cycle &cycle = *p_frame.cycle;
		wire::Reader from(p_result.answer);
		std::vector<Bytes> answers(cycle.size());
		for (Bytes &answer : answers) {
			if (!from.sized(answer)) {
				error_ = "Unreadable cycle answer at byte " + std::to_string(from.at);
				return;
			}
		}
		if (!from.done()) {
			error_ = "Extra bytes after the last cycle answer";
			return;
		}
		if (stopped()) {
			return;
		}
		for (size_t i = 0; i < cycle.size(); i++) {
			Result result = i == 0 ? std::move(p_result) : Result();
			result.answer = std::move(answers[i]);
			result.cycle = p_frame.cycle;
			store_.put_item(wire::encode(cycle[i]), std::move(result));
		}
	}

	void publish_file(const Frame &p_frame, Result p_result) {
		wire::FileSaid said;
		if (!wire::decode(p_result.said, said)) {
			error_ = "Unreadable FileSaid for file " + std::to_string(*p_frame.file);
			return;
		}
		uint64_t twice = 0;
		std::vector<std::pair<Bytes, Result>> bodies;
		for (auto &[id, body] : said.bodies) {
			if (stopped()) {
				return;
			}
			const Item item{ Item::Body{ id } };
			Bytes key = wire::encode(item);
			if (current(key)) {
				if (solver_.called_bodies_.count(key)) {
					twice++;
				}
				continue;
			}
			const auto input = inputs_.item(item);
			if (!input) {
				error_ = missing_item(item, key);
				return;
			}
			Result result;
			result.of_file = true;
			result.checked = revision_;
			result.input = fingerprint(*input);
			result.asked = p_result.asked;
			result.answer = wire::encode(body.summary);
			result.said = wire::encode(wire::ItemSaid{ std::move(body.reports), {} });
			bodies.emplace_back(std::move(key), std::move(result));
		}
		for (auto &[key, result] : bodies) {
			store_.put_item(std::move(key), std::move(result));
		}
		solver_.counts_.bodies_twice += twice;
		store_.put_file(*p_frame.file, std::move(p_result));
	}

	void publish(const Frame &p_frame, Result p_result) {
		p_result.checked = revision_;
		switch (p_frame.job) {
			case PETRICHOR_FRONT_ITEM:
				if (p_frame.item.kind() == Item::Kind::Body) {
					solver_.called_bodies_.insert(p_frame.key);
				}
				store_.put_item(p_frame.key, std::move(p_result));
				break;
			case PETRICHOR_FRONT_CYCLE:
				publish_cycle(p_frame, std::move(p_result));
				break;
			case PETRICHOR_FRONT_FILE:
				publish_file(p_frame, std::move(p_result));
				break;
			case PETRICHOR_FRONT_SAVED:
				store_.put_saved(p_frame.file, std::move(p_result));
				break;
			case PETRICHOR_FRONT_PROBE:
			case PETRICHOR_FRONT_TEXTS:
				*output_ = std::move(p_result.answer);
				break;
		}
		pop();
	}

	void check(Frame &r_frame) {
		const Result &old = *r_frame.old;
		if (r_frame.next == old.asked.size()) {
			solver_.counts_.reused++;
			// Of a file, this does not say that its bodies' results are right: they
			// have the same questions, and are gone through when somebody asks for them.
			old.checked = revision_;
			pop();
			return;
		}
		const Asked &asked = old.asked[r_frame.next];
		Question question;
		if (!wire::decode(asked.question, question)) {
			error_ = "Unreadable recorded question" + words(asked.question);
			return;
		}
		const Fact *fact = std::get_if<Fact>(&question);
		const bool unchanged = fact && old.checked < revision_ && facts_.since(*fact) <= old.checked;
		if (!unchanged || solver_.distrust_since_) {
			const Bytes *bytes = answer(question);
			if (!bytes) {
				return;
			}
			if (fingerprint(*bytes) != asked.answer) {
				if (unchanged) {
					error_ = stale_fact(*fact, asked.question);
				} else {
					retry(r_frame);
				}
				return;
			}
		}
		r_frame.next++;
	}

	void call(Frame &r_frame) {
		if (!r_frame.cycle) {
			r_frame.asked.clear();
		}
		const size_t prefix = r_frame.asked.size();
		const PetrichorFrontStatus status = solver_.front_(r_frame.job, r_frame.input.data(), r_frame.input.size(), ask, this, receive, this);
		if (stopped()) {
			return;
		}
		if (status != PETRICHOR_FRONT_DONE) {
			error_ = "Front end job " + std::to_string(r_frame.job) + " returned status " + std::to_string(status);
			return;
		}
		if (missing_) {
			if (std::holds_alternative<Item>(*missing_)) {
				solver_.counts_.given_up++;
			}
			if (r_frame.cycle) {
				r_frame.asked.resize(prefix);
			}
			return;
		}
		solver_.counts_.calls++;
		received_->asked = std::move(r_frame.asked);
		received_->input = r_frame.hash;
		publish(r_frame, std::move(*received_));
	}

	void solve() {
		while (!stack_.empty() && !stopped()) {
			Frame &top = stack_.back();
			missing_.reset();
			if (top.old) {
				check(top);
			} else {
				call(top);
			}
			if (missing_ && !stopped()) {
				if (const auto *item = std::get_if<Item>(&*missing_)) {
					request(*item);
				} else {
					need(std::get<snapshot::InputRequest>(*missing_));
				}
			}
		}
	}

public:
	Run(Solver &r_solver, const StopFlag &p_stop) :
			solver_(r_solver), store_(*r_solver.store_), facts_(*r_solver.facts_), inputs_(*r_solver.inputs_), stop_(p_stop), revision_(facts_.revision()) {
		if (revision_ != solver_.body_revision_) {
			solver_.body_revision_ = revision_;
			solver_.called_bodies_.clear();
		}
	}

	void items(const std::vector<Item> &p_items) {
		for (const Item &item : p_items) {
			if (stopped()) {
				return;
			}
			request(item);
			solve();
		}
	}

	void file(PetrichorFrontJob p_job, std::optional<uint32_t> p_file) {
		const bool script = p_job == PETRICHOR_FRONT_FILE;
		const Result *old = script ? store_.file(*p_file) : store_.saved(p_file);
		if (old && old->checked == revision_) {
			solver_.counts_.reused++;
			return;
		}
		Frame frame;
		frame.job = p_job;
		frame.file = p_file;
		frame.input = script ? inputs_.file(*p_file) : wire::encode(p_file);
		frame.hash = fingerprint(frame.input);
		if (old && old->input == frame.hash) {
			frame.old = old;
		}
		push(std::move(frame));
		solve();
	}

	Ended once(PetrichorFrontJob p_job, const Bytes &p_input, Bytes &r_answer) {
		Frame frame;
		frame.job = p_job;
		frame.input = p_input;
		output_ = &r_answer;
		push(std::move(frame));
		solve();
		return end();
	}

	bool running() const { return !stopped(); }

	Ended end() {
		switch (stop_.load()) {
			case Stop::GiveWay:
				return GaveWay{};
			case Stop::Drop:
				return Dropped{};
			case Stop::No:
				break;
		}
		if (!error_.empty()) {
			return Failed{ std::move(error_) };
		}
		if (!needs_.inputs.empty()) {
			return std::move(needs_);
		}
		return Done{};
	}
};

void Solver::set_state(const Facts &p_facts, const Inputs &p_inputs) {
	facts_ = &p_facts;
	inputs_ = &p_inputs;
}

Ended Solver::items(const std::vector<wire::Item> &p_items, const StopFlag &p_stop) {
	Run run(*this, p_stop);
	run.items(p_items);
	return run.end();
}

Ended Solver::files(const std::vector<uint32_t> &p_files, const StopFlag &p_stop) {
	Run run(*this, p_stop);
	for (uint32_t file : p_files) {
		if (!run.running()) {
			return run.end();
		}
		run.items(inputs_->heads(file));
	}
	for (uint32_t file : p_files) {
		if (!run.running()) {
			break;
		}
		run.file(PETRICHOR_FRONT_FILE, file);
	}
	return run.end();
}

Ended Solver::saved(const std::vector<std::optional<uint32_t>> &p_files, const StopFlag &p_stop) {
	Run run(*this, p_stop);
	for (const auto file : p_files) {
		if (!run.running()) {
			break;
		}
		run.file(PETRICHOR_FRONT_SAVED, file);
	}
	return run.end();
}

Ended Solver::probe(const wire::Bytes &p_input, const StopFlag &p_stop, wire::Bytes &r_answer) {
	return Run(*this, p_stop).once(PETRICHOR_FRONT_PROBE, p_input, r_answer);
}

Ended Solver::texts(const wire::Bytes &p_input, const StopFlag &p_stop, wire::Bytes &r_answer) {
	return Run(*this, p_stop).once(PETRICHOR_FRONT_TEXTS, p_input, r_answer);
}

} // namespace petrichor::compiler::front
