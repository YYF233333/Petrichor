#pragma once

#include "compiler/front/solver.h"

#include <functional>

namespace petrichor::tests::solver {

using namespace compiler::front;
using wire::Bytes;
using wire::Fact;
using wire::Item;
using wire::Question;

inline Item node(uint32_t p_id) {
	return { Item::Base{ { p_id, 0 } } };
}

inline Item body(uint32_t p_id) {
	return { Item::Body{ { { 1, p_id }, { wire::Role::Func{} } } } };
}

inline Fact fact(uint32_t p_id) {
	return { Fact::Global{ p_id } };
}

struct Program {
	uint32_t value = 0;
	std::vector<Question> questions;
	// If the first answer is even, skip the rest of the questions.
	bool conditional = false;
	bool exists = true;

	void write(Bytes &r_bytes) const {
		wire::write(r_bytes, value);
		wire::write(r_bytes, conditional);
		wire::write(r_bytes, questions);
	}
};

struct Project : Inputs, Facts {
	std::vector<Program> nodes;
	std::vector<Program> bodies;
	Program script;
	Program circle;
	std::vector<Item> headers;
	std::vector<uint32_t> values;
	std::vector<std::optional<compiler::snapshot::InputRequest>> absent;
	uint64_t state = 1;
	std::vector<uint64_t> changed;
	std::function<void(uint32_t)> on_fact;

	std::optional<Bytes> item(const Item &p_item) const override {
		const auto *b = p_item.if_is<Item::Body>();
		const Program &program = b ? bodies[b->b.owner.path] : nodes[p_item.if_is<Item::Base>()->c.file];
		if (!program.exists) {
			return std::nullopt;
		}
		Bytes input = wire::encode(p_item);
		program.write(input);
		return input;
	}

	Bytes cycle(const Cycle &p_items) const override {
		Bytes input = wire::encode(p_items);
		circle.write(input);
		return input;
	}

	Bytes file(uint32_t) const override {
		Bytes input;
		script.write(input);
		for (uint32_t i = 0; i < bodies.size(); i++) {
			if (bodies[i].exists) {
				wire::write(input, body(i));
				bodies[i].write(input);
			}
		}
		return input;
	}

	std::vector<Item> heads(uint32_t) const override { return headers; }
	std::vector<Item> body_items(uint32_t) const override { return {}; }
	Bytes whole(uint32_t p_file) const override { return file(p_file); }

	uint64_t revision() const override { return state; }
	uint64_t since(const Fact &p_fact) const override {
		if (const auto *global = p_fact.if_is<Fact::Global>()) {
			if (global->n < changed.size()) {
				return changed[global->n];
			}
		}
		return state;
	}

	std::optional<Missing> answer(const Fact &p_fact, const Items &p_items, Bytes &r_bytes) const override {
		if (const auto *sharers = p_fact.if_is<Fact::Sharers>()) {
			const Item base = node(sharers->c.file);
			const Bytes *answer = p_items.find(base);
			if (!answer) {
				return base;
			}
			r_bytes = *answer;
		} else if (const auto *global = p_fact.if_is<Fact::Global>()) {
			const uint32_t id = global->n;
			if (on_fact) {
				on_fact(id);
			}
			if (id < absent.size() && absent[id]) {
				return *absent[id];
			}
			wire::write(r_bytes, values[id]);
		} else {
			wire::write_word(r_bytes, 0);
		}
		return std::nullopt;
	}
};

inline wire::Summary summary(uint32_t p_value) {
	wire::Summary result;
	result.reads.push_back({ p_value, 0 });
	return result;
}

inline wire::Shown report(uint32_t p_value) {
	wire::Shown result;
	result.at_.v = wire::Stand::Autoload{ p_value };
	return result;
}

// One program folds the bytes it gets into a word. It keeps asking after a
// placeholder, even though the rest of that call must not affect the solver.
extern "C" inline PetrichorFrontStatus test_front(PetrichorFrontJob p_job, const uint8_t *p_input, size_t p_size, PetrichorFrontAsk p_ask, void *p_context, PetrichorFrontResult p_result, void *p_out) {
	wire::Reader input(p_input, p_size);
	auto run = [&]() {
		uint32_t value = 0;
		bool conditional = false;
		uint32_t count = 0;
		input.word(value);
		wire::read(input, conditional);
		input.word(count);
		for (uint32_t i = 0; i < count; i++) {
			const size_t start = input.at;
			Question question;
			wire::read(input, question);
			PetrichorBytes answer{};
			p_ask(p_context, input.data + start, input.at - start, &answer);
			for (size_t j = 0; j < answer.size; j++) {
				value = value * 31 + answer.data[j];
			}
			if (i == 0 && conditional && answer.size && !(answer.data[0] & 1)) {
				while (++i < count) {
					wire::read(input, question);
				}
			}
		}
		return value;
	};
	Bytes answer;
	Bytes said;
	if (p_job == PETRICHOR_FRONT_ITEM) {
		Item item;
		if (!wire::read(input, item)) {
			return PETRICHOR_FRONT_BAD_INPUT;
		}
		const uint32_t value = run();
		if (item.kind() == Item::Kind::Body) {
			wire::write(answer, summary(value));
			wire::write(said, wire::ItemSaid{ { report(value) }, {} });
		} else {
			wire::write(answer, value);
			wire::write(said, wire::ItemSaid{ {}, { { wire::Reason::Syntax{ value } } } });
		}
	} else if (p_job == PETRICHOR_FRONT_CYCLE) {
		Cycle items;
		if (!wire::read(input, items)) {
			return PETRICHOR_FRONT_BAD_INPUT;
		}
		uint32_t value = run();
		wire::ItemSaid reports;
		for (const Item &item : items) {
			value = value * 17 + item.if_is<Item::Base>()->c.file + 1;
			wire::write_sized(answer, wire::encode(value));
			reports.because.push_back({ wire::Reason::Item{ item } });
		}
		wire::write(said, reports);
	} else if (p_job == PETRICHOR_FRONT_FILE) {
		wire::write(answer, run());
		wire::FileSaid file;
		while (!input.done()) {
			Item item;
			if (!wire::read(input, item)) {
				return PETRICHOR_FRONT_BAD_INPUT;
			}
			const uint32_t value = run();
			file.bodies.push_back({ item.if_is<Item::Body>()->b, { { report(value) }, {}, {}, summary(value) } });
		}
		wire::write(said, file);
	} else if (p_job == PETRICHOR_FRONT_SAVED) {
		std::optional<uint32_t> file;
		if (!wire::read(input, file)) {
			return PETRICHOR_FRONT_BAD_INPUT;
		}
		wire::write(said, wire::SavedSaid{ { report(file.value_or(0)) }, {} });
	} else {
		wire::write(answer, run());
	}
	const PetrichorBytes a{ answer.data(), answer.size() };
	const PetrichorBytes s{ said.data(), said.size() };
	p_result(p_out, &a, &s);
	return PETRICHOR_FRONT_DONE;
}

} // namespace petrichor::tests::solver
