#include "stack/workloads.h"

namespace petrichor::tests::stack {

namespace {

// Spec §2.7.
constexpr int LIMIT = 256;

std::string repeat(const std::string &p_text, int p_count) {
	std::string result;
	for (int i = 0; i < p_count; i++) {
		result += p_text;
	}
	return result;
}

// `p_leaf` as the argument of `p_count` nested calls, the first of them
// outermost.
std::string calls(int p_count, const std::string &p_leaf) {
	return repeat("absi(", p_count) + p_leaf + repeat(")", p_count);
}

// The body's statement is at level 1 and its calls from 2, so Deep.V is at
// `p_levels` - 1 and Deep, its operand, at `p_levels`. The literal of Deep's
// constant is at 256: the constant's calls start at 1.
Workload body(int p_levels) {
	Workload workload;
	workload.name = "body-" + std::to_string(p_levels) + "+initializer-256";
	workload.files = {
		{ "res://body.pet", "extends Node\n\nfunc f() -> void:\n\tvar x = " + calls(p_levels - 3, "Deep.V") + "\n\tprint(x)\n" },
		{ "res://deep.pet", "class_name Deep\nextends Node\n\npub const V = " + calls(LIMIT - 1, "1") + "\n" },
	};
	workload.compile = "res://body.pet";
	workload.past_limit = p_levels > LIMIT;
	return workload;
}

// The literal is at `p_levels`.
Workload declarations(int p_levels) {
	Workload workload;
	workload.name = "declarations-" + std::to_string(p_levels);
	workload.files = { { "res://declarations.pet", "extends Node\n\nconst V = " + calls(p_levels - 1, "1") + "\n" } };
	workload.compile = "res://declarations.pet";
	workload.mode = Workload::Mode::Declarations;
	workload.past_limit = p_levels > LIMIT;
	return workload;
}

// Link0 is compiled; Link<i>.V reads Link<i+1>.V inside its 250 calls, and
// the last one 1.
Workload chain_6x250() {
	constexpr int files = 6;
	Workload workload;
	workload.name = "chain-6x250";
	for (int i = 0; i < files; i++) {
		const std::string leaf = i + 1 < files ? "Link" + std::to_string(i + 1) + ".V" : "1";
		workload.files.push_back({ "res://link" + std::to_string(i) + ".pet", "class_name Link" + std::to_string(i) + "\nextends Node\n\npub const V = " + calls(250, leaf) + "\n" });
	}
	workload.compile = "res://link0.pet";
	return workload;
}

Workload chain_400() {
	constexpr int last = 400;
	Workload workload;
	workload.name = "chain-400";
	for (int i = 0; i <= last; i++) {
		const std::string value = i == 0 ? "1" : "[T" + std::to_string(i - 1) + ".V]";
		workload.files.push_back({ "res://t" + std::to_string(i) + ".pet", "class_name T" + std::to_string(i) + "\nextends Node\n\npub const V = " + value + "\n" });
	}
	workload.compile = "res://t" + std::to_string(last) + ".pet";
	return workload;
}

} // namespace

const std::vector<Workload> &workloads() {
	static const std::vector<Workload> all = {
		body(LIMIT),
		declarations(LIMIT),
		chain_6x250(),
		chain_400(),
		body(LIMIT + 1),
		declarations(LIMIT + 1),
	};
	return all;
}

const Workload *find_workload(std::string_view p_name) {
	for (const Workload &workload : workloads()) {
		if (workload.name == p_name) {
			return &workload;
		}
	}
	return nullptr;
}

} // namespace petrichor::tests::stack
