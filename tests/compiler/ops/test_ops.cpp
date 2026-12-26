#include "doctest.h"
#include "ops/ops.h"

#include <cmath>
#include <cstdint>
#include <fstream>
#include <sstream>
#include <string>
#include <string_view>
#include <vector>

// The operation table (ops/ops.h): the primitives compiled from Lean, what
// the lowering of three constructs of the 0.4 step-1 subset finds in it, and
// the Σ lines its rows print.

namespace {

namespace ops = petrichor::ops;
using namespace std::string_literals;
using namespace std::string_view_literals;

struct Vector {
	const char *prim;
	uint64_t args[3];
	uint64_t result;
};

// Each row of lean/Ops/Table.lean on boundary values, with the results that
// Lean's compiled definitions gave and, but for float32, the kernel confirmed
// (lean/Ops/Gen.lean).
const Vector VECTORS[] = {
#include "ops/prims.vectors.gen.inc"
};

std::string list(const char *const *p_items, uint32_t p_count) {
	std::string text;
	for (uint32_t i = 0; i < p_count; i++) {
		text += (i ? ", "s : ""s) + p_items[i];
	}
	return text;
}

std::string indices(const char *p_word, const uint32_t *p_items, uint32_t p_count) {
	std::string text;
	for (uint32_t i = 0; i < p_count; i++) {
		text += (i ? " " : " "s + p_word + " ") + std::to_string(p_items[i]);
	}
	return text;
}

// Terms and rows in the line format of src/ops/ops.txt.
std::string term(const ops::Term *&p_term) {
	const ops::Term &t = *p_term++;
	if (t.kind == ops::Term::Kind::OPERAND) {
		return "#" + std::to_string(t.index);
	}
	std::string text = t.kind == ops::Term::Kind::PRIM ? ops::PRIMS[t.index].name : "@"s + ops::STORAGES[t.index].name;
	text += "(";
	for (uint32_t i = 0; i < t.arity; i++) {
		text += (i ? ", " : "") + term(p_term);
	}
	return text + ")";
}

std::string terms(const ops::Term *p_terms, uint32_t p_count) {
	const ops::Term *end = p_terms + p_count;
	std::string text = term(p_terms);
	CHECK(p_terms == end);
	return text;
}

std::string pre(const ops::Pre &p_pre) {
	return " pre " + terms(p_pre.terms, p_pre.term_count) + " else " + ops::FAULTS[p_pre.fault].name;
}

std::string text(const ops::Operator &p_op) {
	return p_op.symbol + "("s + list(p_op.operands, p_op.operand_count) + ") -> " + p_op.result + " = " + (p_op.terms ? terms(p_op.terms, p_op.term_count) : "short-circuit");
}

std::string text(const ops::Prim &p_prim) {
	return p_prim.name + "("s + list(p_prim.args, p_prim.arg_count) + ") -> " + p_prim.result + (p_prim.pre ? pre(*p_prim.pre) : "") + (p_prim.is_check ? " check" : "");
}

std::string text(const ops::Storage &p_storage) {
	return p_storage.name + "("s + list(p_storage.locators, p_storage.locator_count) + ") : " + p_storage.content + (p_storage.writable ? " rw" : " r") + (p_storage.shared ? " shared" : " private") + (p_storage.pre ? pre(*p_storage.pre) : "") + (p_storage.empty_fault >= 0 ? " empty "s + ops::FAULTS[p_storage.empty_fault].name : "");
}

std::string text(const ops::Request &p_request) {
	std::string text = p_request.name + "("s + list(p_request.args, p_request.arg_count) + (p_request.yields ? ") yields" : ") noyield");
	text += indices("borrow", p_request.borrows, p_request.borrow_count) + indices("take", p_request.takes, p_request.take_count);
	text += p_request.releases ? " releases" : "";
	for (uint32_t i = 0; i < p_request.pre_count; i++) {
		text += pre(p_request.pres[i]);
	}
	for (uint32_t i = 0; i < p_request.reply_count; i++) {
		const ops::Reply &reply = p_request.replies[i];
		text += (i ? " | " : " -> ") + (reply.tag + "("s) + list(reply.payload, reply.payload_count) + ")";
		constexpr const char *KINDS[] = { "", " fault", " stop" }; // By Reply::Kind.
		text += KINDS[size_t(reply.kind)];
	}
	return text;
}

uint64_t eval(const ops::Prim &p_prim, uint64_t p_arg) {
	return p_prim.eval(&p_arg);
}

} // namespace

TEST_CASE("each primitive compiled into the build gives on boundary values what Lean gave") {
	for (size_t i = 0; i < ops::PRIMS_COUNT; i++) {
		const ops::Prim &prim = ops::PRIMS[i];
		size_t count = 0;
		for (const Vector &v : VECTORS) {
			if (v.prim != std::string_view(prim.name)) {
				continue;
			}
			count++;
			INFO(std::string(prim.name), "(", int64_t(v.args[0]), ", ", int64_t(v.args[1]), ", ", int64_t(v.args[2]), ")");
			const uint64_t got = prim.eval(v.args);
			// Which bits a NaN has after an operation is the processor's choice.
			const bool nan = prim.result == "float"sv && std::isnan(ops::float_of(got)) && std::isnan(ops::float_of(v.result));
			CHECK((nan || int64_t(got) == int64_t(v.result)));
		}
		INFO(std::string(prim.name));
		CHECK(count > 0);
	}
	for (const Vector &v : VECTORS) {
		CHECK(ops::find_prim(v.prim));
	}
}

TEST_CASE("acc += i / 2 divides after checking the divisor, which a literal decides, and adds without a holding") {
	const ops::Operator *divide = ops::find_operator("/", { "int", "int" });
	const ops::Operator *add = ops::find_operator("+", { "int", "int" });
	const ops::Prim *divisor_ok = ops::find_prim("divisorOk");
	const ops::Request *fail = ops::find_request("rt.fail[K]");
	REQUIRE((divide && add && divisor_ok && fail));
	CHECK(text(*divide) == "/(int, int) -> int = divInt(#0, #1)");
	CHECK(text(ops::PRIMS[divide->terms[0].index]) == "divInt(int, int) -> int pre divisorOk(#1) else IntDivByZero");
	CHECK(text(*add) == "+(int, int) -> int = addInt(#0, #1)");
	CHECK(text(*divisor_ok) == "divisorOk(int) -> bool check");
	// The lowering evaluates divisorOk(2) with the table's meaning and drops the
	// check; the checker reaches the same value.
	CHECK(eval(*divisor_ok, 2) == 1);
	CHECK(eval(*divisor_ok, 0) == 0);
	CHECK(text(*fail) == "rt.fail[K](Site) noyield -> failed(Fault) fault");
	CHECK_FALSE(ops::find_holding("int"));
}

TEST_CASE("count += acc checks the binding, reads a slot that may be Empty, and writes it back") {
	const ops::Storage *member = ops::find_storage("member[C.s]");
	const ops::Storage *live = ops::find_storage("rt.binding_live[C]");
	const ops::Operator *add = ops::find_operator("+", { "int", "int" });
	REQUIRE((member && live && add));
	CHECK(text(*member) == "member[C.s](C) : T rw shared pre @rt.binding_live[C](#0) else BindingTerminated empty SlotEmpty");
	CHECK(text(*live) == "rt.binding_live[C](C) : bool r shared empty BindingTerminated");
	CHECK(text(*add) == "+(int, int) -> int = addInt(#0, #1)");
	// An int slot owns no holding: no retain before the swap, no release after.
	CHECK_FALSE(ops::find_holding("int"));
	CHECK(ops::find_fault("BindingTerminated"));
	CHECK(ops::find_fault("SlotEmpty"));
}

TEST_CASE("await get_tree().process_frame calls the engine, which yields, then waits on the signal") {
	const ops::Storage *alive = ops::find_storage("rt.object_alive");
	const ops::Storage *plan = ops::find_storage("rt.task_plan");
	const ops::Request *wait = ops::find_request("task.wait_signal[S]");
	REQUIRE((alive && plan && wait));
	// The receiver is checked alive and borrowed; get_tree has returns-non-null
	// (binding_metadata.txt), so a null is the fault reply; SceneTree is no
	// RefCounted, so the result comes without a holding.
	CHECK(ops::engine_sigma_line("Node.get_tree", { { "Node", true } }, ops::EngineType{ "SceneTree", true }, ops::EngineReply::NON_NULL) == "request engine.call.Node.get_tree(Node) borrow [0] yields pre @rt.object_alive(#0) else ObjectFreed { ok(SceneTree) null(Fault) fault }");
	CHECK(text(*alive) == "rt.object_alive(Object) : bool r shared");
	CHECK_FALSE(ops::find_holding("SceneTree"));
	// After each request that yields, a task reads its plan (§8.2.3 第 5 条);
	// an Empty slot is no plan (§5.1.1).
	CHECK(text(*plan) == "rt.task_plan(Task) : Reason r shared");
	CHECK(text(*wait) == "task.wait_signal[S](Object) yields borrow 0 pre @rt.object_alive(#0) else SignalSourceGone -> waiting(Ticket[P]) | failed(Fault) fault");
}

namespace {

std::string read_file(const std::string &p_path) {
	std::ifstream in(p_path, std::ios::binary);
	std::stringstream text;
	text << in.rdbuf();
	return text.str();
}

} // namespace

// tests/compiler/ops/sigma.expected lists each template, which the runtime
// compares a product's Σ lines with; a change to the table or the rule shows
// there.
TEST_CASE("each row prints its Σ line by one rule") {
	std::string listed;
	for (size_t i = 0; i < ops::SIGMA_ROWS_COUNT; i++) {
		const ops::SigmaRow &row = ops::SIGMA_ROWS[i];
		listed += ops::sigma_template(row) + "\n";
		listed += row.variables[0] ? "  variables " + std::string(row.variables) + "\n" : "";
		for (uint32_t k = 0; k < row.need_count; k++) {
			const ops::SigmaNeed &need = row.needs[k];
			const ops::SigmaRow &needed = ops::SIGMA_ROWS[need.row];
			listed += "  needs " + ops::sigma_name(needed, need.argument) + (need.type_count ? " with " + std::string(needed.variables) + " = " + list(need.types, need.type_count) : "") + "\n";
		}
	}
	listed += "request " + std::string(ops::ENGINE_CALL.name) + ".Class.method(...): each object argument " + ops::ENGINE_CALL.object_pre_text + "\n";
	for (uint32_t k = 0; k < ops::ENGINE_CALL.need_count; k++) {
		const ops::SigmaNeed &need = ops::ENGINE_CALL.needs[k];
		listed += "  needs " + ops::sigma_name(ops::SIGMA_ROWS[need.row], need.argument) + "\n";
	}
	CHECK(listed == read_file("tests/compiler/ops/sigma.expected"));
}

TEST_CASE("the first step's Σ lines print as Lean prints them, and each printed name gives back its row") {
	const auto line = [](ops::SigmaRow::Table p_table, uint32_t p_row, std::string_view p_argument, std::vector<std::string> p_types) {
		return ops::sigma_line(ops::sigma_row(p_table, p_row), p_argument, p_types);
	};
	const uint32_t member = uint32_t(ops::find_storage("member[C.s]") - ops::STORAGES);
	const uint32_t start = uint32_t(ops::find_request("task.start[E]") - ops::REQUESTS);
	const uint32_t wait = uint32_t(ops::find_request("task.wait_signal[S]") - ops::REQUESTS);
	const uint32_t fail = uint32_t(ops::find_request("rt.fail[K]") - ops::REQUESTS);
	// As lean/CoreK/Text.lean prints them (tests/core-e/counter.e of the Lean
	// branch at a1bfe0f3).
	CHECK(line(ops::SigmaRow::Table::STORAGE, member, "script.Counter.count", { "script.Counter", "int" }) == "storage member.script.Counter.count(script.Counter): int shared pre @rt.binding_live.script.Counter(#0) else BindingTerminated empty SlotEmpty");
	CHECK(line(ops::SigmaRow::Table::REQUEST, start, "script.Counter.tick", { "script.Counter", "()" }) == "request task.start.script.Counter.tick(Ctx, script.Counter) borrow [1] yields { started(Task[()]) failed(Fault) fault }");
	CHECK(line(ops::SigmaRow::Table::REQUEST, wait, "SceneTree.process_frame", { "()" }) == "request task.wait_signal.SceneTree.process_frame(Object) borrow [0] yields pre @rt.object_alive(#0) else SignalSourceGone { waiting(Ticket[()]) failed(Fault) fault }");
	CHECK(line(ops::SigmaRow::Table::REQUEST, fail, "SlotEmpty", {}) == "request rt.fail.SlotEmpty(Site) fails SlotEmpty { failed(Fault) fault }");
	CHECK(ops::engine_sigma_line("Node.get_parent", { { "Node", true } }, ops::EngineType{ "Node", true }, ops::EngineReply::ORDINARY) == "request engine.call.Node.get_parent(Node) borrow [0] yields pre @rt.object_alive(#0) else ObjectFreed { ok(Node?) }");
	CHECK(ops::engine_sigma_line("Node.queue_free", { { "Node", true } }, std::nullopt, ops::EngineReply::ORDINARY) == "request engine.call.Node.queue_free(Node) borrow [0] yields pre @rt.object_alive(#0) else ObjectFreed { ok() }");
	CHECK(ops::engine_sigma_line("Node.set_process", { { "Node", true }, { "bool", false } }, std::nullopt, ops::EngineReply::ORDINARY) == "request engine.call.Node.set_process(Node, bool) borrow [0] yields pre @rt.object_alive(#0) else ObjectFreed { ok() }");

	const struct {
		const char *name;
		const char *base;
		const char *argument;
	} NAMES[] = {
		{ "member.script.Counter.count", "member", "script.Counter.count" },
		{ "rt.binding_live.script.Counter", "rt.binding_live", "script.Counter" },
		{ "rt.fail.SlotEmpty", "rt.fail", "SlotEmpty" },
		{ "task.start.script.Counter.tick", "task.start", "script.Counter.tick" },
		{ "task.wait_signal.SceneTree.process_frame", "task.wait_signal", "SceneTree.process_frame" },
		{ "task.detach", "task.detach", "" },
		{ "engine.call.Node.get_tree", nullptr, "Node.get_tree" },
	};
	for (const auto &n : NAMES) {
		INFO(n.name);
		const std::optional<ops::SigmaName> found = ops::find_sigma_name(n.name);
		REQUIRE(found);
		CHECK(found->argument == n.argument);
		CHECK((found->row ? std::string_view(found->row->base) : std::string_view()) == (n.base ? std::string_view(n.base) : std::string_view()));
		if (found->row) {
			CHECK(ops::sigma_name(*found->row, found->argument) == n.name);
		}
	}
	CHECK_FALSE(ops::find_sigma_name("rt.fail"));
	CHECK_FALSE(ops::find_sigma_name("task.start"));
	CHECK_FALSE(ops::find_sigma_name("rt.depth.x"));
}
