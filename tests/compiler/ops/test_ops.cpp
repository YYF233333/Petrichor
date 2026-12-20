#include "doctest.h"
#include "ops/ops.h"

#include <cstdint>
#include <string>
#include <string_view>

// The operation table (ops/ops.h): the primitives compiled from Lean, and
// what the lowering of three constructs of the 0.4 step-1 subset finds in it.

namespace {

namespace ops = petrichor::ops;
using namespace std::string_literals;

struct Vector {
	const char *prim;
	uint64_t args[2];
	uint64_t result;
};

// Each row of lean/Ops/Table.lean on boundary values, with the results that
// Lean's compiled definitions gave and the kernel confirmed (lean/Ops/Gen.lean).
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
		text += indices("give", reply.gives, reply.give_count);
		constexpr const char *KINDS[] = { "", " fault", " stop" }; // By Reply::Kind.
		text += KINDS[size_t(reply.kind)];
		text += reply.null_fault >= 0 ? " null "s + ops::FAULTS[reply.null_fault].name : "";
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
			INFO(std::string(prim.name), "(", int64_t(v.args[0]), ", ", int64_t(v.args[1]), ")");
			CHECK(int64_t(prim.eval(v.args)) == int64_t(v.result));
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
	const ops::Storage *live = ops::find_storage("rt.binding_live");
	const ops::Operator *add = ops::find_operator("+", { "int", "int" });
	REQUIRE((member && live && add));
	CHECK(text(*member) == "member[C.s](C) : T rw shared pre @rt.binding_live(#0) else BindingTerminated empty SlotEmpty");
	CHECK(text(*live) == "rt.binding_live(C) : bool r shared");
	CHECK(text(*add) == "+(int, int) -> int = addInt(#0, #1)");
	// An int slot owns no holding: no retain before the swap, no release after.
	CHECK_FALSE(ops::find_holding("int"));
	CHECK(ops::find_fault("BindingTerminated"));
	CHECK(ops::find_fault("SlotEmpty"));
}

TEST_CASE("await get_tree().process_frame calls the engine, which yields, then waits on the signal") {
	const ops::Request *get_tree = ops::find_request("engine.call[Node.get_tree]");
	const ops::Storage *alive = ops::find_storage("rt.object_alive");
	const ops::Storage *plan = ops::find_storage("rt.task_plan");
	const ops::Request *wait = ops::find_request("task.wait_signal[S]");
	REQUIRE((get_tree && alive && plan && wait));
	// The receiver is checked alive and borrowed; get_tree has returns-non-null
	// (binding_metadata.txt), so a null is NullFromEngine; SceneTree is no
	// RefCounted, so the result comes without a holding.
	CHECK(text(*get_tree) == "engine.call[Node.get_tree](Node) yields borrow 0 pre @rt.object_alive(#0) else ObjectFreed -> ok(SceneTree?) null NullFromEngine");
	CHECK(text(*alive) == "rt.object_alive(Object) : bool r shared");
	CHECK_FALSE(ops::find_holding("SceneTree"));
	// After each request that yields, a task reads its plan (§8.2.3 第 5 条).
	CHECK(text(*plan) == "rt.task_plan(Task) : Empty+Reason r shared");
	CHECK(text(*wait) == "task.wait_signal[S](Object) yields borrow 0 pre @rt.object_alive(#0) else SignalSourceGone -> waiting(Ticket[P]) | failed(Fault) fault");
}
