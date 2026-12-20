#pragma once

#include <cstddef>
#include <cstdint>
#include <initializer_list>
#include <string_view>

namespace petrichor::ops {

// The operation table (spec §8.2.2 Σ③④⑤) that typing, the lowering and the
// executor read: how each operation is typed, what it needs before it runs,
// what it reports when that fails, and what it expands to. Generated at build
// time (ops_gen.py) from src/ops/ops.txt, which explains each kind of row, the
// rows of Σ④ in lean/Ops/Table.lean and the extension API. Types are text as
// ops.txt writes them: "int", "Task[R]", "SceneTree?"…

struct Fault {
	const char *name;
	const char *spec; // Where the spec has the error.
};

// A term in prefix order: an operand of the row, or a primitive or a load of a
// storage family applied to the `arity` terms that follow it.
struct Term {
	enum class Kind : uint8_t {
		OPERAND,
		PRIM,
		LOAD,
	};
	Kind kind;
	uint32_t index; // The operand's position, or a row of PRIMS or STORAGES.
	uint32_t arity;
};

// A bool that the lowering checks before an action, and the fault it reports
// where the bool is false.
struct Pre {
	const Term *terms;
	uint32_t term_count;
	uint32_t fault; // A row of FAULTS.
};

// A scalar primitive (Σ④).
struct Prim {
	const char *name;
	const char *const *args;
	uint32_t arg_count;
	const char *result;
	const Pre *pre;
	// Decides a precondition; lean/Ops/Table.lean proves which.
	bool is_check;
	// The meaning, compiled from lean/Ops/Prims.lean. An int is passed as its
	// two's complement bits, a bool as 0 or 1.
	uint64_t (*eval)(const uint64_t *p_args);
};

// A source operator on its operand types (spec §3.5.1).
struct Operator {
	const char *symbol; // "+", "unary-", "not"…
	const char *const *operands;
	uint32_t operand_count;
	const char *result;
	// What Core-E's op computes from the operands; none for `and` and `or`,
	// which the lowering expands into a case.
	const Term *terms;
	uint32_t term_count;
};

// A storage family (Σ③).
struct Storage {
	const char *name;
	const char *const *locators;
	uint32_t locator_count;
	const char *content;
	bool writable;
	bool shared;
	const Pre *pre;
	int32_t empty_fault; // A row of FAULTS for a read that finds Empty, or -1.
};

// The holding that a value of a type carries, and the requests that take and
// release one (rows of REQUESTS).
struct Holding {
	const char *type;
	int32_t retain; // Or -1.
	uint32_t release;
};

struct Reply {
	enum class Kind : uint8_t {
		NORMAL,
		FAULT,
		STOP,
	};
	const char *tag;
	const char *const *payload;
	uint32_t payload_count;
	const uint32_t *gives; // The payload that comes with a new holding.
	uint32_t give_count;
	Kind kind;
	int32_t null_fault; // A row of FAULTS for a null result, or -1.
};

// A request to the runtime or the engine (Σ⑤).
struct Request {
	const char *name; // "rt.fail[K]", "engine.call[Node.get_tree]"…
	const char *const *args;
	uint32_t arg_count;
	bool yields; // May run code that the language does not control.
	bool releases; // Releases the holding of the argument it takes.
	const uint32_t *borrows;
	uint32_t borrow_count;
	const uint32_t *takes;
	uint32_t take_count;
	const Pre *pres;
	uint32_t pre_count;
	const Reply *replies;
	uint32_t reply_count;
};

// A call key of Core-E (spec §8.2.1), and what a call checks before it enters.
struct Call {
	const char *key;
	const Pre *pre;
};

// An operation of the language that is no request (spec §8.2.3 第 5 条).
struct Whole {
	const char *name;
	const char *spec;
};

extern const Fault FAULTS[];
extern const size_t FAULTS_COUNT;
extern const Prim PRIMS[];
extern const size_t PRIMS_COUNT;
extern const Operator OPERATORS[];
extern const size_t OPERATORS_COUNT;
extern const Storage STORAGES[];
extern const size_t STORAGES_COUNT;
extern const Holding HOLDINGS[];
extern const size_t HOLDINGS_COUNT;
extern const Request REQUESTS[];
extern const size_t REQUESTS_COUNT;
extern const Call CALLS[];
extern const size_t CALLS_COUNT;
extern const Whole WHOLES[];
extern const size_t WHOLES_COUNT;

// Each finds a row by name; null if there is none. A type without a holding
// has no row.
const Fault *find_fault(std::string_view p_name);
const Prim *find_prim(std::string_view p_name);
const Operator *find_operator(std::string_view p_symbol, std::initializer_list<std::string_view> p_operands);
const Storage *find_storage(std::string_view p_name);
const Holding *find_holding(std::string_view p_type);
const Request *find_request(std::string_view p_name);
const Call *find_call(std::string_view p_key);
const Whole *find_whole(std::string_view p_name);

} // namespace petrichor::ops
