#pragma once

#include <cstddef>
#include <cstdint>
#include <cstring>
#include <initializer_list>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

namespace petrichor::ops {

// The operation table (spec §8.2.2 Σ③④⑤) that typing, the lowering and the
// executor read: how each operation is typed, what it needs before it runs,
// what it reports when that fails, and what it expands to, and the Σ line
// each row prints. Generated at build time (ops_gen.py) from src/ops/ops.txt,
// which explains each kind of row, and the rows of Σ④ in lean/Ops/Table.lean.
// Types are text as ops.txt writes them: "int", "Task[R]", "Ticket[P]"…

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
	// two's complement bits, a bool as 0 or 1, a float as its binary64 bits.
	uint64_t (*eval)(const uint64_t *p_args);
	// The row as Core-K writes it: "prim addFloat(float, float) -> float".
	const char *line;
};

inline double float_of(uint64_t p_bits) {
	double value;
	std::memcpy(&value, &p_bits, sizeof(value));
	return value;
}

inline uint64_t bits_of(double p_value) {
	uint64_t bits;
	std::memcpy(&bits, &p_value, sizeof(bits));
	return bits;
}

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
	const char *const *payload; // A payload whose type has a holding comes with a new one.
	uint32_t payload_count;
	Kind kind;
};

// A request to the runtime or the engine (Σ⑤).
struct Request {
	const char *name; // "rt.fail[K]", "task.detach"…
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

struct SigmaNeed;

// How the request of a call to an engine method is made from the method as
// the snapshot gives it (ops.txt engine-call).
struct EngineCall {
	const char *name; // "engine.call": the request is engine.call[Class.method]
	bool yields;
	bool borrow_objects;
	int32_t null_fault; // A row of FAULTS for a null result of a non-null method, or -1.
	// The pre checked for each object argument, as the Σ line prints it, "$#"
	// for the argument's position.
	const char *object_pre_text;
	const SigmaNeed *needs; // What the pre needs.
	uint32_t need_count;
};

// An argument of a method's request: an operand of the call (0 is the
// receiver), or the lexical self of the code the call is written in.
struct MethodArg {
	enum class Kind : uint8_t {
		OPERAND,
		LEXICAL_SELF,
	};
	Kind kind;
	uint32_t index;
};

// A method of a type of the language that a request performs (ops.txt method).
struct Method {
	const char *owner; // "Task"
	const char *name;
	const char *const *params; // The call's arguments, the receiver not included.
	uint32_t param_count;
	const char *result;
	uint32_t request; // A row of REQUESTS.
	const MethodArg *args;
	uint32_t arg_count;
};

// A type of the rows, parsed: its terms in prefix order. A NAME is followed by
// its `arity` type arguments, an OPTION and an EMPTY_PLUS by their one part, a
// TUPLE by its `arity` elements. A VAR is a type variable of the row (C, T, R,
// P). A generic written without arguments has its variables: "Task" is
// Task[R].
struct TypeTerm {
	enum class Kind : uint8_t {
		NAME,
		VAR,
		OPTION,
		EMPTY_PLUS,
		TUPLE,
	};
	Kind kind;
	const char *name; // NAME, VAR
	uint32_t arity;
};

struct TypeForm {
	const char *text; // As the rows write it.
	const TypeTerm *terms;
	uint32_t term_count;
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
extern const Method METHODS[];
extern const size_t METHODS_COUNT;
// Every type text that a row of the tables above writes.
extern const TypeForm TYPE_FORMS[];
extern const size_t TYPE_FORMS_COUNT;
extern const EngineCall ENGINE_CALL;

// Σ's lines (spec §8.2.2) as lean/CoreK/Text.lean prints them, made by one
// rule from the rows above. The compiler prints a program's Σ with them; the
// runtime prints the same lines to compare with a product's when it loads it.
//
// A line is a template: "$@" stands for the text of the row's static argument
// and "$X" for the text of its type variable X. A row with a static argument
// prints its name as `base.argument` (rt.fail[K] of SlotEmpty is
// rt.fail.SlotEmpty, member[C.s] of member count of script.Counter is
// member.script.Counter.count). No printed name is another row's base, `.` and
// more (ops_gen.py checks it), so find_sigma_name gives the row back.

// A line that another line needs: a storage family its pre loads, or
// rt.fail[K] for a fault it raises (ops.txt `fails K`).
struct SigmaNeed {
	uint32_t row; // A row of SIGMA_ROWS.
	// The needed row's static argument, or "", a template like `types`.
	const char *argument;
	// The needed row's type variables in its order, as templates in the
	// variables of the row that needs it.
	const char *const *types;
	uint32_t type_count;
};

struct SigmaRow {
	enum class Table : uint8_t {
		STORAGE,
		REQUEST,
		CALL, // a `call KEY pre ...` line of Core-E
	};
	Table table;
	uint32_t row; // A row of STORAGES, REQUESTS or CALLS.
	const char *base; // The printed name, or the part before the static argument.
	const char *argument; // The static argument as ops.txt writes it ("K", "C.s", "E", "S"), or "".
	const char *variables; // The type variables, one letter each, in the order sigma_line takes their texts.
	// The template of a storage's or a call's line; null for a request's,
	// which request_line() lays out from the parts below, as it lays out an
	// engine method's request (engine_sigma_line).
	const char *line;
	// A request's parts as Σ spells them, templates too: its arguments
	// (Request::arg_count), the fault its `fails` names or "", its pres
	// (Request::pre_count), and its replies' payloads in turn.
	const char *const *args;
	const char *fails;
	const char *const *pres;
	const char *const *payloads;
	const SigmaNeed *needs;
	uint32_t need_count;
	const char *const *classes; // The classes the line names, which Σ declares.
	uint32_t class_count;
};

extern const SigmaRow SIGMA_ROWS[];
extern const size_t SIGMA_ROWS_COUNT;
// The row that raises the fault its static argument names (rt.fail[K]), which
// a primitive's pre needs as well.
extern const uint32_t SIGMA_RAISER;

// The Σ row of a row of STORAGES, REQUESTS or CALLS.
const SigmaRow &sigma_row(SigmaRow::Table p_table, uint32_t p_row);
// The name the row prints with its static argument's text.
std::string sigma_name(const SigmaRow &p_row, std::string_view p_argument);
// Fills a template of the row: "$@" with `p_argument`, "$X" with the text of
// variable X, `p_types` holding one text per letter of p_row.variables.
std::string sigma_fill(const SigmaRow &p_row, std::string_view p_template, std::string_view p_argument, const std::vector<std::string> &p_types);
// The row's line as a template.
std::string sigma_template(const SigmaRow &p_row);
// The row's line.
std::string sigma_line(const SigmaRow &p_row, std::string_view p_argument, const std::vector<std::string> &p_types);

// The parts of a request's Σ line, which request_line() lays out in the one
// layout lean/CoreK/Text.lean prints requests in.
struct RequestLine {
	struct Reply {
		std::string tag;
		std::vector<std::string> payload;
		std::string kind; // "", "fault" or "stop"
	};
	std::string name;
	std::vector<std::string> args;
	std::vector<uint32_t> takes;
	std::vector<uint32_t> borrows;
	bool yields = false;
	bool releases = false;
	std::string fails; // The fault it raises, or "".
	std::vector<std::string> pres; // Each `pre TERM else FAULT`.
	std::vector<Reply> replies;
};
std::string request_line(const RequestLine &p_line);

// The static method returning Error for a registered Class.method (§6.2).
// Both the snapshot and the runtime look up the original name, without try_.
const char *error_getter(std::string_view p_class_dot_method);

// A type in an engine method's Σ line, as Σ spells it, and whether it is an
// object (borrowed and checked alive as an argument, `?` as a result).
struct EngineType {
	std::string text;
	bool object = false;
	bool held = false; // A value carries a holding (spec §8.2.1).
	bool null = false; // An object as an argument that can be missing: a `T?`, which the line does not check.
	std::optional<std::pair<int64_t, int64_t>> range = std::nullopt; // An int as an argument that the engine takes as a narrower one.
};
// The contract under which the script uses the result of a method.
enum class EngineReply { ORDINARY,
	NON_NULL,
	TRIED };

// The Σ line of the request of a call to Class.method (ENGINE_CALL):
// `p_operands` are the receiver, unless the method is static, and its
// arguments; `p_result` is the raw result, absent for a procedure. A program
// may say of each object that it is lent, or of the values that carry a
// holding alone (`p_held_alone`).
std::string engine_sigma_line(std::string_view p_class_dot_method, const std::vector<EngineType> &p_operands, const std::optional<EngineType> &p_result, EngineReply p_reply, bool p_held_alone = false);

// What a printed name of a storage family or request is: its row, none for an
// engine method's request (ENGINE_CALL), and its static argument's text.
struct SigmaName {
	const SigmaRow *row = nullptr;
	std::string_view argument;
	const char *getter = nullptr; // The paired method for engine.try, otherwise null.
};
std::optional<SigmaName> engine_method_name(std::string_view p_name);
std::optional<SigmaName> find_sigma_name(std::string_view p_name);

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
const Method *find_method(std::string_view p_owner, std::string_view p_name);
const TypeForm *find_type_form(std::string_view p_text);

} // namespace petrichor::ops
