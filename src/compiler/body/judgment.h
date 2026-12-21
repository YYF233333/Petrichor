#pragma once

// Static judgments of a function body (spec §8.1.3) and the typing groups
// that make them (pipeline memo §5.1).
//
// The five states each have a type. Pending exists only while a group is
// solved: only a Round makes one, only GroupSolver makes a Round, and nothing
// that leaves the solver (Committed, the side tables, Core-E) can hold it,
// and nothing turns it into a type, Variant or the error type included. Refuted carries the
// proof that its error was reported. Known absent is an ordinary answer: a
// Reading whose type is the bare one (spec §8.1.3 item 2's Callable).
//
// A group is solved in rounds (Round). A round's readings and diagnostics are
// its own and are dropped whole unless the solver commits that round, once
// (principle 3.34). So are the Core-E fragments it builds: a fragment is made
// in a round and placed by the assembly after the commit, in evaluation
// order, which may differ from the order typing needed (pipeline memo §5.1).
// A dropped round's nodes are rewound where they are the last built, and
// otherwise unreachable, so Builder::finish drops them. Committed readings
// are another type than a round's, and the side tables take only them
// (facts.h).

#include "compiler/base/decl_id.h"
#include "compiler/base/diagnostic.h"
#include "compiler/body/core_e.h"
#include "compiler/syntax/cst.h"
#include "compiler/types/type.h"

#include <cstdint>
#include <functional>
#include <optional>
#include <variant>
#include <vector>

namespace petrichor::compiler::body {

template <typename T>
struct Settled {
	T value;
};

struct Unreachable {};

struct Refuted {
	base::ErrorReported proof;
};

class Round;

// An answer that waits for another answer of the same group, or for the
// group's hypothesis (a loop head's, spec §3.7.2).
class Pending {
public:
	struct Wait {
		enum class Kind : uint8_t {
			Node, // `node`'s reading
			Hypothesis, // the head hypothesis of the group
		};
		Kind kind = Kind::Node;
		uint32_t node = 0; // local index in the body
	};
	const Wait &wait() const { return wait_; }

private:
	friend class Round;
	explicit Pending(Wait p_wait) :
			wait_(p_wait) {}
	Wait wait_;
};

// An answer inside a round, and an answer after its group was committed.
template <typename T>
using Judgment = std::variant<Settled<T>, Unreachable, Refuted, Pending>;
template <typename T>
using Final = std::variant<Settled<T>, Unreachable, Refuted>;

// What a node selects: the one target of name lookup, overload resolution
// and operator choice (spec §8.2.1 item 1), as Core-E needs it.
struct Selection {
	enum class Kind : uint8_t {
		None, // literals, and nodes that select nothing
		Local, // `local`: the local's declaring node (a VarDecl, a Param)
		Member, // `decl`: a member variable or constant
		Method, // `decl`: a script function, called direct(f) or started as a task
		EngineMethod, // `row`: its request row in ops::REQUESTS
		EngineSignal, // `engine_class`, `engine_name`
		ScriptSignal, // `decl`
		Operator, // `row`: a row of ops::OPERATORS
		TaskMethod, // `row`: the request a Task method is (ops.txt has no rows yet)
		Class, // `cls`: a class name in a value or type position
	};
	Kind kind = Kind::None;
	base::DeclId decl;
	uint32_t row = core_e::NONE;
	uint32_t local = core_e::NONE;
	base::NameId engine_class;
	base::NameId engine_name;
	types::ClassRef cls;
};

// An implicit assignment conversion where a value meets its target (spec
// §3.1.1), recorded where it happens: migration reads these.
struct Conversion {
	enum class Kind : uint8_t {
		None, // the same type
		Upcast, // item 1: S ⊑ T, the value kept
		Widen, // item 2: int → float and the like
		WrapOption, // item 3: m - n outer Some
		Result, // item 4: per arm
		ToVariant, // item 5
	};
	Kind kind = Kind::None;
	std::optional<types::TypeId> from;
	std::optional<types::TypeId> to;
};

// The static reading of one node: its type where it is read (narrowed views
// included, spec §3.7.1), what it selects, and the conversion its value
// takes to its target.
struct Reading {
	types::TypeId type;
	Selection selection;
	Conversion conversion;
};

// The kinds of typing group (pipeline memo §5.1 table).
enum class GroupKind : uint8_t {
	Target, // a target and the sources it types: §3.2.1
	Common, // sources without a target: §3.2.3
	Call, // candidates and arguments; bind's call lengths: §3.3
	GenericCall, // type arguments and arguments, in rounds: §3.5.4
	LambdaResult, // a lambda's returns and `?` exits: §3.2.2
	Condition, // a condition and the reads its edges narrow: §3.7.1
	LoopHead, // a loop head's hypothesis and the loop body: §3.7.2
};

// The flow facts typing reads at a point of the body (spec §3.7.1): whether
// it is reached, and per local its Core-E name there and its readable view.
// Definite assignment is not here: it changes no reading, so it is the path
// rules' alone (pipeline memo §5.1).
struct Flow {
	struct Local {
		core_e::Var current;
		types::TypeId declared;
		types::TypeId view;
	};
	bool reachable = true;
	std::vector<Local> locals; // by the local's number in the body
};

// One trial of a group. What it makes is its own: readings, diagnostics in
// its own sink, and the Core-E it builds after its mark. Dropped whole unless
// committed.
class Round {
public:
	Round(const Round &) = delete;
	Round &operator=(const Round &) = delete;

	// The flow facts the round starts from: the group's entry facts, or for a
	// loop head the round's hypothesis.
	const Flow &flow() const { return flow_; }
	void read(uint32_t p_local, Judgment<Reading> p_judgment);
	// The only way to make a Pending: within a round, while its group is
	// solved.
	Pending waiting_for(Pending::Wait p_wait) const { return Pending(p_wait); }
	base::DiagnosticSink &diagnostics() { return diagnostics_; }
	core_e::Builder &code() { return *code_; }
	// The fragment the assembly places for the group, if it builds one.
	void produce(core_e::NodeId p_fragment) { fragment_ = p_fragment; }
	// The flow facts after the group, when they differ from those it started
	// from.
	void leave(Flow p_flow) { out_ = std::move(p_flow); }
	// A loop head group: the flow facts where control goes back to the head.
	void back_edge(const Flow &p_flow) { back_edges_.push_back(p_flow); }
	const std::vector<std::pair<uint32_t, Judgment<Reading>>> &readings() const { return readings_; }

private:
	friend class GroupSolver;
	Round(core_e::Builder &p_code, Flow p_flow);
	core_e::Builder *code_;
	core_e::Builder::Mark mark_;
	Flow flow_;
	std::optional<Flow> out_;
	std::vector<Flow> back_edges_;
	base::DiagnosticSink diagnostics_;
	std::vector<std::pair<uint32_t, Judgment<Reading>>> readings_;
	std::optional<core_e::NodeId> fragment_;
};

// The readings of a committed group: one final answer per node, and the
// diagnostics of the round committed. Only GroupSolver makes one.
class Committed {
public:
	const std::vector<std::pair<uint32_t, Final<Reading>>> &readings() const { return readings_; }
	const std::vector<base::Diagnostic> &diagnostics() const { return diagnostics_; }
	// The flow facts after the group (Round::leave), else those it started
	// from.
	const Flow &flow() const { return flow_; }
	const std::optional<core_e::NodeId> &fragment() const { return fragment_; }

private:
	friend class GroupSolver;
	Committed() = default;
	std::vector<std::pair<uint32_t, Final<Reading>>> readings_;
	std::vector<base::Diagnostic> diagnostics_;
	Flow flow_;
	std::optional<core_e::NodeId> fragment_;
};

// Solves the groups of one body. Each driver runs rounds and commits one:
// - single: one round; what is still pending after it is a reported error.
// - fix: rounds from the entry facts until the hypothesis is fixed or
//   oscillates (§3.7.2 第 2 项), then the final check of §3.7.2 第 3 项 in
//   one more round, which is the one committed.
// A group solved inside a round of another (the statements of a loop body
// inside its head's group) commits into that round: its readings and
// diagnostics are dropped with that round and committed with it.
class GroupSolver {
public:
	// `p_place` gives where a local node is, for the error of a reading
	// still pending when its group ends.
	GroupSolver(core_e::Builder &p_code, std::function<base::Location(uint32_t)> p_place);

	using RoundFn = std::function<void(Round &)>;
	Committed single(GroupKind p_kind, const Flow &p_flow, const RoundFn &p_round);
	// The hypothesis is the flow at the loop head (Round::flow()): a local
	// whose `current` is invalid there is carried around the loop, and the
	// round gives it a parameter of the head. A local is carried from the
	// round on whose back edges it differs from the hypothesis.
	Committed fix(const Flow &p_entry, const RoundFn &p_round);

	// Whether a round is open: a group solved now commits into it.
	bool nested() const { return !open_.empty(); }

private:
	Committed commit(Round &p_round);

	core_e::Builder *code_;
	std::function<base::Location(uint32_t)> place_;
	std::vector<Round *> open_;
};

} // namespace petrichor::compiler::body
