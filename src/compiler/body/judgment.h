#pragma once

// Static judgments of a function body (spec §8.1.3) and the typing groups
// that make them (pipeline memo §5.1).
//
// The states the first step makes each have a type: Settled, and Refuted,
// which carries the proof that its error was reported. Known absent is an
// ordinary answer: a Reading whose type is the bare one (spec §8.1.3 item 2's
// Callable). Unreachable control is a fact of the flow (Flow::reachable), not
// of a reading. Pending is added with the first group that can wait for
// another answer.
//
// A group is solved in rounds (Round). A round's readings and diagnostics are
// its own and are dropped whole unless the solver commits that round, once
// (principle E2.3). So are the Core-E fragments it builds: a fragment is made
// in a round and placed by the assembly after the commit, in evaluation
// order, which may differ from the order typing needed (pipeline memo §5.1).
// A dropped round's nodes are rewound where they are the last built, and
// otherwise unreachable, so Builder::finish drops them. Only the solver makes
// a Committed, and the side tables take only those (facts.h).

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

struct Refuted {
	base::ErrorReported proof;
};

template <typename T>
using Judgment = std::variant<Settled<T>, Refuted>;

// What a node selects: the one target of name lookup, overload resolution
// and operator choice (spec §8.2.1 item 1), as Core-E needs it.
struct Selection {
	enum class Kind : uint8_t {
		None, // literals, and nodes that select nothing
		Local, // `local`: the declaring VarDecl, as its local index in the body
		Parameter, // `local`: the parameter's position in the function's list
		Member, // `decl`: a member variable or constant
		Method, // `decl`: a script function, called direct(f) or started as a task
		EngineMethod, // `engine_class`, `engine_name`
		EngineSignal, // `engine_class`, `engine_name`
		Operator, // `row`: a row of ops::OPERATORS
		TaskMethod, // `row`: the request of a row of ops::METHODS
	};
	Kind kind = Kind::None;
	base::DeclId decl;
	uint32_t row = core_e::NONE;
	uint32_t local = core_e::NONE;
	base::NameId engine_class;
	base::NameId engine_name;
};

// A node of an entry's bodies: which of them (core_e::EntryHead::bodies: a
// function's body, then its parameters' defaults) and its index within that
// body (syntax::local_index), which survives edits outside it.
struct NodeKey {
	uint32_t body = 0;
	uint32_t local = 0;

	bool operator==(const NodeKey &p_other) const { return body == p_other.body && local == p_other.local; }
	bool operator!=(const NodeKey &p_other) const { return !(*this == p_other); }
	bool operator<(const NodeKey &p_other) const { return body != p_other.body ? body < p_other.body : local < p_other.local; }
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
	// Where whether control gets here rests on code whose error is reported
	// (a condition, a statement not checked yet), that error's proof: what
	// would follow from reaching here, a missing return, is then not known.
	std::optional<base::ErrorReported> doubt;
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
	void read(NodeKey p_node, Judgment<Reading> p_judgment);
	// The conversion the value of node `p_node`, of type `p_from`, takes to
	// its target: set on the node's reading in this round, which keeps its
	// type where it is read and what it selects; a reading of its own if the
	// node has none here.
	void convert(NodeKey p_node, types::TypeId p_from, const Conversion &p_conversion);
	base::DiagnosticSink &diagnostics() { return diagnostics_; }
	core_e::Builder &code() { return *code_; }
	// The fragment the assembly places for the group, if it builds one.
	void produce(core_e::NodeId p_fragment) { fragment_ = p_fragment; }
	// The flow facts after the group, when they differ from those it started
	// from.
	void leave(Flow p_flow) { out_ = std::move(p_flow); }
	// A loop head group: the flow facts where control goes back to the head.
	void back_edge(const Flow &p_flow) { back_edges_.push_back(p_flow); }
	const std::vector<std::pair<NodeKey, Judgment<Reading>>> &readings() const { return readings_; }

private:
	friend class GroupSolver;
	Round(core_e::Builder &p_code, Flow p_flow);
	core_e::Builder *code_;
	core_e::Builder::Mark mark_;
	Flow flow_;
	std::optional<Flow> out_;
	std::vector<Flow> back_edges_;
	base::DiagnosticSink diagnostics_;
	std::vector<std::pair<NodeKey, Judgment<Reading>>> readings_;
	std::optional<core_e::NodeId> fragment_;
};

// The readings of a committed group: one answer per node, and the
// diagnostics of the round committed. Only GroupSolver makes one.
class Committed {
public:
	const std::vector<std::pair<NodeKey, Judgment<Reading>>> &readings() const { return readings_; }
	const std::vector<base::Diagnostic> &diagnostics() const { return diagnostics_; }
	// The flow facts after the group (Round::leave), else those it started
	// from.
	const Flow &flow() const { return flow_; }
	const std::optional<core_e::NodeId> &fragment() const { return fragment_; }

private:
	friend class GroupSolver;
	Committed() = default;
	std::vector<std::pair<NodeKey, Judgment<Reading>>> readings_;
	std::vector<base::Diagnostic> diagnostics_;
	Flow flow_;
	std::optional<core_e::NodeId> fragment_;
};

// Solves the groups of one body. Each driver runs rounds and commits one:
// - single: one round.
// - fix: rounds from the entry facts until the hypothesis is fixed or
//   oscillates (§3.7.2 第 2 项), then the final check of §3.7.2 第 3 项 in
//   one more round, which is the one committed.
// A group solved inside a round of another (the statements of a loop body
// inside its head's group) commits into that round: its readings and
// diagnostics are dropped with that round and committed with it.
class GroupSolver {
public:
	explicit GroupSolver(core_e::Builder &p_code);

	using RoundFn = std::function<void(Round &)>;
	Committed single(const Flow &p_flow, const RoundFn &p_round);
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
	std::vector<Round *> open_;
};

} // namespace petrichor::compiler::body
