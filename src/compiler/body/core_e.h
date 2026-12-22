#pragma once

// Core-E (spec §8.2.1) as the function body check builds it and the lowering
// reads it. The lowering is Lean's (lean/CoreE/Lower.lean); what crosses is
// Core-E text that lean/CoreE/Text.lean reads, printed by print() below in the
// layout Lean's own printer writes, so that Lean prints it back byte for
// byte. That round trip, which the Lean suite runs on every file of
// tests/core-e, the clean programs of the body tests (body-*.e) among them,
// keeps this representation and Lean's in step: when Lean's Core-E changes,
// it fails until the form, the op or the Σ line that changed is changed here
// too.
//
// What changes most is kept apart from what the grammar fixes:
// - the forms of the grammar are PETRICHOR_CORE_E_FORMS;
// - the spelling of selected_op is OpKind, one value each;
// - Σ is not stored here. An entry records which rows of the operation table
//   (ops/ops.h) it uses and with what static arguments (RowUse); the printer
//   writes each as a Σ line. A new attribute of a Σ line in Lean's text is a
//   change of the printer alone.
//
// An entry's nodes are kept in post-order in flat arrays: a node's children
// come before it and are named by index. Nothing here is a pointer, a trial
// is undone by truncating the arrays (Builder::rewind), and a reader walks
// any depth of nesting without recursion. A post-order buffer of these arrays
// is the binary hand-over to Lean that the exec-design report (decision 3)
// plans for later.

#include "compiler/base/decl_id.h"
#include "compiler/base/diagnostic.h"
#include "compiler/types/type.h"

#include <cstdint>
#include <optional>
#include <string>
#include <variant>
#include <vector>

namespace petrichor::compiler::body::core_e {

inline constexpr uint32_t NONE = 0xFFFFFFFFu;

// The forms of spec §8.2.1's `expr`, and Hole, which only the recovery
// representation holds (RecoveredEntry). The second column is the keyword
// the form's text starts with; Atom and Hole have none.
#define PETRICHOR_CORE_E_FORMS(F) \
	F(Atom, "") \
	F(Values, "values") \
	F(Let, "let") \
	F(Seq, "seq") \
	F(Scope, "scope") \
	F(Op, "op") \
	F(Await, "await") \
	F(Case, "case") \
	F(Join, "join") \
	F(Jump, "jump") \
	F(Return, "return") \
	F(Fail, "fail") \
	F(Replace, "replace") \
	F(Hole, "")

#define PETRICHOR_CORE_E_FORM_ENUM(m_name, m_keyword) m_name,
enum class Form : uint8_t {
	PETRICHOR_CORE_E_FORMS(PETRICHOR_CORE_E_FORM_ENUM)
};
#undef PETRICHOR_CORE_E_FORM_ENUM

const char *form_keyword(Form p_form);

using NodeId = uint32_t;

// A variable of one entry. Printed as its source name and an ordinal,
// `acc_3`, parameters included, or `t_7` for a value no source name names:
// no printed name is then a keyword of the text or a place's `ℓ`. Only the parameters the compiler gives an entry, ctx
// and self, print as their names alone, which no other name then prints as.
struct Var {
	uint32_t index = NONE;
};

// A label of a `join` definition of one entry.
struct Label {
	uint32_t index = NONE;
};

// What a label or a scope is for, which its printed name says; the printer
// numbers them in the order of the text (spec §8.2.1 item 4: where scopes are).
enum class LabelKind : uint8_t {
	Next, // after an `if`
	Head, // a loop head
	Exit, // after a loop
};
enum class ScopeKind : uint8_t {
	Statement, // a simple statement
	Condition, // a condition
	Block, // a block
};

// A type of Core-E: a language type, or one the core adds (spec §8.2.2's
// internal atoms, Empty+A, tickets, tuples). Interned per entry, so that
// entries are built apart; the program's printer interns them again into
// Σ's one table. Language types stay TypeIds, named by declaration
// identity; how Σ spells them is the printer's.
struct Ty {
	uint32_t index = NONE;

	bool operator==(Ty p_other) const { return index == p_other.index; }
	bool operator!=(Ty p_other) const { return index != p_other.index; }
};

enum class TyKind : uint8_t {
	Language, // `language`
	Fault, // a program error (spec §4.1.3)
	Reason, // a stop reason
	Site, // a source position as a value
	Ctx, // sync(i) | run(t) (spec §8.2.1 item 6)
	EmptyPlus, // Empty+A: `inner`
	Ticket, // Ticket[A]: `inner`
	Tuple, // (A1, ...): `elements`; () is what a void wait gives
	Task, // Task: a task whose result is not named, as rows take one (ops.txt)
	Unowned, // Unowned[C]: `inner`, a class whose values carry a holding; a method's self (spec §8.2.2)
};

struct TyNode {
	TyKind kind = TyKind::Language;
	std::optional<types::TypeId> language;
	Ty inner;
	std::vector<Ty> elements;
};

// A source position (lean/CoreK/Loc.lean): a node of one of the bodies the
// entry is made from (EntryHead::bodies), by its index in that body
// (syntax::local_index), so an edit outside the body leaves the entry's text
// as it was. A none site is the text's `ℓ`, for what no source writes
// (cleanup, synthesized entries).
struct Site {
	uint32_t body = NONE;
	uint32_t node = 0;
	// Of a node that writes several operators, which one, from 0; NONE for the
	// node itself.
	uint32_t oper = NONE;

	static Site none() { return {}; }
	bool is_none() const { return body == NONE; }
};

struct Literal {
	enum class Kind : uint8_t {
		Int,
		Bool,
		Float,
		None,
		Site,
	};
	Kind kind = Kind::Int;
	int64_t int_value = 0;
	bool bool_value = false;
	double float_value = 0.0;
	core_e::Site site;
};

// An entry Core-E names: a function's body, or an entry the class needs that
// no single body is (spec §8.1.2: member initializers, construction, host
// bridges).
struct EntryRef {
	enum class Role : uint8_t {
		Body, // `decl` is the function
		Initializer, // `decl` is the member; gives its initial value
		Create, // `decl` is the class: the zero-argument creation of spec §5.1.2
		HostBridge, // `decl` is the function the host enters in its own sync(i)
	};
	base::DeclId decl;
	Role role = Role::Body;
};

// What stands in the brackets of an operation table row's name, as in
// member[C.s], rt.fail[K], task.start[E] and task.wait_signal[S]. A row that
// is already one name, as engine.call[Node.get_tree], takes None.
struct StaticArg {
	enum class Kind : uint8_t {
		None,
		Member, // `decl`
		Fault, // `index`: a row of ops::FAULTS
		Entry, // `entry`
		EngineSignal, // `engine_class`, `engine_name`
		Class, // `decl`: a script class
	};
	Kind kind = Kind::None;
	base::DeclId decl;
	uint32_t index = NONE;
	EntryRef entry;
	base::NameId engine_class;
	base::NameId engine_name;
};

// The type that stands for a type variable of a row (C, T, R, P as ops.txt
// writes them; ops::TypeForm).
struct Binding {
	char var = 0;
	Ty ty;
};

// The request row of a call to an engine method, made by the rule of
// ops::ENGINE_CALL (ops::engine_sigma_line) from the method as the snapshot
// gives it. The hash is the method's, by which a product links it when
// loaded.
struct EngineRow {
	base::NameId cls; // the class that declares the method
	base::NameId method;
	uint32_t hash = 0;
	std::vector<Ty> params; // the receiver first, unless the method is static
	std::optional<Ty> result; // the object class itself for an object result; none for a void method
	bool non_null = false; // binding_metadata.txt marks the method returns-non-null
};

// One line of Σ: a row of the operation table with its static argument and
// the types of the row's type variables; or an engine method's row.
struct RowUse {
	enum class Table : uint8_t {
		Storage, // ops::STORAGES
		Request, // ops::REQUESTS
		Engine, // `engine`
	};
	Table table = Table::Request;
	uint32_t row = NONE;
	StaticArg arg;
	std::vector<Binding> types;
	EngineRow engine; // Engine
};

// The static choice inside `op[...]` (spec §8.2.1 selected_op), those the
// first step makes.
enum class OpKind : uint8_t {
	Prim, // `ref`: a row of ops::PRIMS
	Load, // `ref`: one of the entry's rows (Code::rows), a storage family
	SwapIn,
	Ask, // `ref`: one of the entry's rows, a request
	Direct, // direct(f): `ref` is one of the entry's callees (Code::callees)
	View, // a value-keeping upcast (spec §3.1.1 第 1 项): `ref` is the target Ty
};

struct Op {
	OpKind kind = OpKind::Prim;
	uint32_t ref = NONE;
};

// A hole of the recovery representation: where an expression's reading was
// refuted, with the proof that its error was reported.
struct Hole {
	base::ErrorReported proof;
	Site site;
};

// One node. What a, b and c hold depends on the form; a list is a first
// index and a count into one of Code's arrays.
//   Atom     a: Var, or a literal index when b is 1
//   Values   a, b: list of nodes (Code::lists)
//   Let      a, b: list of binders; c: the value; `body`: the body
//   Seq      a: first; b: second
//   Scope    a: inner; b: ScopeKind
//   Op       a, b: list of operand nodes; c: index into Code::ops
//   Await    a: the ticket
//   Case     a: the scrutinee; b, c: list of arms
//   Join     a: the first expression; b, c: list of definitions
//   Jump     a: Label; b, c: list of argument nodes
//   Return   a, b: list of value nodes
//   Fail     a: the fault
//   Replace  a: Var; b: the value
//   Hole     a: index into Code::holes
struct Node {
	Form form = Form::Atom;
	uint32_t a = 0;
	uint32_t b = 0;
	uint32_t c = 0;
	NodeId body = NONE;
	uint32_t site = NONE; // Op, Await, Fail: index into Code::sites
};

struct Arm {
	std::string tag; // "true", "false", "Empty", "Full", or a sum's tag
	uint32_t first_binder = 0;
	uint32_t binder_count = 0;
	NodeId body = NONE;
};

// A `join` parameter. One whose type has a holding takes its argument's
// after the holdings the `join` was entered with (spec §8.2.1); `at x` is
// added when the first step needs it.
struct JoinParam {
	Var var;
	Ty ty;
};

struct JoinDef {
	Label label;
	uint32_t first_param = 0;
	uint32_t param_count = 0;
	NodeId body = NONE;
};

// How a variable is printed: its source name (invalid for a temporary),
// whether it prints as that name alone (ctx and self), and its type.
struct VarInfo {
	base::NameId source;
	bool bare = false;
	Ty ty;
};

// The arrays of one entry. Only the Builder writes them.
class Code {
public:
	const std::vector<Node> &nodes() const { return nodes_; }
	const std::vector<NodeId> &lists() const { return lists_; }
	const std::vector<Var> &binders() const { return binders_; }
	const std::vector<Arm> &arms() const { return arms_; }
	const std::vector<JoinDef> &defs() const { return defs_; }
	const std::vector<JoinParam> &params() const { return params_; }
	const std::vector<Literal> &literals() const { return literals_; }
	const std::vector<Op> &ops() const { return ops_; }
	const std::vector<Site> &sites() const { return sites_; }
	const std::vector<VarInfo> &vars() const { return vars_; }
	const std::vector<TyNode> &types() const { return types_; }
	const std::vector<RowUse> &rows() const { return rows_; }
	const std::vector<EntryRef> &callees() const { return callees_; }
	const std::vector<Hole> &holes() const { return holes_; }
	const std::vector<LabelKind> &labels() const { return labels_; }

private:
	friend class Builder;
	std::vector<Node> nodes_;
	std::vector<NodeId> lists_;
	std::vector<Var> binders_;
	std::vector<Arm> arms_;
	std::vector<JoinDef> defs_;
	std::vector<JoinParam> params_;
	std::vector<Literal> literals_;
	std::vector<Op> ops_;
	std::vector<Site> sites_;
	std::vector<VarInfo> vars_;
	std::vector<TyNode> types_;
	std::vector<RowUse> rows_;
	std::vector<EntryRef> callees_;
	std::vector<Hole> holes_;
	std::vector<LabelKind> labels_;
};

// The node children of a node, in the order of the text.
void children_of(const Code &p_code, const Node &p_node, std::vector<NodeId> &r_children);

// What of an entry's contract (spec §8.2.2 ①) its kind decides; the
// signature gives the rest. Every entry takes the execution context as its
// first parameter, a value (spec §8.2.1 item 6), so one body serves the
// contexts its contract accepts.
struct ContractSpec {
	enum class Accepts : uint8_t {
		Both, // entered in its caller's context, sync(i) or run(t)
		Sync, // an independent sync(i): host bridges, creation
		Run, // a task body
	};
	Accepts accepts = Accepts::Both;
	bool final = false; // a task body or an independent sync(i)
	bool counts_layer = true; // δ = 1
	bool may_stop = true; // an independent sync(i) has no stop exit
};

// The head of an entry. `ctx` and the receiver are the first parameters
// (spec §8.2.1 item 6), the source's follow.
struct EntryHead {
	EntryRef ref;
	ContractSpec contract;
	std::vector<Var> params;
	std::vector<Ty> outputs;
	// The bodies its code comes from, which Site::body indexes: a function's
	// body first, then its parameters' default values (spec §8.2.1 item 3).
	std::vector<base::BodyId> bodies;
};

// Proof that an entry has no hole. Only Builder::finish makes one, after it
// found no hole in what the entry's root reaches.
class NoHoles {
public:
	NoHoles(const NoHoles &) = default;
	NoHoles &operator=(const NoHoles &) = default;

private:
	friend class Builder;
	NoHoles() {}
};

// An entry of Core-E: what the lowering takes.
class Entry {
public:
	const EntryHead &head() const { return head_; }
	const Code &code() const { return code_; }
	NodeId root() const { return root_; }

private:
	friend class Builder;
	Entry(EntryHead p_head, Code p_code, NodeId p_root, NoHoles p_proof) :
			head_(std::move(p_head)), code_(std::move(p_code)), root_(p_root), proof_(p_proof) {}
	EntryHead head_;
	Code code_;
	NodeId root_ = NONE;
	NoHoles proof_;
};

// The recovery representation (pipeline memo §5.3): an entry with holes
// where readings were refuted. Path rules and tools read it. Nothing turns
// it into an Entry, so it cannot reach the lowering.
class RecoveredEntry {
public:
	const EntryHead &head() const { return head_; }
	const Code &code() const { return code_; }
	NodeId root() const { return root_; }

private:
	friend class Builder;
	RecoveredEntry(EntryHead p_head, Code p_code, NodeId p_root) :
			head_(std::move(p_head)), code_(std::move(p_code)), root_(p_root) {}
	EntryHead head_;
	Code code_;
	NodeId root_ = NONE;
};

// Makes one entry: the only producer of nodes, and so of the post-order rule
// (each node's children were made before it) and of holes.
class Builder {
public:
	Builder(EntryRef p_ref, ContractSpec p_contract, std::vector<base::BodyId> p_bodies);

	Ty ty(const TyNode &p_node);
	Var param(base::NameId p_source, Ty p_ty);
	// ctx or self: a parameter the compiler gives the entry (VarInfo::bare).
	Var own_param(base::NameId p_name, Ty p_ty);
	void output(Ty p_ty);
	Var new_var(base::NameId p_source, Ty p_ty);
	Label new_label(LabelKind p_kind);
	uint32_t use_row(const RowUse &p_use);
	uint32_t use_callee(const EntryRef &p_callee);

	NodeId atom(Var p_var);
	NodeId atom(const Literal &p_literal);
	NodeId values(const std::vector<NodeId> &p_items);
	NodeId let(const std::vector<Var> &p_binders, NodeId p_value, NodeId p_body);
	NodeId seq(NodeId p_first, NodeId p_second);
	NodeId scope(NodeId p_inner, ScopeKind p_kind);
	NodeId op(Op p_op, const std::vector<NodeId> &p_operands, Site p_site);
	NodeId await_ticket(NodeId p_ticket, Site p_site);
	struct ArmSpec {
		std::string tag;
		std::vector<Var> binders;
		NodeId body = NONE;
	};
	NodeId case_of(NodeId p_scrutinee, const std::vector<ArmSpec> &p_arms);
	struct DefSpec {
		Label label;
		std::vector<JoinParam> params;
		NodeId body = NONE;
	};
	NodeId join(const std::vector<DefSpec> &p_defs, NodeId p_first);
	NodeId jump(Label p_label, const std::vector<NodeId> &p_arguments);
	NodeId return_values(const std::vector<NodeId> &p_values);
	NodeId fail(Site p_site, NodeId p_fault);
	NodeId replace(Var p_var, NodeId p_value);
	NodeId hole(Hole p_hole);

	// A point to return to. A trial (judgment.h Round) builds after a mark
	// and is undone by rewinding to it unless its group commits it.
	struct Mark {
		uint32_t nodes = 0, lists = 0, binders = 0, arms = 0, defs = 0, params = 0, literals = 0;
		uint32_t ops = 0, sites = 0, vars = 0, types = 0, rows = 0, callees = 0, holes = 0;
		uint32_t labels = 0;
	};
	Mark mark() const;
	void rewind(const Mark &p_mark);

	// What is built so far.
	const Code &code() const { return code_; }

	// Ends the entry at `p_root`: an Entry when nothing `p_root` reaches is a
	// hole, else a RecoveredEntry. Nodes `p_root` does not reach are dropped
	// and the rest renumbered in their order.
	std::variant<Entry, RecoveredEntry> finish(NodeId p_root) &&;

private:
	EntryHead head_;
	Code code_;
};

// How the text spells what Core-E names by identity: the type of a class,
// a member's storage family, an entry. Spellings are made from the
// declarations' text (base::decl_text) as identifiers the text reads, unique
// within a program by one rule in every run.
class Spelling {
public:
	virtual ~Spelling() = default;
	virtual std::string class_name(const types::ClassRef &p_class) const = 0;
	virtual std::string member_name(base::DeclId p_member) const = 0;
	virtual std::string entry_name(const EntryRef &p_entry) const = 0;
	// What Σ's type lines need (`type C = class extends B`): the class a class
	// extends, none for Object, and an engine class the rows name ("Object").
	virtual std::optional<types::ClassRef> base(const types::ClassRef &p_class) const = 0;
	virtual std::optional<types::ClassRef> engine_class(std::string_view p_name) const = 0;
};

// The entries of one file, none with a hole: what is handed to the lowering.
// The lowering asks no credential but that (pipeline memo §12); the three a
// product needs are asked where it is written.
class Program {
public:
	explicit Program(std::vector<Entry> p_entries) :
			entries_(std::move(p_entries)) {}
	const std::vector<Entry> &entries() const { return entries_; }

private:
	std::vector<Entry> entries_;
};

// The program as lean/CoreE/Text.lean reads it, in the layout its printer
// writes: Σ's type, storage, request and contract lines, then the entries.
std::string print(const Program &p_program, const types::TypeTable &p_types, const base::ProjectTables &p_tables, const Spelling &p_spelling);

// A recovered entry in the same layout, holes written `hole#n`: for tests and
// tools. Lean does not read it.
std::string dump(const RecoveredEntry &p_entry, const types::TypeTable &p_types, const base::ProjectTables &p_tables, const Spelling &p_spelling);

} // namespace petrichor::compiler::body::core_e
