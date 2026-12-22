#include "compiler/body/check.h"

#include "ops/ops.h"

#include <algorithm>
#include <functional>
#include <tuple>

namespace petrichor::compiler::body {

namespace {

using core_e::NodeId;
namespace k = core_e;
using syntax::NodeIndex;
using syntax::NodeKind;

// How messages name a class of this language: by its file (types.h).
class FileNames final : public types::ClassNames {
public:
	explicit FileNames(const base::ProjectTables &p_tables) :
			tables_(p_tables) {}
	std::string file_class(base::FileId p_file) const override { return std::string(tables_.paths.text(p_file)); }

private:
	const base::ProjectTables &tables_;
};

// For each token of a file, how many syntax tokens come before it: positions
// count syntax tokens from a body's first (outline.h BodyRef).
std::vector<uint32_t> syntax_before(const syntax::TokenArray &p_tokens) {
	std::vector<uint32_t> before(size_t(p_tokens.size()) + 1);
	uint32_t count = 0;
	for (syntax::TokenIndex token = 0; token < p_tokens.size(); token++) {
		before[token] = count;
		count += syntax::is_trivia(p_tokens.kind(token)) ? 0 : 1;
	}
	before[p_tokens.size()] = count;
	return before;
}

// A value an expression gives: its Core-E and its type, void for none and
// the error type once refuted. `unit`: the Core-E gives one value of type ()
// though the type is void, as a wait for a signal without arguments does.
// `constant`: for a constant expression (spec §3.6.3 第 1 项: literals,
// operators, short-circuits, of the first step's types), its value, in bits
// as ops::Prim::eval takes them; none where evaluating it would fail.
struct Value {
	NodeId node = k::NONE;
	std::optional<types::TypeId> type;
	bool unit = false;
	std::optional<uint64_t> constant;
};

// A condition: its Core-E, its value where it is a constant expression, and
// the proof of its error where it has one.
struct Test {
	NodeId node = k::NONE;
	std::optional<bool> constant;
	std::optional<base::ErrorReported> failed;
};

// What a name or a member link selects, before a call or an `await` uses it.
struct Callee {
	enum class Kind : uint8_t {
		Method, // a script function
		EngineMethod,
		TaskMethod, // a row of ops::METHODS
		EngineSignal,
	};
	Kind kind = Kind::Method;
	std::optional<Member> member;
	std::optional<Value> receiver; // none: the lexical self
	const ops::Method *task_method = nullptr;
	base::NameId name;
};

using Selected = std::variant<Value, Callee>;

// A statement list as Core-E: a statement that defines locals binds them
// (`let (...) = scope s { ... } in`), any other runs before the rest
// (`seq(scope s { ... }, ...)`), and the list ends where control leaves it
// (`tail`) or falls through.
struct Sequence {
	struct Step {
		std::vector<k::Var> binders;
		NodeId value = k::NONE;
		bool quiet = false; // gives no values, so it can end a body that returns none
	};
	std::vector<Step> steps;
	std::optional<NodeId> tail;
};

// The type of a method's self: it keeps no object alive (spec §4.3.1 第 3 点),
// so where the class's values carry a holding, self is an Unowned of it.
k::Ty self_ty(k::Builder &p_code, types::TypeId p_class, bool p_holds) {
	k::TyNode node;
	node.language = p_class;
	const k::Ty self = p_code.ty(node);
	return p_holds ? p_code.ty({ k::TyKind::Unowned, {}, self, {} }) : self;
}

// The names of locals that code reads anywhere in a subtree, sorted: what
// decides which locals a join carries (a superset of those read before they
// are written again).
using Names = std::vector<base::NameId>;

Names united(Names p_a, const Names &p_b) {
	p_a.insert(p_a.end(), p_b.begin(), p_b.end());
	std::sort(p_a.begin(), p_a.end(), [](base::NameId p_x, base::NameId p_y) { return p_x.index() < p_y.index(); });
	p_a.erase(std::unique(p_a.begin(), p_a.end()), p_a.end());
	return p_a;
}

bool has_name(const Names &p_names, base::NameId p_name) {
	return std::any_of(p_names.begin(), p_names.end(), [&](base::NameId p_n) { return p_n == p_name; });
}

// How the source writes an expression of kind `p_kind`, for a message.
const char *written_as(NodeKind p_kind) {
	switch (p_kind) {
		case NodeKind::GetNode:
			return "$path";
		case NodeKind::ArrayLiteral:
			return "[...]";
		case NodeKind::DictLiteral:
			return "{...}";
		case NodeKind::Lambda:
			return "func(...): ...";
		case NodeKind::Cast:
			return "x as T";
		case NodeKind::TypeTest:
			return "x is T";
		case NodeKind::TernaryChain:
			return "x if c else y";
		default:
			return "here";
	}
}

// The symbol of a unary operator's rows (ops.txt).
const char *unary_symbol(syntax::UnaryOp p_op) {
	switch (p_op) {
		case syntax::UnaryOp::Negate:
			return "unary-";
		case syntax::UnaryOp::Plus:
			return "unary+";
		case syntax::UnaryOp::Not:
			return "not";
		default:
			return "~";
	}
}

const char *binary_symbol(syntax::BinaryOp p_op) {
	switch (p_op) {
		case syntax::BinaryOp::Add:
			return "+";
		case syntax::BinaryOp::Subtract:
			return "-";
		case syntax::BinaryOp::Multiply:
			return "*";
		case syntax::BinaryOp::Divide:
			return "/";
		case syntax::BinaryOp::Modulo:
			return "%";
		case syntax::BinaryOp::Equal:
			return "==";
		case syntax::BinaryOp::NotEqual:
			return "!=";
		case syntax::BinaryOp::Less:
			return "<";
		case syntax::BinaryOp::LessEqual:
			return "<=";
		case syntax::BinaryOp::Greater:
			return ">";
		case syntax::BinaryOp::GreaterEqual:
			return ">=";
		case syntax::BinaryOp::And:
			return "and";
		case syntax::BinaryOp::Or:
			return "or";
		default:
			return nullptr;
	}
}

// The bodies of the entry a body is code of (core_e::EntryHead::bodies): a
// function's body, then its parameters' defaults in their order (spec §8.2.1
// 第 3 项); an initializer alone.
std::vector<const outline::BodyRef *> entry_bodies(const outline::Outline &p_outline, uint32_t p_body) {
	const outline::BodyRef &body = p_outline.bodies[p_body];
	std::vector<const outline::BodyRef *> bodies = { &body };
	if (body.id.role == base::BodyRole::FuncBody) {
		const outline::Decl &decl = p_outline.decls[p_outline.find(body.id.owner)];
		for (uint32_t i = 0; i < decl.param_count; i++) {
			const outline::Param &param = p_outline.params[decl.first_param + i];
			if (param.default_body != outline::NONE) {
				bodies.push_back(&p_outline.bodies[param.default_body]);
			}
		}
	}
	return bodies;
}

class Checker {
public:
	Checker(const BodyInput &p_input, Declarations &p_decls, types::TypeTable &p_types, base::ProjectTables &p_tables, k::Builder &p_code) :
			file_(*p_input.file),
			tree_(p_input.file->tree),
			tokens_(p_input.file->tokens),
			outline_(*p_input.outline),
			body_(p_input.outline->bodies[p_input.body]),
			decls_(p_decls),
			types_(p_types),
			tables_(p_tables),
			code_(p_code),
			solver_(p_code),
			names_(p_tables),
			before_(syntax_before(p_input.file->tokens)) {
		for (const outline::BodyRef *body : entry_bodies(outline_, p_input.body)) {
			parts_.push_back({ body->root, before_[tree_.begin_token(body->root)] });
		}
	}

	const std::optional<Waiting> &waiting() const { return waiting_; }
	BodyFacts &facts() { return facts_; }
	std::vector<base::Diagnostic> &diagnostics() { return diagnostics_; }

	// The code of a function body or a member initializer: its root.
	NodeId run();

	// A body diagnostic: its span as syntax tokens counted from the body's
	// first.
	BodyDiagnostic place(const base::Diagnostic &p_diagnostic) const {
		BodyDiagnostic placed;
		placed.severity = p_diagnostic.severity;
		placed.message = p_diagnostic.message;
		placed.warning = p_diagnostic.warning;
		const base::Span span = p_diagnostic.location.span;
		const syntax::TokenIndex first = tokens_.token_at(span.begin);
		const syntax::TokenIndex last = span.end > span.begin ? tokens_.token_at(span.end - 1) + 1 : first;
		// The body whose tokens hold the first token; the function's body for
		// one that lies in none.
		for (uint32_t i = 0; i < parts_.size(); i++) {
			if (tree_.begin_token(parts_[i].root) <= first && first < tree_.end_token(parts_[i].root)) {
				placed.body = i;
			}
		}
		const uint32_t base = parts_[placed.body].base;
		placed.first_token = before_[std::min(first, tokens_.size())] - base;
		placed.end_token = before_[std::min(last, tokens_.size())] - base;
		return placed;
	}

private:
	template <typename T>
	std::optional<T> ask(Read<T> p_read) {
		if (const Waiting *wait = std::get_if<Waiting>(&p_read)) {
			waiting_ = *wait;
			return std::nullopt;
		}
		return std::get<T>(std::move(p_read));
	}

	base::Location location(NodeIndex p_first, NodeIndex p_last) const {
		const base::Span first = tree_.span(tokens_, p_first);
		const base::Span last = tree_.span(tokens_, p_last);
		return { file_.file, file_.text().fingerprint(), { first.begin, last.end } };
	}
	base::Location location(NodeIndex p_node) const { return location(p_node, p_node); }
	k::Site site(NodeIndex p_node, uint32_t p_operator = k::NONE) const {
		const NodeKey at = local(p_node);
		return { at.body, at.local, p_operator };
	}
	// Which of the entry's bodies holds `p_node`.
	uint32_t part_of(NodeIndex p_node) const {
		for (uint32_t i = 0; i < parts_.size(); i++) {
			if (tree_.contains(parts_[i].root, p_node)) {
				return i;
			}
		}
		return 0;
	}
	NodeKey local(NodeIndex p_node) const {
		const uint32_t body = part_of(p_node);
		return { body, syntax::local_index(parts_[body].root, p_node) };
	}
	std::string display(types::TypeId p_type) const { return "\"" + types_.display(p_type, names_) + "\""; }
	std::string spelled(base::NameId p_name) const { return "\"" + std::string(tables_.names.text(p_name)) + "\""; }
	// The name a Name node is, or a declaration or member link names.
	base::NameId name_at(NodeIndex p_node) const {
		const syntax::TokenIndex token = tree_.kind(p_node) == NodeKind::Name ? tree_.begin_token(p_node) : syntax::name_token(tree_, tokens_, p_node);
		return token == syntax::NO_TOKEN ? base::NameId() : tables_.names.intern(tokens_.text(token));
	}
	// The parts of a node that are no Error node: syntax errors are the
	// parser's to report.
	std::vector<NodeIndex> parts(NodeIndex p_node) const {
		std::vector<NodeIndex> found;
		for (NodeIndex child : tree_.children(p_node)) {
			if (tree_.kind(child) != NodeKind::Error) {
				found.push_back(child);
			}
		}
		return found;
	}

	bool is_atom(NodeId p_node) const { return code_.code().nodes()[p_node].form == k::Form::Atom; }
	// Whether the code at `p_node` reads variable `p_var`.
	bool reads_var(NodeId p_node, uint32_t p_var) const {
		std::vector<NodeId> stack = { p_node };
		std::vector<NodeId> children;
		while (!stack.empty()) {
			const k::Node &node = code_.code().nodes()[stack.back()];
			stack.pop_back();
			if (node.form == k::Form::Atom && !node.b && node.a == p_var) {
				return true;
			}
			k::children_of(code_.code(), node, children);
			stack.insert(stack.end(), children.begin(), children.end());
		}
		return false;
	}
	// An atom written again: a node is used once.
	NodeId copy(NodeId p_atom) {
		const k::Node &node = code_.code().nodes()[p_atom];
		return node.b ? code_.atom(k::Literal(code_.code().literals()[node.a])) : code_.atom(k::Var{ node.a });
	}

	k::Ty lang(types::TypeId p_type) {
		k::TyNode node;
		node.kind = k::TyKind::Language;
		node.language = p_type;
		return code_.ty(node);
	}
	// A statement's value in its temporaries' scope (spec §4.3.1 第 1 点); a
	// literal or a variable makes none.
	NodeId statement_scope(NodeId p_value) { return is_atom(p_value) ? p_value : code_.scope(p_value, k::ScopeKind::Statement); }
	// A block's code in a scope that ends the locals it declares (spec §4.3.1
	// 第 2 点); a block that declares none needs none.
	NodeId block_scope(NodeIndex p_block, NodeId p_code) {
		for (NodeIndex statement : tree_.children(p_block)) {
			if (tree_.kind(statement) == NodeKind::VarDecl) {
				return code_.scope(p_code, k::ScopeKind::Block);
			}
		}
		return p_code;
	}
	Names reads(NodeIndex p_node) const {
		Names found;
		for (NodeIndex at = p_node; at < p_node + tree_.subtree_size(p_node); at++) {
			if (tree_.kind(at) == NodeKind::Name) {
				found.push_back(name_at(at));
			}
		}
		return united(std::move(found), {});
	}
	bool live(uint32_t p_local, const Names &p_after) const { return has_name(p_after, local_names_[p_local]); }
	k::Ty special(k::TyKind p_kind, std::vector<k::Ty> p_elements = {}) {
		k::TyNode node;
		node.kind = p_kind;
		node.elements = std::move(p_elements);
		return code_.ty(node);
	}
	bool is_void(types::TypeId p_type) const { return types_.kind(p_type) == types::TypeKind::Void; }
	bool is_error(const Value &p_value) const { return types_.is_error(*p_value.type); }
	types::TypeId class_type(const types::ClassRef &p_class) { return types_.class_type(p_class); }
	std::string row_text(types::TypeId p_type) const {
		return types_.kind(p_type) == types::TypeKind::Builtin ? types::builtin_name(types_.builtin_of(p_type)) : "";
	}
	// The type of an operation table row's type text, for those the first step
	// checks.
	std::optional<types::TypeId> row_type(std::string_view p_text) const {
		if (p_text == "int") {
			return types_.builtin(types::BuiltinType::Int);
		}
		if (p_text == "bool") {
			return types_.builtin(types::BuiltinType::Bool);
		}
		if (p_text == "void") {
			return types_.void_type();
		}
		return std::nullopt;
	}

	// A refuted reading: its error, reported in the round, and a hole.
	Value refute(NodeIndex p_first, NodeIndex p_last, const std::string &p_message) {
		const base::ErrorReported proof = round_->diagnostics().error(location(p_first, p_last), p_message);
		round_->read(local(p_last), Refuted{ proof });
		return { code_.hole({ proof, site(p_last) }), types_.error(proof) };
	}
	Value refute(NodeIndex p_node, const std::string &p_message) { return refute(p_node, p_node, p_message); }
	// Where `p_failed`, a value of the error type, leaves the code at `p_node`
	// unreadable: its error is reported, and the hole takes the proof it was
	// made with (TypeTable::reported()), with no second error. The hole gives
	// `p_type` where the code's type is known all the same.
	Value absorb(NodeIndex p_node, types::TypeId p_failed, std::optional<types::TypeId> p_type = std::nullopt) {
		const std::optional<base::ErrorReported> proof = types_.reported(p_failed);
		if (!proof) {
			return refute(p_node, "This is not checked yet.");
		}
		return { code_.hole({ *proof, site(p_node) }), p_type ? *p_type : p_failed };
	}
	// Code the parser could not read, an Error or Missing node: a hole with
	// the proof of the parser's errors (syntax::ParsedFile::error).
	Value unread(NodeIndex p_node) {
		if (!file_.error) {
			return refute(p_node, "This is not checked yet.");
		}
		return { code_.hole({ *file_.error, site(p_node) }), types_.error(*file_.error) };
	}
	// Where a declaration this code needs is not resolved yet: the attempt is
	// dropped (check_body gives Waiting), so any hole stands in.
	Value waiting(NodeIndex p_node) { return refute(p_node, "This waits for a declaration."); }
	void settle(NodeIndex p_node, types::TypeId p_type, Selection p_selection = {}, Conversion p_conversion = {}) {
		round_->read(local(p_node), Settled<Reading>{ { p_type, p_selection, p_conversion } });
	}

	// A typing group: its round runs `p_body` with round_ set; what it
	// commits goes to the side tables unless a round around it is open.
	Committed group(const std::function<void()> &p_body) {
		Round *outer = round_;
		Committed committed = solver_.single(flow_, [&](Round &p_round) {
			round_ = &p_round;
			p_body();
		});
		round_ = outer;
		keep(committed);
		return committed;
	}
	void keep(const Committed &p_committed) {
		if (solver_.nested()) {
			return;
		}
		facts_.add(p_committed);
		diagnostics_.insert(diagnostics_.end(), p_committed.diagnostics().begin(), p_committed.diagnostics().end());
	}

	std::optional<uint32_t> find_local(base::NameId p_name) const {
		for (auto at = visible_.rbegin(); at != visible_.rend(); ++at) {
			if (at->first == p_name) {
				return at->second;
			}
		}
		return std::nullopt;
	}
	// A local and what its reads select: the VarDecl, or the parameter.
	void declare_local(base::NameId p_name, k::Var p_var, types::TypeId p_type, const Selection &p_selection) {
		flow_.locals.push_back({ p_var, p_type, p_type });
		visible_.emplace_back(p_name, uint32_t(flow_.locals.size() - 1));
		forget_locals(flow_.locals.size() - 1);
		local_names_.push_back(p_name);
		local_selections_.push_back(p_selection);
	}
	void forget_locals(size_t p_count) {
		local_names_.resize(p_count);
		local_selections_.resize(p_count);
	}

	// Whether the declaration whose body this is failed, so that a hole with
	// its error's proof stands for the body: a type of it was refuted, or its
	// name is declared twice in the class, which the declaration half reports
	// and answers with the first declaration, its types refuted
	// (ProjectDeclarations::script_member).
	std::optional<Value> declaration_failed(const Member &p_member, bool p_own) {
		std::vector<types::TypeId> types;
		if (p_member.type) {
			types.push_back(*p_member.type);
		}
		if (p_member.signature.result) {
			types.push_back(*p_member.signature.result);
		}
		for (const Param &param : p_member.signature.params) {
			types.push_back(param.type);
		}
		for (types::TypeId type : types) {
			if (types_.is_error(type)) {
				return absorb(body_.root, type);
			}
		}
		if (!p_own) {
			return refute(body_.root, "This declaration is not checked yet.");
		}
		return std::nullopt;
	}

	std::optional<Member> member_of(const types::ClassRef &p_class, base::NameId p_name) {
		const std::optional<std::optional<Member>> found = ask(decls_.member(p_class, p_name));
		return found ? *found : std::nullopt;
	}
	bool holds(types::TypeId p_type) {
		if (types_.kind(p_type) == types::TypeKind::Task) {
			return true;
		}
		if (types_.kind(p_type) != types::TypeKind::Class) {
			return false;
		}
		const std::optional<ClassFacts> facts = ask(decls_.class_facts(types_.class_of(p_type)));
		return facts && facts->holds;
	}

	// The variables a row's type forms name, bound from the types of the
	// operands where the row takes them (ops::TypeForm).
	void unify(const ops::TypeTerm *&r_term, std::optional<types::TypeId> p_type, std::vector<k::Binding> &r_bindings) {
		const ops::TypeTerm &term = *r_term++;
		if (term.kind == ops::TypeTerm::Kind::VAR) {
			const bool bound = std::any_of(r_bindings.begin(), r_bindings.end(), [&](const k::Binding &p_b) { return p_b.var == term.name[0]; });
			if (p_type && !bound) {
				r_bindings.push_back({ term.name[0], lang(*p_type) });
			}
			return;
		}
		const bool matches = p_type && term.kind == ops::TypeTerm::Kind::NAME && term.arity && std::string_view(term.name) == "Task" && types_.kind(*p_type) == types::TypeKind::Task;
		for (uint32_t i = 0; i < term.arity; i++) {
			unify(r_term, matches ? std::optional<types::TypeId>(types_.child(*p_type, i)) : std::nullopt, r_bindings);
		}
	}
	void unify(std::string_view p_form, types::TypeId p_type, std::vector<k::Binding> &r_bindings) {
		const ops::TypeTerm *term = ops::find_type_form(p_form)->terms;
		unify(term, p_type, r_bindings);
	}

	// Expressions.
	Value value_of(NodeIndex p_node);
	Value literal(NodeIndex p_node, bool p_negated);
	Value name(NodeIndex p_node);
	Value unary(NodeIndex p_node);
	Value binary(NodeIndex p_node);
	Value chain(NodeIndex p_node, std::optional<Callee> *r_signal);
	Value await_of(NodeIndex p_node);
	// The operator between the nodes `p_first` and `p_last`, which stands at
	// `p_where`.
	Value operate(const char *p_symbol, const Value &p_left, const Value &p_right, NodeIndex p_first, NodeIndex p_last, const k::Site &p_where);
	NodeId term(const ops::Operator &p_row, const std::vector<Value> &p_operands, k::Site p_site);
	Selected select(NodeIndex p_first, NodeIndex p_name, base::NameId p_member, const std::optional<Value> &p_receiver, bool p_called);
	Value load_member(NodeIndex p_first, NodeIndex p_last, const Member &p_member, const std::optional<Value> &p_receiver);
	Value call(const Callee &p_callee, NodeIndex p_first, NodeIndex p_link);
	Value receiver(const std::optional<Value> &p_receiver, types::TypeId p_target, NodeIndex p_at, k::Site p_site);
	Value self_value(NodeIndex p_at);
	// A call of a script function, `p_callee` of the entry's callees, on
	// operands that are atoms: ctx, the receiver, the arguments. The call
	// needs the binding of the receiver's script (spec §4.2.2 第 2 点), which
	// ends when the script leaves the object: it loads rt.binding_live first
	// and fails with BindingTerminated where the binding has ended. Every
	// call checks, self's too. One on self could skip it where the entry has
	// not given up control since it began: no wait, no engine call, no call
	// of other script code and no signal emitted, so no other code has run
	// that could have taken the script off the object.
	NodeId checked_direct(uint32_t p_callee, const types::ClassRef &p_owner, const std::vector<NodeId> &p_operands, k::Site p_site);
	Value convert(NodeIndex p_node, Value p_value, types::TypeId p_target);
	NodeId storage_op(k::OpKind p_kind, const Member &p_member, std::vector<NodeId> p_operands, k::Site p_site);

	// Statements. Each runs with live_ the names read after it.
	void block(NodeIndex p_block, Sequence &r_sequence, const Names &p_after);
	void statement(NodeIndex p_statement, Sequence &r_sequence);
	void var_statement(NodeIndex p_statement, Sequence &r_sequence);
	void assign_statement(NodeIndex p_statement, Sequence &r_sequence);
	void expression_statement(NodeIndex p_statement, Sequence &r_sequence);
	void return_statement(NodeIndex p_statement, Sequence &r_sequence);
	void if_statement(NodeIndex p_statement, Sequence &r_sequence);
	void while_statement(NodeIndex p_statement, Sequence &r_sequence);
	base::ErrorReported refuse(NodeIndex p_statement, Sequence &r_sequence, const std::string &p_message);
	NodeId fold(const Sequence &p_sequence, NodeId p_tail);
	NodeId fold_jump(Sequence p_sequence, k::Label p_label, std::vector<NodeId> p_arguments);
	Test condition(NodeIndex p_condition);
	// What `p_row` gives for constant operands, by the table's primitives
	// (ops::Prim::eval, compiled from lean/Ops/Prims.lean); none where an
	// operand is no constant, the row is no term, or a primitive's pre fails,
	// as divInt's does for 1 / 0.
	std::optional<uint64_t> folded(const ops::Operator &p_row, const std::vector<Value> &p_operands) const;
	std::optional<uint64_t> evaluate(const ops::Term *&r_term, const std::vector<uint64_t> &p_operands) const;
	std::vector<NodeId> currents(const Flow &p_flow, const std::vector<uint32_t> &p_locals) {
		std::vector<NodeId> atoms;
		for (uint32_t local : p_locals) {
			atoms.push_back(code_.atom(p_flow.locals[local].current));
		}
		return atoms;
	}

	const syntax::ParsedFile &file_;
	const syntax::SyntaxTree &tree_;
	const syntax::TokenArray &tokens_;
	const outline::Outline &outline_;
	const outline::BodyRef &body_;
	Declarations &decls_;
	types::TypeTable &types_;
	base::ProjectTables &tables_;
	k::Builder &code_;
	GroupSolver solver_;
	FileNames names_;
	std::vector<uint32_t> before_;
	// The entry's bodies (entry_bodies): each one's root, and how many syntax
	// tokens come before it, from which its positions count.
	struct Part {
		NodeIndex root;
		uint32_t base;
	};
	std::vector<Part> parts_;

	Round *round_ = nullptr;
	Flow flow_;
	std::vector<std::pair<base::NameId, uint32_t>> visible_;
	std::vector<base::NameId> local_names_; // by local number
	std::vector<Selection> local_selections_; // by local number
	Names live_; // read after the statement being checked
	size_t block_start_ = 0; // where in visible_ the innermost block's locals start
	NodeIndex last_statement_ = syntax::NO_NODE; // whose value ends a body that returns none
	BodyFacts facts_;
	std::vector<base::Diagnostic> diagnostics_;
	std::optional<Waiting> waiting_;

	types::ClassRef class_;
	std::optional<k::Var> ctx_;
	std::optional<k::Var> self_;
	std::optional<types::TypeId> result_;
	bool is_async_ = false;
};

NodeId Checker::run() {
	const outline::Decl &decl = outline_.decls[outline_.find(body_.id.owner)];
	class_ = types::ClassRef::of_script(outline_.decls[decl.parent].id);
	ctx_ = code_.own_param(tables_.names.intern("ctx"), special(k::TyKind::Ctx));
	if (!(decl.flags & outline::STATIC)) {
		const types::TypeId self = class_type(class_);
		self_ = code_.own_param(tables_.names.intern("self"), self_ty(code_, self, holds(self)));
	}
	const std::optional<Member> member = member_of(class_, decl.name);
	NodeId root = k::NONE;
	const std::optional<ClassFacts> facts = ask(decls_.class_facts(class_));
	if (!member || !facts) {
		group([&]() { root = waiting(body_.root).node; });
		return root;
	}
	if (facts->refused) {
		// The class's error, reported at its extends.
		group([&]() { root = absorb(body_.root, *facts->refused).node; });
		return root;
	}
	const bool initializer = body_.id.role == base::BodyRole::Initializer;
	const bool own = member->decl == decl.id && member->kind == (initializer ? Member::Kind::Var : Member::Kind::Method);
	if (initializer) {
		group([&]() {
			const Value value = value_of(body_.root);
			if (const std::optional<Value> failed = declaration_failed(*member, own)) {
				root = failed->node;
				return;
			}
			code_.output(lang(*member->type));
			root = statement_scope(convert(body_.root, value, *member->type).node);
		});
		return root;
	}
	if (!own) {
		group([&]() { root = declaration_failed(*member, own)->node; });
		return root;
	}
	const Signature &signature = member->signature;
	result_ = signature.result;
	is_async_ = signature.is_async;
	for (uint32_t i = 0; i < decl.param_count; i++) {
		const outline::Param &param = outline_.params[decl.first_param + i];
		const types::TypeId type = signature.params[i].type;
		if (param.default_body != outline::NONE) {
			// The default sees the parameters before it (spec §2.3 第 2 项). It
			// runs only for a call that leaves its argument out, which the
			// first step does not check, so its Core-E is dropped.
			const NodeIndex value = outline_.bodies[param.default_body].root;
			group([&]() {
				const Value given = value_of(value);
				if (!types_.is_error(type)) {
					convert(value, given, type);
				}
			});
		}
		Selection selection;
		selection.kind = Selection::Kind::Parameter;
		selection.local = i;
		declare_local(param.name, code_.param(param.name, lang(type)), type, selection);
	}
	if (!is_void(*result_)) {
		code_.output(lang(*result_));
	}
	if (is_void(*result_)) {
		for (NodeIndex statement : tree_.children(body_.root)) {
			last_statement_ = statement;
		}
	}
	Sequence sequence;
	block(body_.root, sequence, {});
	NodeId tail = k::NONE;
	if (sequence.tail) {
		tail = *sequence.tail;
	} else if (is_void(*result_) && !sequence.steps.empty() && sequence.steps.back().binders.empty() && sequence.steps.back().quiet) {
		// The last statement ends the body: what it gives is the body's none.
		tail = sequence.steps.back().value;
		sequence.steps.pop_back();
	} else if (is_void(*result_) || types_.is_error(*result_)) {
		tail = code_.values({});
	} else {
		// Whether every path returns is a path rule's (spec chapter 5); Core-E
		// needs an end here all the same.
		if (flow_.doubt) {
			tail = code_.hole({ *flow_.doubt, site(body_.root) });
		} else {
			group([&]() { tail = refute(body_.root, "This function does not return a value on every path.").node; });
		}
	}
	root = fold(sequence, tail);
	// A signature with an error gives no entry; its body is checked all the
	// same.
	group([&]() {
		if (const std::optional<Value> failed = declaration_failed(*member, own)) {
			root = failed->node;
		}
	});
	return root;
}

NodeId Checker::fold(const Sequence &p_sequence, NodeId p_tail) {
	NodeId body = p_tail;
	for (auto step = p_sequence.steps.rbegin(); step != p_sequence.steps.rend(); ++step) {
		body = step->binders.empty() ? code_.seq(step->value, body) : code_.let(step->binders, step->value, body);
	}
	return body;
}

NodeId Checker::fold_jump(Sequence p_sequence, k::Label p_label, std::vector<NodeId> p_arguments) {
	// A statement that computes a local's last value only to pass it on is
	// written in the jump: `jump head(scope s { ... }, acc_3)`. The arguments
	// before it are atoms, so it still runs first, and no other argument
	// reads its variable, which would then be bound nowhere.
	while (!p_sequence.steps.empty() && p_sequence.steps.back().binders.size() == 1) {
		const k::Form form = code_.code().nodes()[p_sequence.steps.back().value].form;
		if (form != k::Form::Scope && form != k::Form::Atom) {
			break;
		}
		const uint32_t var = p_sequence.steps.back().binders[0].index;
		const auto is_var = [&](NodeId p_argument) {
			const k::Node &node = code_.code().nodes()[p_argument];
			return node.form == k::Form::Atom && !node.b && node.a == var;
		};
		const auto at = std::find_if(p_arguments.begin(), p_arguments.end(), is_var);
		const bool atoms_before = std::all_of(p_arguments.begin(), at, [&](NodeId p_argument) { return is_atom(p_argument); });
		const bool read_elsewhere = std::any_of(p_arguments.begin(), p_arguments.end(), [&](NodeId p_argument) { return !is_atom(p_argument) && reads_var(p_argument, var); });
		if (at == p_arguments.end() || std::count_if(p_arguments.begin(), p_arguments.end(), is_var) != 1 || !atoms_before || read_elsewhere) {
			break;
		}
		*at = p_sequence.steps.back().value;
		p_sequence.steps.pop_back();
	}
	return fold(p_sequence, code_.jump(p_label, p_arguments));
}

void Checker::block(NodeIndex p_block, Sequence &r_sequence, const Names &p_after) {
	const size_t visible = visible_.size();
	// The locals the block declares; a function's parameters are of its top
	// block (spec §2.3 第 2 项).
	const size_t outer_start = block_start_;
	block_start_ = p_block == body_.root ? 0 : visible;
	std::vector<NodeIndex> statements;
	for (NodeIndex statement : tree_.children(p_block)) {
		statements.push_back(statement);
	}
	// What each statement's successors read, and what is read after the
	// block, but for the locals the block declares by then, which end with it.
	std::vector<Names> later(statements.size() + 1);
	for (size_t i = statements.size(); i-- > 0;) {
		later[i] = united(later[i + 1], reads(statements[i]));
	}
	std::vector<Names> after(statements.size());
	Names outside = p_after;
	for (size_t i = 0; i < statements.size(); i++) {
		if (tree_.kind(statements[i]) == NodeKind::VarDecl) {
			const base::NameId declared = name_at(statements[i]);
			outside.erase(std::remove(outside.begin(), outside.end(), declared), outside.end());
		}
		after[i] = united(later[i + 1], outside);
	}
	for (size_t i = 0; i < statements.size(); i++) {
		live_ = after[i];
		if (r_sequence.tail) {
			// Unreachable, and checked all the same (spec §3.7.1 静态未达口,
			// §8.2.1 第 3 项); its Core-E is dropped.
			flow_.reachable = false;
			Sequence unreached;
			this->statement(statements[i], unreached);
			continue;
		}
		this->statement(statements[i], r_sequence);
	}
	visible_.resize(visible);
	block_start_ = outer_start;
}

base::ErrorReported Checker::refuse(NodeIndex p_statement, Sequence &r_sequence, const std::string &p_message) {
	std::optional<base::ErrorReported> proof;
	group([&]() {
		const Value refused = refute(p_statement, p_message);
		proof = types_.reported(*refused.type);
		r_sequence.steps.push_back({ {}, refused.node });
	});
	return *proof;
}

void Checker::statement(NodeIndex p_statement, Sequence &r_sequence) {
	switch (tree_.kind(p_statement)) {
		case NodeKind::VarDecl:
			var_statement(p_statement, r_sequence);
			break;
		case NodeKind::AssignStmt:
			assign_statement(p_statement, r_sequence);
			break;
		case NodeKind::ExprStmt:
			expression_statement(p_statement, r_sequence);
			break;
		case NodeKind::ReturnStmt:
			return_statement(p_statement, r_sequence);
			break;
		case NodeKind::IfStmt:
			if_statement(p_statement, r_sequence);
			break;
		case NodeKind::WhileStmt:
			while_statement(p_statement, r_sequence);
			break;
		case NodeKind::PassStmt:
			break;
		case NodeKind::Error:
		case NodeKind::TooDeep:
			// Whether control goes on past code the parser could not read is
			// not known.
			group([&]() { r_sequence.steps.push_back({ {}, unread(p_statement).node }); });
			flow_.doubt = flow_.doubt ? flow_.doubt : file_.error;
			break;
		default: {
			// Named by its first word, `break`, `for`, `match`. Whether control
			// goes on past it is not known.
			const std::string word(tokens_.text(tree_.begin_token(p_statement)));
			const base::ErrorReported proof = refuse(p_statement, r_sequence, "The statement \"" + word + "\" is not checked yet.");
			flow_.doubt = flow_.doubt ? flow_.doubt : std::optional<base::ErrorReported>(proof);
		} break;
	}
}

void Checker::var_statement(NodeIndex p_statement, Sequence &r_sequence) {
	const base::NameId name = name_at(p_statement);
	const bool again = name.is_valid() && std::any_of(visible_.begin() + block_start_, visible_.end(), [&](const std::pair<base::NameId, uint32_t> &p_visible) { return p_visible.first == name; });
	if (again) {
		// Spec §2.3 第 2 项. The new local is declared all the same, so that
		// the code after it reads as written.
		group([&]() {
			base::Location where = location(p_statement);
			const syntax::TokenIndex token = syntax::name_token(tree_, tokens_, p_statement);
			if (token != syntax::NO_TOKEN) {
				where.span = { tokens_.offset(token), tokens_.offset(token) + uint32_t(tokens_.text(token).size()) };
			}
			const base::ErrorReported proof = round_->diagnostics().error(where, spelled(name) + " is already declared in this block.");
			r_sequence.steps.push_back({ {}, code_.hole({ proof, site(p_statement) }) });
		});
	}
	if (!tree_.has(p_statement, syntax::slot::Var::Initializer)) {
		refuse(p_statement, r_sequence, "A local variable without an initializer is not checked yet.");
		return;
	}
	if (tree_.has(p_statement, syntax::slot::Var::Accessors) || tree_.has(p_statement, syntax::slot::Var::Annotations)) {
		refuse(p_statement, r_sequence, "Accessors and annotations on a local variable are not checked yet.");
		return;
	}
	const NodeIndex initializer = tree_.slot(p_statement, syntax::slot::Var::Initializer);
	const bool typed = tree_.has(p_statement, syntax::slot::Var::Type);
	Selection declared_here;
	declared_here.kind = Selection::Kind::Local;
	declared_here.local = local(p_statement).local;
	std::optional<types::TypeId> declared;
	std::optional<k::Var> var;
	group([&]() {
		Value value;
		if (typed) {
			const NodeIndex type_node = tree_.slot(p_statement, syntax::slot::Var::Type);
			const std::optional<WrittenType> written = ask(decls_.written_type(file_.file, type_node));
			if (!written) {
				value = waiting(p_statement);
				declared = *value.type;
			} else if (!written->type || is_void(*written->type) || !first_step_type(types_, *written->type)) {
				std::string message = written->error;
				if (written->type) {
					message = is_void(*written->type) ? "A variable cannot have the type void." : "The type " + display(*written->type) + " is not checked yet.";
				}
				declared = *refute(type_node, message).type;
				value = absorb(initializer, *declared);
			} else {
				declared = *written->type;
				value = convert(initializer, value_of(initializer), *declared);
			}
		} else {
			value = value_of(initializer);
			if (!is_error(value) && is_void(*value.type)) {
				value = refute(initializer, "This expression gives no value to initialize a variable with.");
			}
			declared = *value.type;
		}
		var = code_.new_var(name, lang(*declared));
		settle(p_statement, *declared, declared_here);
		r_sequence.steps.push_back({ { *var }, statement_scope(value.node) });
	});
	declare_local(name, *var, *declared, declared_here);
}

void Checker::assign_statement(NodeIndex p_statement, Sequence &r_sequence) {
	const NodeIndex target = tree_.slot(p_statement, syntax::slot::Assign::Target);
	const NodeIndex source = tree_.slot(p_statement, syntax::slot::Assign::Value);
	std::string symbol(tokens_.text(syntax::assign_operator_token(tree_, tokens_, p_statement)));
	symbol.pop_back(); // `+=` takes the row of `+` (ops.txt, spec §3.5.5 第 3 点); `=` none
	// The target: a local, or a member of self, written bare or as self.m.
	std::optional<uint32_t> local_number;
	std::optional<Member> member;
	bool explicit_self = false;
	base::NameId name;
	NodeIndex name_node = target;
	if (tree_.kind(target) == NodeKind::Name) {
		name = name_at(target);
		local_number = find_local(name);
	} else if (tree_.kind(target) == NodeKind::PostfixChain) {
		const std::vector<NodeIndex> links = parts(target);
		if (links.size() == 2 && tree_.kind(links[0]) == NodeKind::SelfExpr && tree_.kind(links[1]) == NodeKind::MemberLink) {
			name = name_at(links[1]);
			name_node = links[1];
			explicit_self = true;
			if (!name.is_valid()) {
				// `self.` without the member's name: the parser's error.
				group([&]() { r_sequence.steps.push_back({ {}, unread(links[1]).node }); });
				return;
			}
		}
	}
	if (!name.is_valid()) {
		refuse(target, r_sequence, "Assigning to this target is not checked yet.");
		return;
	}
	if (!local_number) {
		member = member_of(class_, name);
	}
	std::optional<k::Var> renamed;
	group([&]() {
		if (local_number) {
			const Flow::Local &at = flow_.locals[*local_number];
			settle(target, at.view, local_selections_[*local_number]);
			Value value;
			if (symbol.empty()) {
				value = convert(source, value_of(source), at.declared);
			} else {
				const Value current = { code_.atom(at.current), at.view };
				value = convert(source, operate(symbol.c_str(), current, value_of(source), target, source, site(p_statement, 0)), at.declared);
			}
			if (holds(at.declared)) {
				value = refute(p_statement, "Assigning again to a local that holds an object is not checked yet.");
			}
			renamed = code_.new_var(local_names_[*local_number], lang(at.declared));
			r_sequence.steps.push_back({ { *renamed }, statement_scope(value.node) });
			return;
		}
		if (!member || member->kind != Member::Kind::Var || !member->backing_slot || member->is_static) {
			const std::string message = !member ? spelled(name) + " is not declared." : "Assigning to " + spelled(name) + " is not checked yet.";
			r_sequence.steps.push_back({ {}, refute(name_node, message).node });
			return;
		}
		if (types_.is_error(*member->type)) {
			// The declaration's error, reported there.
			value_of(source);
			r_sequence.steps.push_back({ {}, absorb(name_node, *member->type).node });
			return;
		}
		// The right side first, whole; then the target's receiver; for `op=`,
		// the slot's content, the operation and the write (spec §4.3.2 第 1 项).
		// What a later part would run before its turn is bound to a variable.
		std::vector<std::pair<k::Var, NodeId>> bound;
		const auto keep = [&](const Value &p_value) {
			if (is_atom(p_value.node)) {
				return p_value.node;
			}
			const k::Var var = code_.new_var({}, lang(*p_value.type));
			bound.emplace_back(var, p_value.node);
			return code_.atom(var);
		};
		settle(name_node, *member->type, { Selection::Kind::Member, member->decl });
		const Value right = value_of(source);
		const std::optional<Value> self_receiver = explicit_self ? std::optional<Value>(self_value(parts(target)[0])) : std::nullopt;
		const Value first = receiver(self_receiver, class_type(member->owner), target, site(p_statement));
		NodeId stored = k::NONE;
		if (is_error(first)) {
			stored = absorb(target, *first.type).node;
		} else if (symbol.empty()) {
			const Value value = convert(source, right, *member->type);
			stored = storage_op(k::OpKind::SwapIn, *member, { first.node, is_atom(first.node) ? value.node : keep(value) }, site(p_statement));
		} else {
			const Value given = { keep(right), right.type };
			const NodeId place = keep(first);
			const Value old = { storage_op(k::OpKind::Load, *member, { copy(place) }, site(target)), member->type };
			const Value value = convert(source, operate(symbol.c_str(), old, given, target, source, site(p_statement, 0)), *member->type);
			stored = storage_op(k::OpKind::SwapIn, *member, { place, value.node }, site(p_statement));
		}
		for (auto at = bound.rbegin(); at != bound.rend(); ++at) {
			stored = code_.let({ at->first }, at->second, stored);
		}
		// The swap gives the slot's old content, which the statement drops.
		const bool last = p_statement == last_statement_;
		r_sequence.steps.push_back({ {}, statement_scope(last ? code_.seq(stored, code_.values({})) : stored), last });
	});
	if (renamed) {
		flow_.locals[*local_number].current = *renamed;
		flow_.locals[*local_number].view = flow_.locals[*local_number].declared;
	}
}

void Checker::expression_statement(NodeIndex p_statement, Sequence &r_sequence) {
	const NodeIndex expression = tree_.slot(p_statement, syntax::slot::Single::Value);
	group([&]() {
		Value value = value_of(expression);
		if (!is_error(value) && types_.kind(*value.type) == types::TypeKind::Task) {
			// Spec §3.4.2.
			value = refute(expression, "A Task cannot be dropped: call .detach() on it, or keep it in a variable.");
		}
		// What the statement gives is dropped by the rest, or here where it
		// ends a body that returns none.
		const bool gives = value.unit || is_error(value) || !is_void(*value.type);
		const bool last = p_statement == last_statement_;
		r_sequence.steps.push_back({ {}, statement_scope(last && gives ? code_.seq(value.node, code_.values({})) : value.node), last || !gives });
	});
}

void Checker::return_statement(NodeIndex p_statement, Sequence &r_sequence) {
	group([&]() {
		if (!result_) {
			r_sequence.tail = refute(p_statement, "Nothing can return here.").node;
		} else if (tree_.has(p_statement, syntax::slot::Single::Value)) {
			const NodeIndex value_node = tree_.slot(p_statement, syntax::slot::Single::Value);
			if (is_void(*result_)) {
				r_sequence.tail = refute(value_node, "This function returns nothing, so it cannot return a value.").node;
			} else {
				const Value value = convert(value_node, value_of(value_node), *result_);
				r_sequence.tail = code_.return_values({ statement_scope(value.node) });
			}
		} else if (!is_void(*result_)) {
			r_sequence.tail = refute(p_statement, "This function must return a value of type " + display(*result_) + ".").node;
		} else {
			r_sequence.tail = code_.return_values({});
		}
	});
	flow_.reachable = false;
}

Test Checker::condition(NodeIndex p_condition) {
	Test test;
	group([&]() {
		Value value = value_of(p_condition);
		const types::TypeId boolean = types_.builtin(types::BuiltinType::Bool);
		if (!is_error(value) && *value.type != boolean) {
			value = refute(p_condition, "A condition is a bool, not " + display(*value.type) + ".");
		}
		test.node = code_.scope(value.node, k::ScopeKind::Condition);
		if (is_error(value)) {
			test.failed = types_.reported(*value.type);
		} else if (value.constant) {
			test.constant = *value.constant != 0;
		}
	});
	return test;
}

std::optional<uint64_t> Checker::evaluate(const ops::Term *&r_term, const std::vector<uint64_t> &p_operands) const {
	const ops::Term &term = *r_term++;
	if (term.kind == ops::Term::Kind::OPERAND) {
		return p_operands[term.index];
	}
	std::vector<uint64_t> args;
	bool known = true;
	for (uint32_t i = 0; i < term.arity; i++) {
		const std::optional<uint64_t> arg = evaluate(r_term, p_operands);
		known = known && arg;
		args.push_back(arg ? *arg : 0);
	}
	if (!known || term.kind != ops::Term::Kind::PRIM) {
		return std::nullopt;
	}
	const ops::Prim &prim = ops::PRIMS[term.index];
	if (prim.pre) {
		const ops::Term *check = prim.pre->terms;
		const std::optional<uint64_t> holds = evaluate(check, args);
		if (!holds || !*holds) {
			return std::nullopt;
		}
	}
	return prim.eval(args.data());
}

std::optional<uint64_t> Checker::folded(const ops::Operator &p_row, const std::vector<Value> &p_operands) const {
	std::vector<uint64_t> bits;
	for (const Value &operand : p_operands) {
		if (!operand.constant) {
			return std::nullopt;
		}
		bits.push_back(*operand.constant);
	}
	if (!p_row.terms) {
		return std::nullopt;
	}
	const ops::Term *at = p_row.terms;
	return evaluate(at, bits);
}

std::vector<uint32_t> changed_locals(const Flow &p_entry, const std::vector<Flow> &p_ends) {
	std::vector<uint32_t> changed;
	for (uint32_t i = 0; i < p_entry.locals.size(); i++) {
		for (const Flow &end : p_ends) {
			if (end.reachable && end.locals[i].current.index != p_entry.locals[i].current.index) {
				changed.push_back(i);
				break;
			}
		}
	}
	return changed;
}

void Checker::if_statement(NodeIndex p_statement, Sequence &r_sequence) {
	const Flow entry = flow_;
	const Names after = live_;
	struct Branch {
		NodeId condition = k::NONE; // none for `else`
		std::optional<base::ErrorReported> failed; // the condition's error
		// A condition that is a constant (spec §3.7.1: only its exit is kept);
		// `else` is taken whenever it is reached.
		std::optional<bool> constant;
		NodeIndex block = syntax::NO_NODE;
		Sequence body;
		Flow end;
		bool reached = false;
	};
	std::vector<Branch> branches;
	bool decided = false; // a condition before is the constant true
	for (NodeIndex branch : parts(p_statement)) {
		Branch made;
		flow_ = entry;
		flow_.reachable = entry.reachable && !decided;
		if (tree_.kind(branch) == NodeKind::IfBranch) {
			const Test test = condition(tree_.slot(branch, syntax::slot::Branch::Condition));
			made.condition = test.node;
			made.constant = test.constant;
			made.failed = test.failed;
			made.block = tree_.slot(branch, syntax::slot::Branch::Body);
		} else {
			made.constant = true;
			made.block = tree_.slot(branch, syntax::slot::Else::Body);
		}
		// A branch not reached is checked all the same.
		made.reached = flow_.reachable && made.constant != false;
		flow_.reachable = made.reached;
		block(made.block, made.body, after);
		made.end = flow_;
		decided = decided || made.constant == true;
		branches.push_back(std::move(made));
	}
	// Where control arrives after the `if`: the end of each branch reached, and
	// past the last condition unless a branch is always taken.
	std::vector<Flow> ends;
	for (const Branch &branch : branches) {
		ends.push_back(branch.end);
	}
	if (!decided) {
		ends.push_back(entry);
	}
	// The locals a branch changes that are read after the `if` meet at `next`.
	std::vector<uint32_t> merged;
	for (uint32_t local : changed_locals(entry, ends)) {
		if (live(local, after)) {
			merged.push_back(local);
		}
	}
	const k::Label next = code_.new_label(k::LabelKind::Next);
	// The code from the last branch back to the first: a constant condition
	// keeps only the exit it takes.
	std::optional<NodeId> chain;
	if (!decided) {
		chain = code_.jump(next, currents(entry, merged));
	}
	for (size_t i = branches.size(); i-- > 0;) {
		const Branch &branch = branches[i];
		if (!branch.reached) {
			continue;
		}
		NodeId code = k::NONE;
		if (branch.end.reachable) {
			code = fold_jump(branch.body, next, currents(branch.end, merged));
		} else {
			code = fold(branch.body, branch.body.tail ? *branch.body.tail : code_.values({}));
		}
		code = block_scope(branch.block, code);
		chain = branch.constant == true ? code : code_.case_of(branch.condition, { { "false", {}, *chain }, { "true", {}, code } });
	}
	const NodeId taken = chain ? *chain : code_.values({});
	flow_ = entry;
	flow_.reachable = std::any_of(ends.begin(), ends.end(), [](const Flow &p_end) { return p_end.reachable; });
	// A condition with an error might have been a constant that takes
	// another exit; an end reached past such code is in doubt too.
	for (const Branch &branch : branches) {
		flow_.doubt = flow_.doubt ? flow_.doubt : branch.failed;
		flow_.doubt = flow_.doubt || !branch.end.reachable ? flow_.doubt : branch.end.doubt;
	}
	if (!flow_.reachable) {
		// No branch arrives after the `if`: there is no `next` to join at.
		r_sequence.tail = taken;
		return;
	}
	std::vector<k::JoinParam> params;
	std::vector<NodeId> values;
	for (uint32_t local : merged) {
		const k::Var param = code_.new_var(local_names_[local], lang(entry.locals[local].declared));
		params.push_back({ param, lang(entry.locals[local].declared) });
		values.push_back(code_.atom(param));
	}
	const NodeId joined = code_.join({ { next, params, code_.values(values) } }, taken);
	std::vector<k::Var> binders;
	for (uint32_t local : merged) {
		binders.push_back(code_.new_var(local_names_[local], lang(entry.locals[local].declared)));
		flow_.locals[local].current = binders.back();
		flow_.locals[local].view = flow_.locals[local].declared;
	}
	r_sequence.steps.push_back({ binders, joined, binders.empty() });
}

void Checker::while_statement(NodeIndex p_statement, Sequence &r_sequence) {
	const Flow entry = flow_;
	const size_t visible = visible_.size();
	const NodeIndex test_node = tree_.slot(p_statement, syntax::slot::Branch::Condition);
	const NodeIndex body_node = tree_.slot(p_statement, syntax::slot::Branch::Body);
	// The head carries the locals the loop changes that it or what follows
	// reads; it gives on those that what follows reads.
	const Names after = live_;
	const Names at_head_reads = united(united(reads(test_node), reads(body_node)), after);
	std::optional<bool> constant;
	std::optional<base::ErrorReported> failed;
	std::vector<uint32_t> carried;
	const Committed committed = solver_.fix(entry, [&](Round &p_round) {
		Round *outer = round_;
		round_ = &p_round;
		flow_ = p_round.flow();
		visible_.resize(visible);
		forget_locals(entry.locals.size());
		const k::Label head = code_.new_label(k::LabelKind::Head);
		carried.clear();
		std::vector<k::JoinParam> params;
		std::vector<NodeId> exits;
		for (uint32_t i = 0; i < entry.locals.size(); i++) {
			if (flow_.locals[i].current.index != core_e::NONE) {
				continue;
			}
			if (!live(i, at_head_reads)) {
				// Changed, but read neither in the loop nor after it.
				flow_.locals[i].current = entry.locals[i].current;
				continue;
			}
			carried.push_back(i);
			const k::Ty ty = lang(flow_.locals[i].declared);
			flow_.locals[i].current = code_.new_var(local_names_[i], ty);
			params.push_back({ flow_.locals[i].current, ty });
			if (live(i, after)) {
				exits.push_back(code_.atom(flow_.locals[i].current));
			}
		}
		const Flow at_head = flow_;
		const Test test = condition(test_node);
		constant = test.constant;
		failed = test.failed;
		if (constant == false) {
			// The body never runs, and is checked all the same (spec §3.7.1).
			flow_.reachable = false;
		}
		Sequence body;
		block(body_node, body, at_head_reads);
		NodeId code = k::NONE;
		if (flow_.reachable) {
			code = fold_jump(body, head, currents(flow_, carried));
			p_round.back_edge(flow_);
		} else {
			code = fold(body, body.tail ? *body.tail : code_.values({}));
		}
		code = block_scope(body_node, code);
		// `while true` has no exit but `break` (spec §3.7.3).
		const NodeId loop = constant ? code : code_.case_of(test.node, { { "false", {}, code_.values(exits) }, { "true", {}, code } });
		p_round.produce(code_.join({ { head, params, loop } }, code_.jump(head, currents(entry, carried))));
		p_round.leave(at_head);
		round_ = outer;
	});
	keep(committed);
	visible_.resize(visible);
	forget_locals(entry.locals.size());
	flow_ = entry;
	if (constant == false) {
		// Only the exit is kept: the loop does nothing.
		return;
	}
	if (constant) {
		flow_.reachable = false;
		r_sequence.tail = *committed.fragment();
		return;
	}
	// A condition with an error might have been the constant true.
	flow_.doubt = flow_.doubt ? flow_.doubt : failed;
	std::vector<k::Var> binders;
	for (uint32_t local : carried) {
		if (!live(local, after)) {
			continue;
		}
		binders.push_back(code_.new_var(local_names_[local], lang(entry.locals[local].declared)));
		flow_.locals[local].current = binders.back();
		flow_.locals[local].view = committed.flow().locals[local].view;
	}
	r_sequence.steps.push_back({ binders, *committed.fragment(), binders.empty() });
}

Value Checker::value_of(NodeIndex p_node) {
	switch (tree_.kind(p_node)) {
		case NodeKind::Literal:
			return literal(p_node, false);
		case NodeKind::Name:
			return name(p_node);
		case NodeKind::SelfExpr: {
			const Value value = self_value(p_node);
			if (!is_error(value)) {
				settle(p_node, *value.type);
			}
			return value;
		}
		case NodeKind::Paren:
			return value_of(tree_.slot(p_node, syntax::slot::Single::Value));
		case NodeKind::Unary:
			return unary(p_node);
		case NodeKind::BinaryChain:
			return binary(p_node);
		case NodeKind::PostfixChain:
			return chain(p_node, nullptr);
		case NodeKind::Await:
			return await_of(p_node);
		case NodeKind::Error:
		case NodeKind::Missing:
		case NodeKind::TooDeep:
			return unread(p_node);
		default:
			return refute(p_node, std::string("The expression ") + written_as(tree_.kind(p_node)) + " is not checked yet.");
	}
}

Value Checker::literal(NodeIndex p_node, bool p_negated) {
	const syntax::TokenIndex token = tree_.begin_token(p_node);
	k::Literal value;
	types::TypeId type = types_.builtin(types::BuiltinType::Int);
	switch (tokens_.kind(token)) {
		case syntax::TokenKind::Int: {
			const syntax::IntLiteral parsed = syntax::int_value(tokens_, token);
			if (parsed.is_two_to_63 && !p_negated) {
				return refute(p_node, "This integer is too large for an int.");
			}
			// Negated with wrapping: a hex or binary literal of 2^63 and more is
			// already a negative int64 (syntax::IntLiteral).
			const int64_t magnitude = p_negated ? int64_t(uint64_t(0) - uint64_t(parsed.value)) : parsed.value;
			value.int_value = parsed.is_two_to_63 ? INT64_MIN : magnitude;
		} break;
		case syntax::TokenKind::True:
		case syntax::TokenKind::False:
			value.kind = k::Literal::Kind::Bool;
			value.bool_value = tokens_.kind(token) == syntax::TokenKind::True;
			type = types_.builtin(types::BuiltinType::Bool);
			break;
		default:
			return refute(p_node, "This literal is not checked yet.");
	}
	settle(p_node, type);
	Value made = { code_.atom(value), type };
	made.constant = value.kind == k::Literal::Kind::Bool ? uint64_t(value.bool_value) : uint64_t(value.int_value);
	return made;
}

Value Checker::name(NodeIndex p_node) {
	const base::NameId name = name_at(p_node);
	if (const std::optional<uint32_t> number = find_local(name)) {
		const Flow::Local &at = flow_.locals[*number];
		settle(p_node, at.view, local_selections_[*number]);
		return { code_.atom(at.current), at.view };
	}
	const Selected selected = select(p_node, p_node, name, std::nullopt, false);
	if (const Value *value = std::get_if<Value>(&selected)) {
		return *value;
	}
	return refute(p_node, "Using " + spelled(name) + " as a value is not checked yet.");
}

Value Checker::unary(NodeIndex p_node) {
	const syntax::UnaryOp op = syntax::unary_operator(tree_, tokens_, p_node);
	const NodeIndex operand = tree_.slot(p_node, syntax::slot::Single::Value);
	if (op == syntax::UnaryOp::Negate && tree_.kind(operand) == NodeKind::Literal && tokens_.kind(tree_.begin_token(operand)) == syntax::TokenKind::Int) {
		const Value value = literal(operand, true);
		if (!is_error(value)) {
			settle(p_node, *value.type);
		}
		return value;
	}
	const Value value = value_of(operand);
	if (is_error(value)) {
		return absorb(p_node, *value.type);
	}
	const std::string operand_text = row_text(*value.type);
	const ops::Operator *row = ops::find_operator(unary_symbol(op), { operand_text });
	if (!row) {
		return refute(p_node, "The operator " + std::string(tokens_.text(tree_.begin_token(p_node))) + " is not defined for " + display(*value.type) + ".");
	}
	const std::optional<types::TypeId> result = row_type(row->result);
	if (!result) {
		return refute(p_node, std::string("An operator that gives ") + row->result + " is not checked yet.");
	}
	settle(p_node, *result, { Selection::Kind::Operator, {}, uint32_t(row - ops::OPERATORS) });
	Value made = { term(*row, { value }, site(p_node)), *result };
	made.constant = folded(*row, { value });
	return made;
}

Value Checker::binary(NodeIndex p_node) {
	const std::vector<NodeIndex> operands = parts(p_node);
	Value accumulated = value_of(operands[0]);
	for (size_t i = 1; i < operands.size(); i++) {
		const syntax::BinaryOp op = syntax::binary_operator_after(tree_, tokens_, p_node, operands[i - 1]);
		const char *symbol = binary_symbol(op);
		const Value right = value_of(operands[i]);
		if (!symbol) {
			accumulated = refute(operands[0], operands[i], "This operator is not checked yet.");
		} else if (op == syntax::BinaryOp::And || op == syntax::BinaryOp::Or) {
			// Short-circuit (ops.txt `and`, `or`; spec §8.2.1 降级第 4 项): the
			// right operand runs in one arm of a case on the left.
			const types::TypeId boolean = types_.builtin(types::BuiltinType::Bool);
			if (is_error(accumulated) || is_error(right)) {
				accumulated = absorb(operands[i], *(is_error(accumulated) ? accumulated : right).type, boolean);
			} else if (*accumulated.type != boolean || *right.type != boolean) {
				accumulated = refute(operands[0], operands[i], std::string("The operator ") + symbol + " takes two bools, not " + display(*accumulated.type) + " and " + display(*right.type) + ".");
			} else {
				k::Literal constant;
				constant.kind = k::Literal::Kind::Bool;
				constant.bool_value = op == syntax::BinaryOp::Or;
				const NodeId other = code_.atom(constant);
				const bool is_and = op == syntax::BinaryOp::And;
				// Only the arm the left operand takes runs (spec §3.6.3 第 1
				// 项): `true or x` and `false and x` are the left's value
				// whatever x would give, the others x's.
				std::optional<uint64_t> value;
				if (accumulated.constant) {
					value = (*accumulated.constant != 0) != is_and ? accumulated.constant : right.constant;
				}
				accumulated = { code_.case_of(accumulated.node, { { "false", {}, is_and ? other : right.node }, { "true", {}, is_and ? right.node : other } }), boolean };
				accumulated.constant = value;
			}
		} else {
			accumulated = operate(symbol, accumulated, right, operands[0], operands[i], site(p_node, uint32_t(i - 1)));
		}
	}
	if (!is_error(accumulated)) {
		settle(p_node, *accumulated.type);
	}
	return accumulated;
}

Value Checker::operate(const char *p_symbol, const Value &p_left, const Value &p_right, NodeIndex p_first, NodeIndex p_last, const k::Site &p_where) {
	if (is_error(p_left)) {
		return absorb(p_last, *p_left.type);
	}
	if (is_error(p_right)) {
		return absorb(p_last, *p_right.type);
	}
	const std::string left = row_text(*p_left.type);
	const std::string right = row_text(*p_right.type);
	const ops::Operator *row = ops::find_operator(p_symbol, { left, right });
	if (!row || !row->terms) {
		return refute(p_first, p_last, std::string("The operator ") + p_symbol + " is not defined for " + display(*p_left.type) + " and " + display(*p_right.type) + ".");
	}
	const std::optional<types::TypeId> result = row_type(row->result);
	if (!result) {
		return refute(p_first, p_last, std::string("An operator that gives ") + row->result + " is not checked yet.");
	}
	Value made = { term(*row, { p_left, p_right }, p_where), *result };
	made.constant = folded(*row, { p_left, p_right });
	return made;
}

NodeId Checker::term(const ops::Operator &p_row, const std::vector<Value> &p_operands, k::Site p_site) {
	// The operands run left to right before the term (spec §8.2.1; ops.txt).
	// A literal or a variable does nothing when it runs, so only the others
	// keep their order: where the term takes those in another order, or one
	// twice, it takes them through variables bound in order.
	const auto atom_operand = [&](uint32_t p_operand) { return is_atom(p_operands[p_operand].node); };
	std::vector<uint32_t> order;
	for (uint32_t i = 0; i < p_row.term_count; i++) {
		if (p_row.terms[i].kind == ops::Term::Kind::OPERAND && !atom_operand(p_row.terms[i].index)) {
			order.push_back(p_row.terms[i].index);
		}
	}
	uint32_t effects = 0;
	for (uint32_t i = 0; i < p_operands.size(); i++) {
		effects += atom_operand(i) ? 0 : 1;
	}
	bool in_order = order.size() == effects;
	for (uint32_t i = 1; in_order && i < order.size(); i++) {
		in_order = order[i - 1] < order[i];
	}
	std::vector<std::optional<k::Var>> bound(p_operands.size());
	for (uint32_t i = 0; !in_order && i < p_operands.size(); i++) {
		if (!atom_operand(i)) {
			bound[i] = code_.new_var({}, lang(*p_operands[i].type));
		}
	}
	const ops::Term *at = p_row.terms;
	std::vector<bool> used(p_operands.size(), false);
	std::function<NodeId()> build = [&]() -> NodeId {
		const ops::Term &t = *at++;
		if (t.kind == ops::Term::Kind::OPERAND) {
			if (bound[t.index]) {
				return code_.atom(*bound[t.index]);
			}
			// A node is used once: an atom taken again is written again.
			const NodeId operand = p_operands[t.index].node;
			const bool again = used[t.index];
			used[t.index] = true;
			return again ? copy(operand) : operand;
		}
		std::vector<NodeId> args;
		for (uint32_t i = 0; i < t.arity; i++) {
			args.push_back(build());
		}
		return code_.op({ k::OpKind::Prim, t.index }, args, p_site);
	};
	NodeId result = build();
	for (size_t i = bound.size(); i-- > 0;) {
		if (bound[i]) {
			result = code_.let({ *bound[i] }, p_operands[i].node, result);
		}
	}
	return result;
}

NodeId Checker::checked_direct(uint32_t p_callee, const types::ClassRef &p_owner, const std::vector<NodeId> &p_operands, k::Site p_site) {
	// The binding that the receiver carries (spec §8.2.2), of the owner's own
	// family: a view as an engine class would drop it.
	k::RowUse live;
	live.table = k::RowUse::Table::Storage;
	live.row = uint32_t(ops::find_storage("rt.binding_live[C]") - ops::STORAGES);
	live.arg.kind = k::StaticArg::Kind::Class;
	live.arg.decl = p_owner.script;
	live.types = { { 'C', lang(class_type(p_owner)) } };
	const NodeId alive = code_.op({ k::OpKind::Load, code_.use_row(live) }, { copy(p_operands[1]) }, p_site);
	k::RowUse fail;
	fail.table = k::RowUse::Table::Request;
	fail.row = uint32_t(ops::find_request("rt.fail[K]") - ops::REQUESTS);
	fail.arg.kind = k::StaticArg::Kind::Fault;
	fail.arg.index = uint32_t(ops::find_fault("BindingTerminated") - ops::FAULTS);
	k::Literal at;
	at.kind = k::Literal::Kind::Site;
	at.site = p_site;
	const NodeId fault = code_.op({ k::OpKind::Ask, code_.use_row(fail) }, { code_.atom(at) }, p_site);
	const NodeId failed = code_.fail(p_site, fault);
	const NodeId called = code_.op({ k::OpKind::Direct, p_callee }, p_operands, p_site);
	return code_.case_of(alive, { { "false", {}, failed }, { "true", {}, called } });
}

Value Checker::self_value(NodeIndex p_at) {
	if (!self_) {
		return refute(p_at, "There is no self here: the function is static.");
	}
	return { code_.atom(*self_), class_type(class_) };
}

Value Checker::receiver(const std::optional<Value> &p_receiver, types::TypeId p_target, NodeIndex p_at, k::Site p_site) {
	const Value value = p_receiver ? *p_receiver : self_value(p_at);
	if (is_error(value) || *value.type == p_target) {
		return value;
	}
	const std::optional<bool> keeps = ask(decls_.keeps_value(*value.type, p_target));
	if (!keeps || !*keeps) {
		return refute(p_at, display(*value.type) + " is not a " + display(p_target) + ".");
	}
	// A value-keeping upcast (spec §2.6.2 第 3 项), explicit in Core-E, at the
	// site of the operation that takes it.
	return { code_.op({ k::OpKind::View, lang(p_target).index }, { value.node }, p_site), p_target };
}

Value Checker::convert(NodeIndex p_node, Value p_value, types::TypeId p_target) {
	if (is_error(p_value) || types_.is_error(p_target) || *p_value.type == p_target) {
		return p_value;
	}
	if (is_void(*p_value.type)) {
		return refute(p_node, "This expression gives no value.");
	}
	const std::optional<std::optional<types::TypeId>> converted = ask(decls_.converts(*p_value.type, p_target));
	if (!converted || !*converted) {
		return refute(p_node, "A value of type " + display(*p_value.type) + " cannot be used as " + display(p_target) + ".");
	}
	const std::optional<bool> keeps = ask(decls_.keeps_value(*p_value.type, p_target));
	if (!keeps || !*keeps) {
		return refute(p_node, "Converting " + display(*p_value.type) + " to " + display(p_target) + " is not checked yet.");
	}
	round_->convert(local(p_node), *p_value.type, { Conversion::Kind::Upcast, p_value.type, p_target });
	return { code_.op({ k::OpKind::View, lang(p_target).index }, { p_value.node }, site(p_node)), p_target };
}

NodeId Checker::storage_op(k::OpKind p_kind, const Member &p_member, std::vector<NodeId> p_operands, k::Site p_site) {
	k::RowUse use;
	use.table = k::RowUse::Table::Storage;
	use.row = uint32_t(ops::find_storage("member[C.s]") - ops::STORAGES);
	use.arg.kind = k::StaticArg::Kind::Member;
	use.arg.decl = p_member.decl;
	use.types = { { 'C', lang(class_type(p_member.owner)) }, { 'T', lang(*p_member.type) } };
	return code_.op({ p_kind, code_.use_row(use) }, p_operands, p_site);
}

Value Checker::load_member(NodeIndex p_first, NodeIndex p_last, const Member &p_member, const std::optional<Value> &p_receiver) {
	if (p_member.kind != Member::Kind::Var || !p_member.backing_slot || p_member.is_static || !p_member.type) {
		return refute(p_last, "Reading this member is not checked yet.");
	}
	if (types_.is_error(*p_member.type)) {
		// The declaration's error, reported there.
		return absorb(p_last, *p_member.type);
	}
	const Value from = receiver(p_receiver, class_type(p_member.owner), p_first, site(p_last));
	if (is_error(from)) {
		return absorb(p_last, *from.type);
	}
	settle(p_last, *p_member.type, { Selection::Kind::Member, p_member.decl });
	// The slot's content, its type (decision D7 of the interface note): the
	// lowering checks that the slot is set (ops.txt `empty SlotEmpty`).
	return { storage_op(k::OpKind::Load, p_member, { from.node }, site(p_last)), *p_member.type };
}

Selected Checker::select(NodeIndex p_first, NodeIndex p_name, base::NameId p_member, const std::optional<Value> &p_receiver, bool p_called) {
	if (!p_member.is_valid()) {
		// A member link without its name: the parser's error.
		return unread(p_name);
	}
	std::optional<Member> member;
	if (p_receiver) {
		const types::TypeId type = *p_receiver->type;
		if (types_.kind(type) == types::TypeKind::Task) {
			const ops::Method *method = ops::find_method("Task", tables_.names.text(p_member));
			if (!method) {
				return refute(p_name, display(type) + " has no method " + spelled(p_member) + " that is checked yet.");
			}
			Callee callee;
			callee.kind = Callee::Kind::TaskMethod;
			callee.task_method = method;
			callee.receiver = p_receiver;
			callee.name = p_member;
			return callee;
		}
		if (types_.kind(type) != types::TypeKind::Class) {
			return refute(p_name, "The members of " + display(type) + " are not checked yet.");
		}
		member = member_of(types_.class_of(type), p_member);
		if (!member) {
			return refute(p_name, display(type) + " has no member " + spelled(p_member) + ".");
		}
	} else {
		// A direct call of a utility function's name calls the utility function
		// (spec §2.3 第 3 项); any other use looks along the class chain first.
		std::optional<Global> global;
		const auto ask_global = [&]() {
			const std::optional<std::optional<Global>> found = ask(decls_.global(p_member));
			global = found ? *found : std::nullopt;
		};
		if (p_called) {
			ask_global();
			if (global && global->kind == Global::Kind::Utility) {
				return refute(p_name, "Calling the utility function " + spelled(p_member) + " is not checked yet.");
			}
		}
		member = member_of(class_, p_member);
		if (!member) {
			if (!p_called) {
				ask_global();
			}
			if (global) {
				return refute(p_name, (global->kind == Global::Kind::Utility ? "Using the utility function " : "Using the class ") + spelled(p_member) + " as a value is not checked yet.");
			}
			return refute(p_name, spelled(p_member) + " is not declared.");
		}
	}
	Callee callee;
	callee.member = member;
	callee.receiver = p_receiver;
	callee.name = p_member;
	switch (member->kind) {
		case Member::Kind::Var:
			return load_member(p_first, p_name, *member, p_receiver);
		case Member::Kind::Method:
			callee.kind = Callee::Kind::Method;
			break;
		case Member::Kind::EngineMethod:
			callee.kind = Callee::Kind::EngineMethod;
			break;
		case Member::Kind::EngineSignal:
			callee.kind = Callee::Kind::EngineSignal;
			break;
		default:
			return refute(p_name, "Using " + spelled(p_member) + " is not checked yet.");
	}
	if (!p_called && callee.kind != Callee::Kind::EngineSignal) {
		return refute(p_name, "A method as a value is not checked yet.");
	}
	return callee;
}

Value Checker::chain(NodeIndex p_node, std::optional<Callee> *r_signal) {
	const std::vector<NodeIndex> links = parts(p_node);
	std::optional<Callee> pending;
	Value current;
	size_t at = 1;
	const NodeIndex base = links[0];
	if (tree_.kind(base) == NodeKind::Name && links.size() > 1 && tree_.kind(links[1]) == NodeKind::CallLink && !find_local(name_at(base))) {
		Selected selected = select(base, base, name_at(base), std::nullopt, true);
		if (Value *value = std::get_if<Value>(&selected)) {
			current = *value;
		} else {
			pending = std::get<Callee>(std::move(selected));
		}
	} else {
		current = value_of(base);
	}
	for (; at < links.size(); at++) {
		const NodeIndex link = links[at];
		const NodeKind kind = tree_.kind(link);
		if (kind == NodeKind::CallLink) {
			if (pending) {
				current = call(*pending, base, link);
				pending.reset();
			} else if (is_error(current)) {
				current = absorb(link, *current.type);
			} else {
				current = refute(base, link, "This value cannot be called.");
			}
		} else if (kind == NodeKind::MemberLink) {
			if (pending) {
				current = refute(base, link, "A method or signal as a value is not checked yet.");
				pending.reset();
				continue;
			}
			if (is_error(current)) {
				current = absorb(link, *current.type);
				continue;
			}
			const bool called = at + 1 < links.size() && tree_.kind(links[at + 1]) == NodeKind::CallLink;
			Selected selected = select(base, link, name_at(link), current, called);
			if (Value *value = std::get_if<Value>(&selected)) {
				current = *value;
			} else {
				pending = std::get<Callee>(std::move(selected));
			}
		} else {
			current = refute(base, link, "This link is not checked yet.");
			pending.reset();
		}
	}
	if (pending) {
		if (r_signal && pending->kind == Callee::Kind::EngineSignal) {
			*r_signal = pending;
			return {};
		}
		return refute(p_node, "A signal is awaited, not used as a value; using it so is not checked yet.");
	}
	if (!is_error(current)) {
		settle(p_node, *current.type);
	}
	return current;
}

Value Checker::call(const Callee &p_callee, NodeIndex p_first, NodeIndex p_link) {
	std::vector<NodeIndex> arguments;
	for (NodeIndex argument : parts(p_link)) {
		if (tree_.kind(argument) == NodeKind::Missing) {
			// An argument the parser found missing: what the call has is unknown.
			return unread(argument);
		}
		if (tree_.kind(argument) == NodeKind::NamedArg) {
			return refute(argument, "Named arguments are not checked yet.");
		}
		arguments.push_back(argument);
	}
	const k::Site where = site(p_link);
	if (p_callee.kind == Callee::Kind::TaskMethod) {
		const ops::Method &method = *p_callee.task_method;
		std::vector<types::TypeId> params;
		for (uint32_t i = 0; i < method.param_count; i++) {
			if (const std::optional<types::TypeId> param = row_type(method.params[i])) {
				params.push_back(*param);
			}
		}
		const std::optional<types::TypeId> result = row_type(method.result);
		if (!result || params.size() != method.param_count) {
			return refute(p_first, p_link, "Calling " + spelled(p_callee.name) + " is not checked yet: the operation table gives it a type the first step does not check.");
		}
		if (arguments.size() != method.param_count) {
			return refute(p_first, p_link, "This method takes " + std::to_string(method.param_count) + " arguments.");
		}
		const ops::Request &request = ops::REQUESTS[method.request];
		std::vector<NodeId> operands;
		std::vector<k::Binding> bound;
		for (uint32_t i = 0; i < method.arg_count; i++) {
			const ops::MethodArg &arg = method.args[i];
			Value value;
			if (arg.kind == ops::MethodArg::Kind::LEXICAL_SELF) {
				// Spec §3.4.2: `.detach()` needs a lexical self.
				value = self_value(p_link);
			} else if (arg.index == 0) {
				value = *p_callee.receiver;
			} else {
				value = convert(arguments[arg.index - 1], value_of(arguments[arg.index - 1]), params[arg.index - 1]);
			}
			if (is_error(value)) {
				return absorb(p_link, *value.type);
			}
			unify(request.args[i], *value.type, bound);
			if (arg.kind == ops::MethodArg::Kind::LEXICAL_SELF) {
				bound.back().ty = self_ty(code_, *value.type, holds(*value.type));
			}
			const ops::TypeTerm &form = *ops::find_type_form(request.args[i])->terms;
			if (form.kind == ops::TypeTerm::Kind::NAME && !form.arity && std::string_view(form.name) == "Task" && types_.kind(*value.type) == types::TypeKind::Task) {
				// The row takes a task whose result it does not name.
				value.node = code_.op({ k::OpKind::View, special(k::TyKind::Task).index }, { value.node }, where);
			}
			operands.push_back(value.node);
		}
		k::RowUse use;
		use.table = k::RowUse::Table::Request;
		use.row = method.request;
		use.types = bound;
		settle(p_link, *result, { Selection::Kind::TaskMethod, {}, method.request });
		return { code_.op({ k::OpKind::Ask, code_.use_row(use) }, operands, where), *result };
	}
	if (p_callee.kind == Callee::Kind::EngineSignal) {
		return refute(p_first, p_link, "A signal cannot be called.");
	}
	const Member &member = *p_callee.member;
	const Signature &signature = member.signature;
	if (member.kind == Member::Kind::EngineMethod && !member.call_gap.empty()) {
		return refute(p_first, p_link, "Calling " + spelled(p_callee.name) + " is not checked yet: " + member.call_gap + ".");
	}
	if (signature.is_static) {
		return refute(p_first, p_link, "Calling a static function is not checked yet.");
	}
	for (const Param &param : signature.params) {
		if (types_.is_error(param.type)) {
			// The declaration's error, reported there.
			return absorb(p_link, param.type);
		}
	}
	if (types_.is_error(*signature.result)) {
		return absorb(p_link, *signature.result);
	}
	if (signature.rest) {
		return refute(p_first, p_link, "Calling a function that takes a rest parameter is not checked yet.");
	}
	if (arguments.size() > signature.params.size() && !signature.rest) {
		return refute(p_first, p_link, "Too many arguments: " + spelled(p_callee.name) + " takes " + std::to_string(signature.params.size()) + ".");
	}
	if (arguments.size() < signature.params.size()) {
		const bool defaults = !signature.params[arguments.size()].optional;
		return refute(p_first, p_link, defaults ? "Too few arguments: " + spelled(p_callee.name) + " takes " + std::to_string(signature.params.size()) + "." : "Leaving out arguments that have defaults is not checked yet.");
	}
	const types::TypeId owner = class_type(member.owner);
	const Value from = receiver(p_callee.receiver, owner, p_first, where);
	if (is_error(from)) {
		return absorb(p_link, *from.type);
	}
	if (member.kind == Member::Kind::Method && signature.is_async) {
		if (!arguments.empty()) {
			return refute(p_first, p_link, "Starting an async function with arguments is not checked yet.");
		}
		k::RowUse use;
		use.table = k::RowUse::Table::Request;
		use.row = uint32_t(ops::find_request("task.start[E]") - ops::REQUESTS);
		use.arg.kind = k::StaticArg::Kind::Entry;
		use.arg.entry = { member.decl, k::EntryRef::Role::Body };
		use.types = { { 'C', self_ty(code_, owner, holds(owner)) }, { 'R', lang(*signature.result) } };
		// The task's holding is released by its row (ops.txt holds Task).
		k::RowUse release;
		release.table = k::RowUse::Table::Request;
		release.row = ops::find_holding("Task")->release;
		code_.use_row(release);
		const types::TypeId task = types_.task(*signature.result);
		settle(p_link, task, { Selection::Kind::Method, member.decl });
		return { code_.op({ k::OpKind::Ask, code_.use_row(use) }, { code_.atom(*ctx_), from.node }, where), task };
	}
	// A script function's call checks the receiver's binding once the
	// receiver and the arguments have run (checked_direct), so those are
	// bound to variables in order where they do anything.
	const bool direct = member.kind == Member::Kind::Method;
	std::vector<std::pair<k::Var, NodeId>> bound;
	const auto operand = [&](const Value &p_value) {
		if (!direct || is_atom(p_value.node)) {
			return p_value.node;
		}
		const k::Var var = code_.new_var({}, lang(*p_value.type));
		bound.emplace_back(var, p_value.node);
		return code_.atom(var);
	};
	std::vector<NodeId> operands;
	if (direct) {
		operands.push_back(code_.atom(*ctx_));
	}
	operands.push_back(operand(from));
	for (size_t i = 0; i < arguments.size(); i++) {
		const Value value = convert(arguments[i], value_of(arguments[i]), signature.params[i].type);
		if (is_error(value)) {
			return absorb(p_link, *value.type);
		}
		// The callee takes the holding, so the caller would have to pass a copy
		// and keep its own to the end of the statement (spec §4.3.1 第 1 点).
		if (direct && holds(*value.type)) {
			return refute(arguments[i], "Passing a RefCounted object or a task to a script's function is not checked yet.");
		}
		operands.push_back(operand(value));
	}
	const types::TypeId result = *signature.result;
	if (direct) {
		settle(p_link, result, { Selection::Kind::Method, member.decl });
		NodeId called = checked_direct(code_.use_callee({ member.decl, k::EntryRef::Role::Body }), member.owner, operands, where);
		for (auto at = bound.rbegin(); at != bound.rend(); ++at) {
			called = code_.let({ at->first }, at->second, called);
		}
		return { called, result };
	}
	// An engine method: its request row by the rule of ops::ENGINE_CALL.
	k::RowUse use;
	use.table = k::RowUse::Table::Engine;
	k::EngineRow &row = use.engine;
	row.cls = member.owner.engine;
	row.method = p_callee.name;
	row.hash = member.hash;
	row.params.push_back(lang(owner));
	for (const Param &param : signature.params) {
		row.params.push_back(lang(param.type));
	}
	if (!is_void(result)) {
		// An object result is written as its class; the rule adds `?` or the
		// null reply (ops::engine_sigma_line).
		row.result = lang(types_.kind(result) == types::TypeKind::Option ? types_.child(result, 0) : result);
		row.non_null = member.non_null;
	}
	Selection selection;
	selection.kind = Selection::Kind::EngineMethod;
	selection.engine_class = member.owner.engine;
	selection.engine_name = p_callee.name;
	settle(p_link, result, selection);
	return { code_.op({ k::OpKind::Ask, code_.use_row(use) }, operands, where), result };
}

Value Checker::await_of(NodeIndex p_node) {
	const NodeIndex operand = tree_.slot(p_node, syntax::slot::Single::Value);
	if (!is_async_) {
		return refute(p_node, "await is only allowed in an async function.");
	}
	std::optional<Callee> signal;
	Value value;
	if (tree_.kind(operand) == NodeKind::PostfixChain) {
		value = chain(operand, &signal);
	} else if (tree_.kind(operand) == NodeKind::Name && !find_local(name_at(operand))) {
		Selected selected = select(operand, operand, name_at(operand), std::nullopt, false);
		if (Value *direct = std::get_if<Value>(&selected)) {
			value = *direct;
		} else {
			signal = std::get<Callee>(std::move(selected));
		}
	} else {
		value = value_of(operand);
	}
	if (!signal) {
		if (is_error(value)) {
			return absorb(p_node, *value.type);
		}
		return refute(p_node, types_.kind(*value.type) == types::TypeKind::Task ? "Waiting for a task is not checked yet." : "A value of type " + display(*value.type) + " cannot be awaited.");
	}
	uint32_t count = 0;
	const types::TypeId *params = types_.children(*signal->member->type, count);
	if (count > 1) {
		return refute(p_node, "Waiting for a signal of several arguments is not checked yet.");
	}
	if (count == 1 && !first_step_type(types_, params[0])) {
		return refute(p_node, "Waiting for a signal that gives " + display(params[0]) + " is not checked yet.");
	}
	const types::TypeId object = class_type(types::ClassRef::of_engine(tables_.names.intern("Object")));
	const Value source = receiver(signal->receiver, object, operand, site(operand));
	if (is_error(source)) {
		return absorb(p_node, *source.type);
	}
	// What the wait gives: nothing for a signal without arguments, else its
	// one argument (spec §3.4.3).
	const types::TypeId result = count == 0 ? types_.void_type() : params[0];
	k::RowUse use;
	use.table = k::RowUse::Table::Request;
	use.row = uint32_t(ops::find_request("task.wait_signal[S]") - ops::REQUESTS);
	use.arg.kind = k::StaticArg::Kind::EngineSignal;
	use.arg.engine_class = signal->member->owner.engine;
	use.arg.engine_name = signal->name;
	use.types = { { 'P', count == 0 ? special(k::TyKind::Tuple) : lang(result) } };
	Selection selection;
	selection.kind = Selection::Kind::EngineSignal;
	selection.engine_class = signal->member->owner.engine;
	selection.engine_name = signal->name;
	settle(operand, result, selection);
	settle(p_node, result);
	const NodeId ticket = code_.op({ k::OpKind::Ask, code_.use_row(use) }, { source.node }, site(operand));
	// A wait resumes with the ticket's payload: () for a signal without
	// arguments, which the statement drops (spec §8.2.1 await).
	return { code_.await_ticket(ticket, site(p_node)), result, count == 0 };
}

} // namespace

CheckOutcome check_body(const BodyInput &p_input, Declarations &p_declarations, types::TypeTable &p_types, base::ProjectTables &p_tables) {
	RecordingDeclarations recording(p_declarations, p_types, p_tables);
	const outline::BodyRef &body = p_input.outline->bodies[p_input.body];
	const outline::Decl &decl = p_input.outline->decls[p_input.outline->find(body.id.owner)];
	k::EntryRef ref = { body.id.owner, k::EntryRef::Role::Body };
	k::ContractSpec contract;
	if (body.id.role == base::BodyRole::Initializer) {
		ref.role = k::EntryRef::Role::Initializer;
	} else if (decl.flags & outline::ASYNC) {
		// A task body: run(t), final (spec §8.2.1 return and exits).
		contract.accepts = k::ContractSpec::Accepts::Run;
		contract.final = true;
		contract.counts_layer = false;
	}
	std::vector<base::BodyId> ids;
	base::FingerprintBuilder fingerprint;
	for (const outline::BodyRef *part : entry_bodies(*p_input.outline, p_input.body)) {
		ids.push_back(part->id);
		fingerprint.add(part->fingerprint);
	}
	k::Builder code(ref, contract, ids);
	Checker checker(p_input, recording, p_types, p_tables, code);
	const NodeId root = checker.run();
	if (checker.waiting()) {
		return *checker.waiting();
	}
	CheckedBody checked{ body.id, {}, std::move(code).finish(root), std::move(checker.facts()), {}, recording.take() };
	for (const base::Diagnostic &diagnostic : checker.diagnostics()) {
		checked.diagnostics.push_back(checker.place(diagnostic));
	}
	std::stable_sort(checked.diagnostics.begin(), checked.diagnostics.end(), [](const BodyDiagnostic &p_a, const BodyDiagnostic &p_b) {
		return std::tie(p_a.body, p_a.first_token, p_a.end_token, p_a.message) < std::tie(p_b.body, p_b.first_token, p_b.end_token, p_b.message);
	});
	fingerprint.add_u8(uint8_t(p_input.mode));
	fingerprint.add(checked.deps.fingerprint);
	checked.fingerprint = fingerprint.finish();
	return checked;
}

std::variant<ClassEntries, Waiting> class_entries(const syntax::ParsedFile &p_file, const outline::Outline &p_outline, uint32_t p_class_decl, Declarations &p_declarations, types::TypeTable &p_types, base::ProjectTables &p_tables) {
	RecordingDeclarations recording(p_declarations, p_types, p_tables);
	const base::DeclId class_id = p_outline.decls[p_class_decl].id;
	const types::ClassRef cls = types::ClassRef::of_script(class_id);
	const types::TypeId self_type = p_types.class_type(cls);
	const std::vector<uint32_t> before = syntax_before(p_file.tokens);
	const base::NameId ctx_name = p_tables.names.intern("ctx");
	const base::NameId self_name = p_tables.names.intern("self");
	// An independent sync(i) (spec §5.3.1): final, no layer, no stop.
	k::ContractSpec independent;
	independent.accepts = k::ContractSpec::Accepts::Sync;
	independent.final = true;
	independent.counts_layer = false;
	independent.may_stop = false;
	ClassEntries result;
	std::optional<Waiting> waiting;
	const auto ask_member = [&](const types::ClassRef &p_class, base::NameId p_name) -> std::optional<Member> {
		Read<std::optional<Member>> read = recording.member(p_class, p_name);
		if (const Waiting *wait = std::get_if<Waiting>(&read)) {
			waiting = *wait;
			return std::nullopt;
		}
		return std::get<std::optional<Member>>(read);
	};
	const Read<ClassFacts> read_facts = recording.class_facts(cls);
	if (const Waiting *wait = std::get_if<Waiting>(&read_facts)) {
		return *wait;
	}
	const ClassFacts &facts = std::get<ClassFacts>(read_facts);
	// What is wrong with the class's declarations as entries need them,
	// reported at the declaration's name.
	base::DiagnosticSink sink;
	const FileNames names(p_tables);
	const auto at_name = [&](base::DeclId p_decl) -> base::Location {
		const syntax::NodeIndex node = p_outline.decls[p_outline.find(p_decl)].node;
		const syntax::TokenIndex token = syntax::name_token(p_file.tree, p_file.tokens, node);
		const base::Span span = token == syntax::NO_TOKEN ? p_file.tree.span(p_file.tokens, node) : base::Span{ p_file.tokens.offset(token), p_file.tokens.offset(token) + uint32_t(p_file.tokens.text(token).size()) };
		return { p_outline.file, p_file.text().fingerprint(), span };
	};
	const auto finish = [&]() -> std::variant<ClassEntries, Waiting> {
		if (waiting) {
			return *waiting;
		}
		result.diagnostics = sink.take();
		result.deps = recording.take();
		return std::move(result);
	};

	// The zero-argument creation (spec §5.1.2): each instance variable in
	// declaration order takes its initializer's value, or its type's default
	// (spec §2.2), straight into its slot; then `_init`.
	std::vector<uint32_t> members;
	for (uint32_t child : p_outline.children(p_class_decl)) {
		const outline::Decl &decl = p_outline.decls[child];
		if (decl.kind == base::DeclKind::Var && !(decl.flags & outline::STATIC)) {
			members.push_back(child);
		}
	}
	// Its sites are in the initializers it runs, which are its bodies.
	std::vector<const outline::BodyRef *> initializers(members.size(), nullptr);
	std::vector<base::BodyId> create_bodies;
	for (size_t m = 0; m < members.size(); m++) {
		const outline::Decl &decl = p_outline.decls[members[m]];
		for (uint32_t i = 0; i < decl.body_count; i++) {
			const outline::BodyRef &body = p_outline.bodies[decl.first_body + i];
			if (body.id.role == base::BodyRole::Initializer) {
				initializers[m] = &body;
				create_bodies.push_back(body.id);
			}
		}
	}
	k::Builder create({ class_id, k::EntryRef::Role::Create }, independent, create_bodies);
	const k::Var ctx = create.own_param(ctx_name, create.ty({ k::TyKind::Ctx, {}, {}, {} }));
	const k::Var self = create.own_param(self_name, self_ty(create, self_type, facts.holds));
	if (facts.refused) {
		// The class's error, reported at its extends: no entry of it is made.
		result.entries.push_back(std::move(create).finish(create.hole({ *p_types.reported(*facts.refused), k::Site::none() })));
		return finish();
	}
	Sequence steps;
	uint32_t initializer_index = 0;
	for (size_t m = 0; m < members.size(); m++) {
		const outline::Decl &decl = p_outline.decls[members[m]];
		const outline::BodyRef *initializer = initializers[m];
		const uint32_t body_index = initializer ? initializer_index++ : k::NONE;
		const std::optional<Member> member = ask_member(cls, decl.name);
		if (!member || !member->type) {
			continue;
		}
		k::Site where = k::Site::none();
		if (initializer) {
			where = { body_index };
		}
		if (p_types.is_error(*member->type)) {
			// The member's declaration is reported: what its slot holds is
			// unknown, and so is the creation.
			steps.steps.push_back({ {}, create.hole({ *p_types.reported(*member->type), where }) });
			continue;
		}
		NodeId value = k::NONE;
		if (initializer) {
			value = create.op({ k::OpKind::Direct, create.use_callee({ decl.id, k::EntryRef::Role::Initializer }) }, { create.atom(ctx), create.atom(self) }, where);
		}
		if (value == k::NONE) {
			const types::TypeKind kind = p_types.kind(*member->type);
			if (kind != types::TypeKind::Builtin || (p_types.builtin_of(*member->type) != types::BuiltinType::Int && p_types.builtin_of(*member->type) != types::BuiltinType::Bool)) {
				continue; // stays Empty: required, or a default not made yet
			}
			k::Literal zero;
			zero.kind = p_types.builtin_of(*member->type) == types::BuiltinType::Bool ? k::Literal::Kind::Bool : k::Literal::Kind::Int;
			value = create.atom(zero);
		}
		k::RowUse use;
		use.table = k::RowUse::Table::Storage;
		use.row = uint32_t(ops::find_storage("member[C.s]") - ops::STORAGES);
		use.arg.kind = k::StaticArg::Kind::Member;
		use.arg.decl = decl.id;
		k::TyNode content;
		content.language = *member->type;
		use.types = { { 'C', create.ty({ k::TyKind::Language, self_type, {}, {} }) }, { 'T', create.ty(content) } };
		steps.steps.push_back({ {}, create.op({ k::OpKind::SwapIn, create.use_row(use) }, { create.atom(self), value }, where) });
	}
	const base::NameId init_name = p_tables.names.intern("_init");
	const std::optional<Member> init = ask_member(cls, init_name);
	// The class's own `_init`, which the creation calls with no arguments
	// (spec §2.2: synchronous, not static, returning void; §5.1.2).
	std::optional<NodeId> init_call;
	if (init && init->kind == Member::Kind::Method && init->owner == cls) {
		const Signature &signature = init->signature;
		std::string wrong;
		if (signature.is_static) {
			wrong = "\"_init\" cannot be static.";
		} else if (signature.is_async) {
			wrong = "\"_init\" cannot be async.";
		} else if (!p_types.is_error(*signature.result) && p_types.kind(*signature.result) != types::TypeKind::Void) {
			wrong = "\"_init\" must return void.";
		} else if (!signature.params.empty()) {
			// Called with none, it takes its defaults, whose code the creation
			// does not run yet; a required one is the host's error to find.
			wrong = "An _init that takes parameters is not checked yet.";
		}
		if (!wrong.empty()) {
			init_call = create.hole({ sink.error(at_name(init->decl), wrong), k::Site::none() });
		} else if (p_types.is_error(*signature.result)) {
			init_call = create.hole({ *p_types.reported(*signature.result), k::Site::none() });
		} else {
			init_call = create.op({ k::OpKind::Direct, create.use_callee({ init->decl, k::EntryRef::Role::Body }) }, { create.atom(ctx), create.atom(self) }, k::Site::none());
		}
	}
	// Each step in its statement scope. A swap gives the slot's old content,
	// which the next step drops; the last step's is dropped here, as the body
	// gives none.
	std::vector<NodeId> scoped;
	for (size_t i = 0; i < steps.steps.size(); i++) {
		const bool last = i + 1 == steps.steps.size() && !init_call;
		scoped.push_back(create.scope(last ? create.seq(steps.steps[i].value, create.values({})) : steps.steps[i].value, k::ScopeKind::Statement));
	}
	if (init_call) {
		scoped.push_back(create.scope(*init_call, k::ScopeKind::Statement));
	}
	NodeId root = scoped.empty() ? create.values({}) : scoped.back();
	for (size_t i = scoped.size() - (scoped.empty() ? 0 : 1); i-- > 0;) {
		root = create.seq(scoped[i], root);
	}
	if (waiting) {
		return *waiting;
	}
	result.entries.push_back(std::move(create).finish(root));

	// Host bridges: the host enters a function that overrides an engine
	// virtual in its own sync(i) (spec §5.3.1 第 1 类所有者). An override is
	// synchronous and takes what the engine passes and gives what it takes
	// (spec §2.2, §6.2); the first step makes the bridge where its types are
	// the engine method's own.
	const types::ClassRef native = types::ClassRef::of_engine(facts.native_base);
	const auto shape = [&](const Signature &p_signature) {
		std::string text = "(";
		for (size_t i = 0; i < p_signature.params.size(); i++) {
			text += (i ? ", " : "") + p_types.display(p_signature.params[i].type, names);
		}
		return text + ") -> " + p_types.display(*p_signature.result, names);
	};
	for (uint32_t child : p_outline.children(p_class_decl)) {
		const outline::Decl &decl = p_outline.decls[child];
		if (decl.kind != base::DeclKind::Func || (decl.flags & outline::STATIC)) {
			continue;
		}
		const std::optional<Member> engine = ask_member(native, decl.name);
		const std::optional<Member> own = ask_member(cls, decl.name);
		if (!engine || engine->kind != Member::Kind::EngineMethod || !engine->is_virtual || !own || own->kind != Member::Kind::Method) {
			continue;
		}
		const Signature &mine = own->signature;
		const Signature &theirs = engine->signature;
		const std::string overridden = "the engine method " + std::string(p_tables.names.text(engine->owner.engine)) + "." + std::string(p_tables.names.text(decl.name)) + shape(theirs);
		std::optional<base::ErrorReported> failed;
		for (const Param &param : mine.params) {
			failed = !failed && p_types.is_error(param.type) ? p_types.reported(param.type) : failed;
		}
		failed = !failed && p_types.is_error(*mine.result) ? p_types.reported(*mine.result) : failed;
		if (!failed && mine.is_async) {
			failed = sink.error(at_name(decl.id), "\"" + std::string(p_tables.names.text(decl.name)) + "\" overrides " + overridden + ", so it cannot be async.");
		}
		if (!failed) {
			// Whether each type is the engine's (0), one the engine's converts
			// to by an upcast, which the spec allows (1), or neither (2).
			const auto against = [&](types::TypeId p_from, types::TypeId p_to) {
				if (p_from == p_to) {
					return 0;
				}
				const Read<bool> keeps = recording.keeps_value(p_from, p_to);
				return std::holds_alternative<bool>(keeps) && std::get<bool>(keeps) ? 1 : 2;
			};
			int fit = against(*theirs.result, *mine.result) == 0 ? 0 : against(*mine.result, *theirs.result);
			for (size_t i = 0; i < std::max(mine.params.size(), theirs.params.size()); i++) {
				if (i >= mine.params.size() || (i >= theirs.params.size() && !mine.params[i].optional)) {
					fit = 2;
				} else if (i >= theirs.params.size()) {
					fit = std::max(fit, 1);
				} else {
					fit = std::max(fit, against(theirs.params[i].type, mine.params[i].type));
				}
			}
			if (fit == 2) {
				failed = sink.error(at_name(decl.id), "\"" + std::string(p_tables.names.text(decl.name)) + "\" overrides " + overridden + " and must match it.");
			} else if (fit == 1) {
				failed = sink.error(at_name(decl.id), "An override whose parameters or result differ from " + overridden + " is not checked yet.");
			}
		}
		k::Builder bridge({ decl.id, k::EntryRef::Role::HostBridge }, independent, {});
		if (failed) {
			result.entries.push_back(std::move(bridge).finish(bridge.hole({ *failed, k::Site::none() })));
			continue;
		}
		std::vector<NodeId> operands = { bridge.atom(bridge.own_param(ctx_name, bridge.ty({ k::TyKind::Ctx, {}, {}, {} }))), bridge.atom(bridge.own_param(self_name, self_ty(bridge, self_type, facts.holds))) };
		for (const Param &param : own->signature.params) {
			k::TyNode type;
			type.language = param.type;
			operands.push_back(bridge.atom(bridge.param(param.name, bridge.ty(type))));
		}
		if (!p_types.is_error(*own->signature.result) && p_types.kind(*own->signature.result) != types::TypeKind::Void) {
			k::TyNode type;
			type.language = *own->signature.result;
			bridge.output(bridge.ty(type));
		}
		const NodeId called = bridge.op({ k::OpKind::Direct, bridge.use_callee({ decl.id, k::EntryRef::Role::Body }) }, operands, k::Site::none());
		result.entries.push_back(std::move(bridge).finish(called));
	}
	return finish();
}

} // namespace petrichor::compiler::body
