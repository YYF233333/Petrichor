#include "compiler/body/core_e.h"

#include "ops/ops.h"

#include <algorithm>
#include <cinttypes>
#include <cstdio>
#include <map>
#include <set>

namespace petrichor::compiler::body::core_e {

const char *form_keyword(Form p_form) {
#define PETRICHOR_CORE_E_FORM_KEYWORD(m_name, m_keyword) \
	case Form::m_name: \
		return m_keyword;
	switch (p_form) {
		PETRICHOR_CORE_E_FORMS(PETRICHOR_CORE_E_FORM_KEYWORD)
	}
#undef PETRICHOR_CORE_E_FORM_KEYWORD
	return "";
}

namespace {

bool same_ty(const TyNode &p_a, const TyNode &p_b) {
	return p_a.kind == p_b.kind && p_a.language == p_b.language && p_a.inner == p_b.inner && p_a.elements == p_b.elements;
}

uint32_t size32(size_t p_size) {
	return uint32_t(p_size);
}

} // namespace

Builder::Builder(EntryRef p_ref, ContractSpec p_contract, std::vector<base::BodyId> p_bodies) {
	head_.ref = p_ref;
	head_.contract = p_contract;
	head_.bodies = std::move(p_bodies);
}

Ty Builder::ty(const TyNode &p_node) {
	for (uint32_t i = 0; i < code_.types_.size(); i++) {
		if (same_ty(code_.types_[i], p_node)) {
			return { i };
		}
	}
	code_.types_.push_back(p_node);
	return { size32(code_.types_.size() - 1) };
}

Var Builder::param(base::NameId p_source, Ty p_ty) {
	const Var var = new_var(p_source, p_ty);
	head_.params.push_back(var);
	return var;
}

Var Builder::own_param(base::NameId p_name, Ty p_ty) {
	const Var var = param(p_name, p_ty);
	code_.vars_[var.index].bare = true;
	return var;
}

void Builder::output(Ty p_ty) {
	head_.outputs.push_back(p_ty);
}

Var Builder::new_var(base::NameId p_source, Ty p_ty) {
	code_.vars_.push_back({ p_source, false, p_ty });
	return { size32(code_.vars_.size() - 1) };
}

Label Builder::new_label(LabelKind p_kind) {
	code_.labels_.push_back(p_kind);
	return { size32(code_.labels_.size() - 1) };
}

uint32_t Builder::use_row(const RowUse &p_use) {
	code_.rows_.push_back(p_use);
	return size32(code_.rows_.size() - 1);
}

uint32_t Builder::use_callee(const EntryRef &p_callee) {
	for (uint32_t i = 0; i < code_.callees_.size(); i++) {
		if (code_.callees_[i].decl == p_callee.decl && code_.callees_[i].role == p_callee.role) {
			return i;
		}
	}
	code_.callees_.push_back(p_callee);
	return size32(code_.callees_.size() - 1);
}

NodeId Builder::atom(Var p_var) {
	code_.nodes_.push_back({ Form::Atom, p_var.index, 0, 0, NONE, NONE });
	return size32(code_.nodes_.size() - 1);
}

NodeId Builder::atom(const Literal &p_literal) {
	code_.literals_.push_back(p_literal);
	code_.nodes_.push_back({ Form::Atom, size32(code_.literals_.size() - 1), 1, 0, NONE, NONE });
	return size32(code_.nodes_.size() - 1);
}

namespace {

uint32_t push_list(std::vector<NodeId> &r_lists, const std::vector<NodeId> &p_items) {
	const uint32_t first = size32(r_lists.size());
	r_lists.insert(r_lists.end(), p_items.begin(), p_items.end());
	return first;
}

} // namespace

NodeId Builder::values(const std::vector<NodeId> &p_items) {
	const uint32_t first = push_list(code_.lists_, p_items);
	code_.nodes_.push_back({ Form::Values, first, size32(p_items.size()), 0, NONE, NONE });
	return size32(code_.nodes_.size() - 1);
}

NodeId Builder::let(const std::vector<Var> &p_binders, NodeId p_value, NodeId p_body) {
	const uint32_t first = size32(code_.binders_.size());
	code_.binders_.insert(code_.binders_.end(), p_binders.begin(), p_binders.end());
	code_.nodes_.push_back({ Form::Let, first, size32(p_binders.size()), p_value, p_body, NONE });
	return size32(code_.nodes_.size() - 1);
}

NodeId Builder::seq(NodeId p_first, NodeId p_second) {
	code_.nodes_.push_back({ Form::Seq, p_first, p_second, 0, NONE, NONE });
	return size32(code_.nodes_.size() - 1);
}

NodeId Builder::scope(NodeId p_inner, ScopeKind p_kind) {
	code_.nodes_.push_back({ Form::Scope, p_inner, uint32_t(p_kind), 0, NONE, NONE });
	return size32(code_.nodes_.size() - 1);
}

NodeId Builder::op(Op p_op, const std::vector<NodeId> &p_operands, Site p_site) {
	const uint32_t first = push_list(code_.lists_, p_operands);
	code_.ops_.push_back(p_op);
	code_.sites_.push_back(p_site);
	code_.nodes_.push_back({ Form::Op, first, size32(p_operands.size()), size32(code_.ops_.size() - 1), NONE, size32(code_.sites_.size() - 1) });
	return size32(code_.nodes_.size() - 1);
}

NodeId Builder::await_ticket(NodeId p_ticket, Site p_site) {
	code_.sites_.push_back(p_site);
	code_.nodes_.push_back({ Form::Await, p_ticket, 0, 0, NONE, size32(code_.sites_.size() - 1) });
	return size32(code_.nodes_.size() - 1);
}

NodeId Builder::case_of(NodeId p_scrutinee, const std::vector<ArmSpec> &p_arms) {
	const uint32_t first = size32(code_.arms_.size());
	for (const ArmSpec &arm : p_arms) {
		const uint32_t binder = size32(code_.binders_.size());
		code_.binders_.insert(code_.binders_.end(), arm.binders.begin(), arm.binders.end());
		code_.arms_.push_back({ arm.tag, binder, size32(arm.binders.size()), arm.body });
	}
	code_.nodes_.push_back({ Form::Case, p_scrutinee, first, size32(p_arms.size()), NONE, NONE });
	return size32(code_.nodes_.size() - 1);
}

NodeId Builder::join(const std::vector<DefSpec> &p_defs, NodeId p_first) {
	const uint32_t first = size32(code_.defs_.size());
	for (const DefSpec &def : p_defs) {
		const uint32_t param = size32(code_.params_.size());
		code_.params_.insert(code_.params_.end(), def.params.begin(), def.params.end());
		code_.defs_.push_back({ def.label, param, size32(def.params.size()), def.body });
	}
	code_.nodes_.push_back({ Form::Join, p_first, first, size32(p_defs.size()), NONE, NONE });
	return size32(code_.nodes_.size() - 1);
}

NodeId Builder::jump(Label p_label, const std::vector<NodeId> &p_arguments) {
	const uint32_t first = push_list(code_.lists_, p_arguments);
	code_.nodes_.push_back({ Form::Jump, p_label.index, first, size32(p_arguments.size()), NONE, NONE });
	return size32(code_.nodes_.size() - 1);
}

NodeId Builder::return_values(const std::vector<NodeId> &p_values) {
	const uint32_t first = push_list(code_.lists_, p_values);
	code_.nodes_.push_back({ Form::Return, first, size32(p_values.size()), 0, NONE, NONE });
	return size32(code_.nodes_.size() - 1);
}

NodeId Builder::fail(Site p_site, NodeId p_fault) {
	code_.sites_.push_back(p_site);
	code_.nodes_.push_back({ Form::Fail, p_fault, 0, 0, NONE, size32(code_.sites_.size() - 1) });
	return size32(code_.nodes_.size() - 1);
}

NodeId Builder::replace(Var p_var, NodeId p_value) {
	code_.nodes_.push_back({ Form::Replace, p_var.index, p_value, 0, NONE, NONE });
	return size32(code_.nodes_.size() - 1);
}

NodeId Builder::hole(Hole p_hole) {
	code_.holes_.push_back(p_hole);
	code_.nodes_.push_back({ Form::Hole, size32(code_.holes_.size() - 1), 0, 0, NONE, NONE });
	return size32(code_.nodes_.size() - 1);
}

Builder::Mark Builder::mark() const {
	Mark m;
	m.nodes = size32(code_.nodes_.size());
	m.lists = size32(code_.lists_.size());
	m.binders = size32(code_.binders_.size());
	m.arms = size32(code_.arms_.size());
	m.defs = size32(code_.defs_.size());
	m.params = size32(code_.params_.size());
	m.literals = size32(code_.literals_.size());
	m.ops = size32(code_.ops_.size());
	m.sites = size32(code_.sites_.size());
	m.vars = size32(code_.vars_.size());
	m.types = size32(code_.types_.size());
	m.rows = size32(code_.rows_.size());
	m.callees = size32(code_.callees_.size());
	m.holes = size32(code_.holes_.size());
	m.labels = size32(code_.labels_.size());
	return m;
}

namespace {

template <typename T>
void truncate(std::vector<T> &r_items, uint32_t p_size) {
	r_items.erase(r_items.begin() + p_size, r_items.end());
}

} // namespace

void Builder::rewind(const Mark &p_mark) {
	code_.nodes_.resize(p_mark.nodes);
	code_.lists_.resize(p_mark.lists);
	code_.binders_.resize(p_mark.binders);
	code_.arms_.resize(p_mark.arms);
	code_.defs_.resize(p_mark.defs);
	code_.params_.resize(p_mark.params);
	truncate(code_.literals_, p_mark.literals);
	code_.ops_.resize(p_mark.ops);
	code_.sites_.resize(p_mark.sites);
	truncate(code_.vars_, p_mark.vars);
	truncate(code_.types_, p_mark.types);
	truncate(code_.rows_, p_mark.rows);
	code_.callees_.resize(p_mark.callees);
	truncate(code_.holes_, p_mark.holes);
	code_.labels_.resize(p_mark.labels);
}

void children_of(const Code &p_code, const Node &p_node, std::vector<NodeId> &r_children) {
	r_children.clear();
	const auto list = [&](uint32_t p_first, uint32_t p_count) {
		for (uint32_t i = 0; i < p_count; i++) {
			r_children.push_back(p_code.lists()[p_first + i]);
		}
	};
	switch (p_node.form) {
		case Form::Atom:
		case Form::Hole:
			break;
		case Form::Values:
		case Form::Op:
		case Form::Return:
			list(p_node.a, p_node.b);
			break;
		case Form::Jump:
			list(p_node.b, p_node.c);
			break;
		case Form::Let:
			r_children.push_back(p_node.c);
			r_children.push_back(p_node.body);
			break;
		case Form::Seq:
			r_children.push_back(p_node.a);
			r_children.push_back(p_node.b);
			break;
		case Form::Scope:
		case Form::Await:
		case Form::Fail:
			r_children.push_back(p_node.a);
			break;
		case Form::Replace:
			r_children.push_back(p_node.b);
			break;
		case Form::Case:
			r_children.push_back(p_node.a);
			for (uint32_t i = 0; i < p_node.c; i++) {
				r_children.push_back(p_code.arms()[p_node.b + i].body);
			}
			break;
		case Form::Join:
			for (uint32_t i = 0; i < p_node.c; i++) {
				r_children.push_back(p_code.defs()[p_node.b + i].body);
			}
			r_children.push_back(p_node.a);
			break;
	}
}

std::variant<Entry, RecoveredEntry> Builder::finish(NodeId p_root) && {
	// Which nodes the root reaches. Children are made before their parents, so
	// one pass from the root downwards in falling index order marks them all.
	std::vector<bool> reached(code_.nodes_.size(), false);
	reached[p_root] = true;
	std::vector<NodeId> children;
	bool has_hole = false;
	for (uint32_t i = p_root + 1; i-- > 0;) {
		if (!reached[i]) {
			continue;
		}
		const Node &node = code_.nodes_[i];
		has_hole = has_hole || node.form == Form::Hole;
		children_of(code_, node, children);
		for (NodeId child : children) {
			reached[child] = true;
		}
	}
	// Keep only those, in the same order: children still come first.
	std::vector<NodeId> renumber(code_.nodes_.size(), NONE);
	Code kept;
	kept.literals_ = std::move(code_.literals_);
	kept.ops_ = std::move(code_.ops_);
	kept.sites_ = std::move(code_.sites_);
	kept.vars_ = std::move(code_.vars_);
	kept.types_ = std::move(code_.types_);
	kept.rows_ = std::move(code_.rows_);
	kept.callees_ = std::move(code_.callees_);
	kept.holes_ = std::move(code_.holes_);
	kept.labels_ = std::move(code_.labels_);
	const auto list = [&](uint32_t p_first, uint32_t p_count) {
		const uint32_t first = size32(kept.lists_.size());
		for (uint32_t i = 0; i < p_count; i++) {
			kept.lists_.push_back(renumber[code_.lists_[p_first + i]]);
		}
		return first;
	};
	for (uint32_t i = 0; i <= p_root; i++) {
		if (!reached[i]) {
			continue;
		}
		Node node = code_.nodes_[i];
		switch (node.form) {
			case Form::Atom:
			case Form::Hole:
				break;
			case Form::Values:
			case Form::Op:
			case Form::Return:
				node.a = list(node.a, node.b);
				break;
			case Form::Jump:
				node.b = list(node.b, node.c);
				break;
			case Form::Let: {
				const uint32_t first = size32(kept.binders_.size());
				kept.binders_.insert(kept.binders_.end(), code_.binders_.begin() + node.a, code_.binders_.begin() + node.a + node.b);
				node.a = first;
				node.c = renumber[node.c];
				node.body = renumber[node.body];
			} break;
			case Form::Seq:
				node.a = renumber[node.a];
				node.b = renumber[node.b];
				break;
			case Form::Scope:
			case Form::Await:
			case Form::Fail:
				node.a = renumber[node.a];
				break;
			case Form::Replace:
				node.b = renumber[node.b];
				break;
			case Form::Case: {
				node.a = renumber[node.a];
				const uint32_t first = size32(kept.arms_.size());
				for (uint32_t k = 0; k < node.c; k++) {
					Arm arm = code_.arms_[node.b + k];
					const uint32_t binder = size32(kept.binders_.size());
					kept.binders_.insert(kept.binders_.end(), code_.binders_.begin() + arm.first_binder, code_.binders_.begin() + arm.first_binder + arm.binder_count);
					arm.first_binder = binder;
					arm.body = renumber[arm.body];
					kept.arms_.push_back(std::move(arm));
				}
				node.b = first;
			} break;
			case Form::Join: {
				node.a = renumber[node.a];
				const uint32_t first = size32(kept.defs_.size());
				for (uint32_t k = 0; k < node.c; k++) {
					JoinDef def = code_.defs_[node.b + k];
					const uint32_t param = size32(kept.params_.size());
					kept.params_.insert(kept.params_.end(), code_.params_.begin() + def.first_param, code_.params_.begin() + def.first_param + def.param_count);
					def.first_param = param;
					def.body = renumber[def.body];
					kept.defs_.push_back(def);
				}
				node.b = first;
			} break;
		}
		renumber[i] = size32(kept.nodes_.size());
		kept.nodes_.push_back(node);
	}
	const NodeId root = renumber[p_root];
	if (has_hole) {
		return RecoveredEntry(std::move(head_), std::move(kept), root);
	}
	return Entry(std::move(head_), std::move(kept), root, NoHoles());
}

// The printer.
namespace {

const char *const INDENT = "    ";

std::string indent(uint32_t p_level) {
	std::string text;
	for (uint32_t i = 0; i < p_level; i++) {
		text += INDENT;
	}
	return text;
}

std::string commas(const std::vector<std::string> &p_items) {
	std::string text;
	for (size_t i = 0; i < p_items.size(); i++) {
		text += (i ? ", " : "") + p_items[i];
	}
	return text;
}

// CoreK.Role (lean/CoreK/Loc.lean), as its text writes it.
std::string role_text(const base::BodyId &p_body) {
	switch (p_body.role) {
		case base::BodyRole::FuncBody:
			return "func";
		case base::BodyRole::Initializer:
		case base::BodyRole::FieldDefault:
		case base::BodyRole::EnumValueExpr:
			return "init";
		case base::BodyRole::Setter:
			return "setter";
		case base::BodyRole::Getter:
			return "getter";
		case base::BodyRole::ParamDefault:
			return "default" + std::to_string(p_body.index);
		case base::BodyRole::AnnotationArgs:
			return "annotation" + std::to_string(p_body.index);
	}
	return "?";
}

class Printer {
public:
	Printer(const types::TypeTable &p_types, const base::ProjectTables &p_tables, const Spelling &p_spelling) :
			types_(p_types), tables_(p_tables), spelling_(p_spelling) {}

	std::string language(types::TypeId p_type) const {
		switch (types_.kind(p_type)) {
			case types::TypeKind::Void:
				return "()";
			case types::TypeKind::Builtin:
				return types::builtin_name(types_.builtin_of(p_type));
			case types::TypeKind::Class:
				return spelling_.class_name(types_.class_of(p_type));
			case types::TypeKind::Option:
				return language(types_.child(p_type, 0)) + "?";
			case types::TypeKind::Task:
				return "Task[" + language(types_.child(p_type, 0)) + "]";
			default:
				// No other type reaches Core-E: the first step refuses the others
				// where they are declared (body::first_step_type) or met.
				return "?";
		}
	}

	std::string ty(const Code &p_code, Ty p_ty) const {
		const TyNode &node = p_code.types()[p_ty.index];
		switch (node.kind) {
			case TyKind::Language:
				return language(*node.language);
			case TyKind::Fault:
				return "Fault";
			case TyKind::Reason:
				return "Reason";
			case TyKind::Site:
				return "Site";
			case TyKind::Ctx:
				return "Ctx";
			case TyKind::EmptyPlus:
				return "Empty+" + ty(p_code, node.inner);
			case TyKind::Ticket:
				return "Ticket[" + ty(p_code, node.inner) + "]";
			case TyKind::Tuple: {
				std::vector<std::string> items;
				for (Ty element : node.elements) {
					items.push_back(ty(p_code, element));
				}
				return "(" + commas(items) + ")";
			}
			case TyKind::Task:
				return "Task";
			case TyKind::Unowned:
				return "Unowned[" + ty(p_code, node.inner) + "]";
		}
		return "?";
	}

	// The text of a row's static argument: member[C.s] of member count of
	// class Counter takes script.Counter.count.
	std::string argument(const StaticArg &p_arg) const {
		switch (p_arg.kind) {
			case StaticArg::Kind::None:
				return "";
			case StaticArg::Kind::Member:
				return spelling_.member_name(p_arg.decl);
			case StaticArg::Kind::Fault:
				return ops::FAULTS[p_arg.index].name;
			case StaticArg::Kind::Entry:
				return spelling_.entry_name(p_arg.entry);
			case StaticArg::Kind::EngineSignal:
				return std::string(tables_.names.text(p_arg.engine_class)) + "." + std::string(tables_.names.text(p_arg.engine_name));
			case StaticArg::Kind::Class:
				return spelling_.class_name(types::ClassRef::of_script(p_arg.decl));
		}
		return "?";
	}

	const ops::SigmaRow &sigma_row(const RowUse &p_use) const {
		return ops::sigma_row(p_use.table == RowUse::Table::Storage ? ops::SigmaRow::Table::STORAGE : ops::SigmaRow::Table::REQUEST, p_use.row);
	}

	// The texts of a row's type variables, in the row's order.
	std::vector<std::string> variables(const Code &p_code, const RowUse &p_use) const {
		std::vector<std::string> texts;
		for (const char *letter = sigma_row(p_use).variables; *letter; letter++) {
			std::string text = "?";
			for (const Binding &binding : p_use.types) {
				text = binding.var == *letter ? ty(p_code, binding.ty) : text;
			}
			texts.push_back(text);
		}
		return texts;
	}

	std::string engine_method(const EngineRow &p_row) const {
		return std::string(tables_.names.text(p_row.cls)) + "." + std::string(tables_.names.text(p_row.method));
	}

	std::string name_of(const RowUse &p_use) const {
		if (p_use.table == RowUse::Table::Engine) {
			return std::string(ops::ENGINE_CALL.name) + "." + engine_method(p_use.engine);
		}
		return ops::sigma_name(sigma_row(p_use), argument(p_use.arg));
	}

	ops::EngineType engine_type(const Code &p_code, Ty p_ty) const {
		const TyNode &node = p_code.types()[p_ty.index];
		const bool object = node.kind == TyKind::Language && types_.kind(*node.language) == types::TypeKind::Class;
		return { ty(p_code, p_ty), object };
	}

	std::string engine_line(const Code &p_code, const EngineRow &p_row) const {
		std::vector<ops::EngineType> operands;
		for (Ty param : p_row.params) {
			operands.push_back(engine_type(p_code, param));
		}
		const std::optional<ops::EngineType> result = p_row.result ? std::optional<ops::EngineType>(engine_type(p_code, *p_row.result)) : std::nullopt;
		return ops::engine_sigma_line(engine_method(p_row), operands, result, p_row.non_null);
	}

	std::string contract_line(const Entry &p_entry) const {
		const EntryHead &head = p_entry.head();
		const Code &code = p_entry.code();
		std::vector<std::string> inputs, outputs;
		for (Var param : head.params) {
			inputs.push_back(ty(code, code.vars()[param.index].ty));
		}
		for (Ty output : head.outputs) {
			outputs.push_back(ty(code, output));
		}
		const ContractSpec &c = head.contract;
		std::string line = "contract " + spelling_.entry_name(head.ref) + "(" + commas(inputs) + ") -> (" + commas(outputs) + ")";
		if (c.accepts == ContractSpec::Accepts::Sync) {
			line += " ctx sync";
		} else if (c.accepts == ContractSpec::Accepts::Run) {
			line += " ctx run";
		}
		line += c.final ? " final" : "";
		line += c.counts_layer ? " delta 1" : "";
		return line + (c.may_stop ? " { ok fault stop }" : " { ok fault }");
	}

	// The classes a type names, and whether it names Task.
	void collect(types::TypeId p_type, std::map<std::string, types::ClassRef> &r_classes, bool &r_task) const {
		if (types_.kind(p_type) == types::TypeKind::Class) {
			r_classes.emplace(spelling_.class_name(types_.class_of(p_type)), types_.class_of(p_type));
		}
		r_task = r_task || types_.kind(p_type) == types::TypeKind::Task;
		uint32_t count = 0;
		const types::TypeId *children = types_.children(p_type, count);
		for (uint32_t i = 0; i < count; i++) {
			collect(children[i], r_classes, r_task);
		}
	}

	// The names of one entry's variables, labels and scopes. Parameters print
	// their source names; other variables `source_n` (`t_n` without one), n
	// counting the printed ones of that name in the order they were made;
	// labels `head`, then `head_1`…; scopes s_n (statement), c_n (condition)
	// and b_n (block) in the order they close.
	struct Names {
		std::vector<std::string> vars;
		std::vector<std::string> labels;
		std::vector<std::string> scopes; // by node
		const std::vector<base::BodyId> *bodies = nullptr; // the head's
	};

	Names names(const EntryHead &p_head, const Code &p_code) const {
		Names names;
		names.bodies = &p_head.bodies;
		names.vars.resize(p_code.vars().size());
		names.labels.resize(p_code.labels().size());
		names.scopes.resize(p_code.nodes().size());
		std::vector<bool> printed(p_code.vars().size(), false), labelled(p_code.labels().size(), false);
		const auto mark = [&](const Var *p_vars, uint32_t p_count) {
			for (uint32_t i = 0; i < p_count; i++) {
				printed[p_vars[i].index] = true;
			}
		};
		uint32_t scopes[3] = { 0, 0, 0 };
		for (NodeId id = 0; id < p_code.nodes().size(); id++) {
			const Node &node = p_code.nodes()[id];
			switch (node.form) {
				case Form::Atom:
					if (!node.b) {
						printed[node.a] = true;
					}
					break;
				case Form::Let:
					mark(p_code.binders().data() + node.a, node.b);
					break;
				case Form::Replace:
					printed[node.a] = true;
					break;
				case Form::Case:
					for (uint32_t i = 0; i < node.c; i++) {
						const Arm &arm = p_code.arms()[node.b + i];
						mark(p_code.binders().data() + arm.first_binder, arm.binder_count);
					}
					break;
				case Form::Join:
					for (uint32_t i = 0; i < node.c; i++) {
						const JoinDef &def = p_code.defs()[node.b + i];
						labelled[def.label.index] = true;
						for (uint32_t k = 0; k < def.param_count; k++) {
							printed[p_code.params()[def.first_param + k].var.index] = true;
						}
					}
					break;
				case Form::Jump:
					labelled[node.a] = true;
					break;
				case Form::Scope: {
					static const char *const BASES[] = { "s_", "c_", "b_" };
					names.scopes[id] = BASES[node.b] + std::to_string(scopes[node.b]++);
				} break;
				default:
					break;
			}
		}
		std::set<std::string> taken;
		std::map<std::string, uint32_t> next;
		const auto unique = [&](const std::string &p_base, bool p_bare) {
			uint32_t &n = next[p_base];
			for (;;) {
				std::string name = p_bare ? p_base : p_base + "_" + std::to_string(n++);
				if (taken.insert(name).second) {
					return name;
				}
				p_bare = false;
			}
		};
		// ctx and self first, as their names alone.
		for (Var param : p_head.params) {
			if (p_code.vars()[param.index].bare) {
				names.vars[param.index] = unique(std::string(tables_.names.text(p_code.vars()[param.index].source)), true);
			}
		}
		for (Var param : p_head.params) {
			printed[param.index] = true;
		}
		for (uint32_t i = 0; i < p_code.vars().size(); i++) {
			if (printed[i] && names.vars[i].empty()) {
				const base::NameId source = p_code.vars()[i].source;
				names.vars[i] = unique(source.is_valid() ? std::string(tables_.names.text(source)) : "t", false);
			}
		}
		taken.clear();
		next.clear();
		for (uint32_t i = 0; i < p_code.labels().size(); i++) {
			if (labelled[i]) {
				static const char *const BASES[] = { "next", "head", "exit" };
				const std::string base = BASES[uint32_t(p_code.labels()[i])];
				names.labels[i] = next[base] ? unique(base, false) : unique(base, true);
				next[base] = std::max<uint32_t>(next[base], 1);
			}
		}
		return names;
	}

	// CoreK.Loc.show: the declaration's path in its file, the body's role and
	// the node.
	std::string site_text(const Names &p_names, const Site &p_site) const {
		if (p_site.is_none()) {
			return "ℓ";
		}
		const base::BodyId &body = (*p_names.bodies)[p_site.body];
		std::string path;
		for (base::DeclPathId at = body.owner.path; tables_.decl_paths.step(at).parent.is_valid(); at = tables_.decl_paths.step(at).parent) {
			path = std::string(tables_.names.text(tables_.decl_paths.step(at).name)) + (path.empty() ? "" : "." + path);
		}
		return (path.empty() ? "class" : path) + "#" + role_text(body) + "_" + std::to_string(p_site.node) + (p_site.oper == NONE ? "" : "_" + std::to_string(p_site.oper));
	}

	std::string literal(const Names &p_names, const Literal &p_literal) const {
		switch (p_literal.kind) {
			case Literal::Kind::Int:
				return std::to_string(p_literal.int_value);
			case Literal::Kind::Bool:
				return p_literal.bool_value ? "true" : "false";
			case Literal::Kind::Float: {
				char text[40];
				std::snprintf(text, sizeof(text), "%.17g", p_literal.float_value);
				std::string written = text;
				return written.find_first_of(".en") == std::string::npos ? written + ".0" : written;
			}
			case Literal::Kind::None:
				return "None";
			case Literal::Kind::Site:
				return site_text(p_names, p_literal.site);
		}
		return "?";
	}

	std::string op_text(const Code &p_code, const Op &p_op) const {
		switch (p_op.kind) {
			case OpKind::Prim:
				return ops::PRIMS[p_op.ref].name;
			case OpKind::Load:
				return "load " + name_of(p_code.rows()[p_op.ref]);
			case OpKind::SwapIn:
				return "swapIn " + name_of(p_code.rows()[p_op.ref]);
			case OpKind::Ask:
				return "ask " + name_of(p_code.rows()[p_op.ref]);
			case OpKind::Direct:
				return "direct " + spelling_.entry_name(p_code.callees()[p_op.ref]);
			case OpKind::View:
				return "view " + ty(p_code, { p_op.ref });
		}
		return "?";
	}

	std::string list(const Code &p_code, const Names &p_names, uint32_t p_first, uint32_t p_count, uint32_t p_level) const {
		std::vector<std::string> items;
		for (uint32_t i = 0; i < p_count; i++) {
			items.push_back(expr(p_code, p_names, p_code.lists()[p_first + i], p_level));
		}
		return commas(items);
	}

	std::string vars(const Names &p_names, const Var *p_vars, uint32_t p_count) const {
		std::vector<std::string> items;
		for (uint32_t i = 0; i < p_count; i++) {
			items.push_back(p_names.vars[p_vars[i].index]);
		}
		return commas(items);
	}

	// Prints a node at indentation `p_level`, as lean/CoreE/Text.lean showExpr
	// does. A `let` or `join` continues on a new line at the same level and a
	// `seq` with its second part one level in, so their chains are walked in a
	// loop: a body of many statements does not deepen the recursion.
	std::string expr(const Code &p_code, const Names &p_names, NodeId p_node, uint32_t p_level) const {
		std::string text;
		std::vector<uint32_t> closing; // the levels of the `seq`s open
		for (;;) {
			const Node &node = p_code.nodes()[p_node];
			if (node.form == Form::Seq) {
				text += "seq(\n" + indent(p_level + 1) + expr(p_code, p_names, node.a, p_level + 1) + ",\n" + indent(p_level + 1);
				closing.push_back(p_level);
				p_level++;
				p_node = node.b;
				continue;
			}
			if (node.form == Form::Let) {
				text += "let (" + vars(p_names, p_code.binders().data() + node.a, node.b) + ") = " + expr(p_code, p_names, node.c, p_level) + " in\n" + indent(p_level);
				p_node = node.body;
				continue;
			}
			if (node.form == Form::Join) {
				text += "join {\n";
				for (uint32_t i = 0; i < node.c; i++) {
					const JoinDef &def = p_code.defs()[node.b + i];
					std::vector<std::string> params;
					for (uint32_t k = 0; k < def.param_count; k++) {
						const JoinParam &param = p_code.params()[def.first_param + k];
						params.push_back(p_names.vars[param.var.index] + ": " + ty(p_code, param.ty));
					}
					text += indent(p_level + 1) + p_names.labels[def.label.index] + "(" + commas(params) + ") = " + expr(p_code, p_names, def.body, p_level + 1) + "\n";
				}
				text += indent(p_level) + "} in\n" + indent(p_level);
				p_node = node.a;
				continue;
			}
			text += simple(p_code, p_names, p_node, p_level);
			for (auto level = closing.rbegin(); level != closing.rend(); ++level) {
				text += "\n" + indent(*level) + ")";
			}
			return text;
		}
	}

	std::string simple(const Code &p_code, const Names &p_names, NodeId p_id, uint32_t p_level) const {
		const Node &node = p_code.nodes()[p_id];
		const auto site = [&]() { return site_text(p_names, p_code.sites()[node.site]); };
		switch (node.form) {
			case Form::Atom:
				return node.b ? literal(p_names, p_code.literals()[node.a]) : p_names.vars[node.a];
			case Form::Values:
				return "values(" + list(p_code, p_names, node.a, node.b, p_level) + ")";
			case Form::Scope:
				return "scope " + p_names.scopes[p_id] + " {\n" + indent(p_level + 1) + expr(p_code, p_names, node.a, p_level + 1) + "\n" + indent(p_level) + "}";
			case Form::Op:
				return "op[" + op_text(p_code, p_code.ops()[node.c]) + "](" + list(p_code, p_names, node.a, node.b, p_level) + ") @" + site();
			case Form::Await:
				return "await(" + expr(p_code, p_names, node.a, p_level) + ") @" + site();
			case Form::Case: {
				std::string text = "case " + expr(p_code, p_names, node.a, p_level) + " {\n";
				for (uint32_t i = 0; i < node.c; i++) {
					const Arm &arm = p_code.arms()[node.b + i];
					text += indent(p_level + 1) + arm.tag + "(" + vars(p_names, p_code.binders().data() + arm.first_binder, arm.binder_count) + ") -> " + expr(p_code, p_names, arm.body, p_level + 1) + "\n";
				}
				return text + indent(p_level) + "}";
			}
			case Form::Jump:
				return "jump " + p_names.labels[node.a] + "(" + list(p_code, p_names, node.b, node.c, p_level) + ")";
			case Form::Return:
				return "return(" + list(p_code, p_names, node.a, node.b, p_level) + ")";
			case Form::Fail:
				return "fail @" + site() + " (" + expr(p_code, p_names, node.a, p_level) + ")";
			case Form::Replace:
				return "replace(" + p_names.vars[node.a] + ", " + expr(p_code, p_names, node.b, p_level) + ")";
			case Form::Hole:
				return "hole#" + std::to_string(node.a) + " @" + site_text(p_names, p_code.holes()[node.a].site);
			case Form::Let:
			case Form::Join:
			case Form::Seq:
				break;
		}
		return "?";
	}

	std::string entry(const EntryHead &p_head, const Code &p_code, NodeId p_root) const {
		const Names names = this->names(p_head, p_code);
		std::vector<std::string> params, outputs;
		for (Var param : p_head.params) {
			params.push_back(names.vars[param.index] + ": " + ty(p_code, p_code.vars()[param.index].ty));
		}
		for (Ty output : p_head.outputs) {
			outputs.push_back(ty(p_code, output));
		}
		return spelling_.entry_name(p_head.ref) + "(" + commas(params) + ") -> (" + commas(outputs) + ") {\n" + indent(1) + expr(p_code, names, p_root, 1) + "\n}\n";
	}

	const types::TypeTable &types() const { return types_; }
	const Spelling &spelling() const { return spelling_; }

private:
	const types::TypeTable &types_;
	const base::ProjectTables &tables_;
	const Spelling &spelling_;
};

// Σ of a program: the lines its entries use, and what those lines need, each
// once. Lines print by kind as lean/CoreK/Text.lean does (types, storages,
// requests, call keys), each kind in the order of ops::SIGMA_ROWS, the
// requests of engine methods after the table's, equal rows by their text.
class Sigma {
public:
	void add(const ops::SigmaRow &p_row, std::string_view p_argument, const std::vector<std::string> &p_types) {
		std::set<std::pair<size_t, std::string>> *lines = &calls;
		if (p_row.table == ops::SigmaRow::Table::STORAGE) {
			lines = &storages;
		} else if (p_row.table == ops::SigmaRow::Table::REQUEST) {
			lines = &requests;
		}
		if (!lines->emplace(size_t(&p_row - ops::SIGMA_ROWS), ops::sigma_line(p_row, p_argument, p_types)).second) {
			return;
		}
		named.insert(p_row.classes, p_row.classes + p_row.class_count);
		needs(p_row.needs, p_row.need_count, [&](std::string_view p_template) { return ops::sigma_fill(p_row, p_template, p_argument, p_types); });
	}

	void add_engine(const std::string &p_line) {
		if (requests.emplace(ops::SIGMA_ROWS_COUNT, p_line).second) {
			needs(ops::ENGINE_CALL.needs, ops::ENGINE_CALL.need_count, [](std::string_view p_template) { return std::string(p_template); });
		}
	}

	std::set<std::pair<size_t, std::string>> storages, requests, calls;
	std::set<std::string> named; // classes the lines name

private:
	template <typename F>
	void needs(const ops::SigmaNeed *p_needs, uint32_t p_count, F p_fill) {
		for (uint32_t i = 0; i < p_count; i++) {
			const ops::SigmaNeed &need = p_needs[i];
			std::vector<std::string> types;
			for (uint32_t k = 0; k < need.type_count; k++) {
				types.push_back(p_fill(need.types[k]));
			}
			add(ops::SIGMA_ROWS[need.row], p_fill(need.argument), types);
		}
	}
};

} // namespace

std::string print(const Program &p_program, const types::TypeTable &p_types, const base::ProjectTables &p_tables, const Spelling &p_spelling) {
	const Printer printer(p_types, p_tables, p_spelling);
	Sigma sigma;
	std::map<std::string, types::ClassRef> classes; // by spelling
	bool task = false;
	bool may_run = false;
	for (const Entry &entry : p_program.entries()) {
		const Code &code = entry.code();
		for (const TyNode &node : code.types()) {
			if (node.kind == TyKind::Language) {
				printer.collect(*node.language, classes, task);
			}
			task = task || node.kind == TyKind::Task;
		}
		for (const RowUse &use : code.rows()) {
			if (use.table == RowUse::Table::Engine) {
				sigma.add_engine(printer.engine_line(code, use.engine));
			} else {
				sigma.add(printer.sigma_row(use), printer.argument(use.arg), printer.variables(code, use));
			}
		}
		for (const Node &node : code.nodes()) {
			const Op *op = node.form == Form::Op ? &code.ops()[node.c] : nullptr;
			if (op && op->kind == OpKind::Direct) {
				const ops::Call *call = ops::find_call("direct");
				sigma.add(ops::sigma_row(ops::SigmaRow::Table::CALL, uint32_t(call - ops::CALLS)), "", {});
			}
			if (op && op->kind == OpKind::Prim && ops::PRIMS[op->ref].pre) {
				sigma.add(ops::SIGMA_ROWS[ops::SIGMA_RAISER], ops::FAULTS[ops::PRIMS[op->ref].pre->fault].name, {});
			}
		}
		may_run = may_run || entry.head().contract.accepts != ContractSpec::Accepts::Sync;
	}
	if (may_run) {
		// An entry that may run in run(t) checks its task's plan after each
		// request that yields (spec §8.2.3 第 5 条).
		sigma.add(ops::sigma_row(ops::SigmaRow::Table::STORAGE, uint32_t(ops::find_storage("rt.task_plan") - ops::STORAGES)), "", {});
	}
	// A wait on a signal views its source as an Object, whose holding the lowering releases. The
	// table of this front end (ops.txt) has no row for each type, as library.e has.
	for (const auto &[order, line] : sigma.requests) {
		if (line.rfind("request task.wait_signal.", 0) == 0) {
			sigma.requests.emplace(order - 1, "request value.drop[Object](Object) take [0] yields releases { done() }");
			break;
		}
	}
	for (const std::string &name : sigma.named) {
		if (name == "Task") {
			task = true;
		} else if (const std::optional<types::ClassRef> engine = p_spelling.engine_class(name)) {
			classes.emplace(name, *engine);
		}
	}
	// Each class with the classes it extends, bases first.
	std::vector<std::pair<uint32_t, std::string>> declared;
	std::set<std::string> seen;
	for (const auto &[spelled, cls] : classes) {
		std::vector<types::ClassRef> chain;
		for (std::optional<types::ClassRef> at = cls; at; at = p_spelling.base(*at)) {
			chain.push_back(*at);
		}
		for (size_t i = 0; i < chain.size(); i++) {
			const std::string name = p_spelling.class_name(chain[i]);
			if (!seen.insert(name).second) {
				continue;
			}
			std::string line = "type " + name + " = class";
			line += i + 1 < chain.size() ? " extends " + p_spelling.class_name(chain[i + 1]) : "";
			// A script class's values carry their binding (spec §8.2.2).
			line += chain[i].origin == types::ClassRef::Origin::Script ? " bound" : "";
			declared.emplace_back(uint32_t(chain.size() - i - 1), line);
		}
	}
	std::sort(declared.begin(), declared.end());
	std::string text;
	for (const auto &[depth, line] : declared) {
		text += line + "\n";
	}
	// The language's task type (spec §3.4.2).
	text += task ? "type Task[R] = class\n" : "";
	for (const auto *lines : { &sigma.storages, &sigma.requests, &sigma.calls }) {
		for (const auto &[order, line] : *lines) {
			text += line + "\n";
		}
	}
	for (const Entry &entry : p_program.entries()) {
		text += printer.contract_line(entry) + "\n";
	}
	for (const Entry &entry : p_program.entries()) {
		text += "\n" + printer.entry(entry.head(), entry.code(), entry.root());
	}
	return text;
}

std::string dump(const RecoveredEntry &p_entry, const types::TypeTable &p_types, const base::ProjectTables &p_tables, const Spelling &p_spelling) {
	const Printer printer(p_types, p_tables, p_spelling);
	return printer.entry(p_entry.head(), p_entry.code(), p_entry.root());
}

} // namespace petrichor::compiler::body::core_e
