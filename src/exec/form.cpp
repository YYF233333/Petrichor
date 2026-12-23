#include "exec/form.h"

#include <algorithm>
#include <unordered_map>
#include <utility>

namespace petrichor::exec {

namespace {

using namespace k;

// Keeps a type of reasonable size.
constexpr uint64_t MAX_WIDTH = 1 << 16;

bool same(const TyNode &a, const TyNode &b) {
	if (a.kind() != b.kind()) {
		return false;
	}
	switch (a.kind()) {
		case TyNode::NAMED:
			return a.as<TyNode::Named>().name == b.as<TyNode::Named>().name && a.as<TyNode::Named>().args == b.as<TyNode::Named>().args;
		case TyNode::OPTION:
			return a.as<TyNode::Option>().a == b.as<TyNode::Option>().a;
		case TyNode::TUPLE:
			return a.as<TyNode::Tuple>().elems == b.as<TyNode::Tuple>().elems;
		case TyNode::RECORD:
			return a.as<TyNode::Record>().fields == b.as<TyNode::Record>().fields;
		case TyNode::SUM:
			return a.as<TyNode::Sum>().arms == b.as<TyNode::Sum>().arms;
		case TyNode::FUNC: {
			const TyNode::Func &f = a.as<TyNode::Func>(), &g = b.as<TyNode::Func>();
			return f.params == g.params && f.opt == g.opt && f.rest == g.rest && f.res == g.res;
		}
		case TyNode::EMPTY_PLUS:
			return a.as<TyNode::EmptyPlus>().a == b.as<TyNode::EmptyPlus>().a;
		case TyNode::BORROW:
			return a.as<TyNode::Borrow>().a == b.as<TyNode::Borrow>().a;
		case TyNode::EXIST:
			return a.as<TyNode::Exist>().x == b.as<TyNode::Exist>().x && a.as<TyNode::Exist>().body == b.as<TyNode::Exist>().body;
	}
	return false;
}

// Calls `f` on each type that the node names.
template <typename F>
void each_child(TyNode &n, F f) {
	switch (n.kind()) {
		case TyNode::NAMED:
			std::for_each(std::get<TyNode::Named>(n.v).args.begin(), std::get<TyNode::Named>(n.v).args.end(), f);
			break;
		case TyNode::OPTION:
			f(std::get<TyNode::Option>(n.v).a);
			break;
		case TyNode::TUPLE:
			std::for_each(std::get<TyNode::Tuple>(n.v).elems.begin(), std::get<TyNode::Tuple>(n.v).elems.end(), f);
			break;
		case TyNode::RECORD:
			for (auto &[name, type] : std::get<TyNode::Record>(n.v).fields) {
				f(type);
			}
			break;
		case TyNode::SUM:
			for (auto &[tag, fields] : std::get<TyNode::Sum>(n.v).arms) {
				for (auto &[name, type] : fields) {
					f(type);
				}
			}
			break;
		case TyNode::FUNC: {
			TyNode::Func &g = std::get<TyNode::Func>(n.v);
			std::for_each(g.params.begin(), g.params.end(), f);
			if (g.rest) {
				f(*g.rest);
			}
			f(g.res);
			break;
		}
		case TyNode::EMPTY_PLUS:
			f(std::get<TyNode::EmptyPlus>(n.v).a);
			break;
		case TyNode::BORROW:
			f(std::get<TyNode::Borrow>(n.v).a);
			break;
		case TyNode::EXIST:
			f(std::get<TyNode::Exist>(n.v).body);
			break;
	}
}

class Maker {
public:
	const Artifact &source;
	const Program &p;
	std::vector<Form> &forms;
	std::unordered_map<std::string, const TypeDecl *> decls;

	Maker(const Artifact &p_source, std::vector<Form> &r_forms) :
			source(p_source), p(p_source.program), forms(r_forms) {
		for (const TypeDecl &d : p.type_decls) {
			std::visit([&](const auto &x) { decls.try_emplace(source.str(x.name), &d); }, d.v);
		}
	}

	const TyNode::Named *named(TyId p_type) const { return p_type < p.types.size() ? p.types[p_type].if_is<TyNode::Named>() : nullptr; }

	bool is(TyId p_type, const char *p_name) const {
		const TyNode::Named *n = named(p_type);
		return n && n->args.empty() && source.str(n->name) == p_name;
	}

	// The declaration of the class that the type names, with no arguments or
	// as many as it takes (CoreK.Program.declKind).
	const TypeDecl::Cls *class_of(TyId p_type) const {
		const TyNode::Named *n = named(p_type);
		const auto d = n ? decls.find(source.str(n->name)) : decls.end();
		const TypeDecl::Cls *c = d == decls.end() ? nullptr : d->second->if_is<TypeDecl::Cls>();
		return c && (n->args.empty() || n->args.size() == c->params.size()) ? c : nullptr;
	}

	// The type with `p_args` for the parameters `p_params`, as the type table
	// has it, else NO_TYPE (CoreK.Program.subst).
	TyId subst(TyId p_type, const std::vector<Str> &p_params, const std::vector<TyId> &p_args) const {
		if (p_params.empty()) {
			return p_type;
		}
		// A type names only types before it: those that this one is made of,
		// from the last, then what becomes of each, from the first.
		std::vector<bool> used(p_type + 1);
		used[p_type] = true;
		for (TyId t = p_type + 1; t-- > 0;) {
			if (used[t]) {
				TyNode node = p.types[t];
				each_child(node, [&](TyId &c) { used[c] = true; });
			}
		}
		std::vector<TyId> made(p_type + 1, NO_TYPE);
		for (TyId t = 0; t <= p_type; t++) {
			if (!used[t]) {
				continue;
			}
			made[t] = t;
			if (const TyNode::Named *n = named(t); n && n->args.empty()) {
				for (size_t i = 0; i < p_params.size(); i++) {
					if (source.str(p_params[i]) == source.str(n->name)) {
						made[t] = p_args[i];
						break;
					}
				}
				continue;
			}
			TyNode node = p.types[t];
			bool found = true, changed = false;
			each_child(node, [&](TyId &c) {
				changed = changed || made[c] != c;
				c = made[c];
				found = found && c != NO_TYPE;
			});
			if (changed) {
				made[t] = NO_TYPE;
				for (TyId u = 0; found && u < p.types.size() && made[t] == NO_TYPE; u++) {
					made[t] = same(p.types[u], node) ? u : NO_TYPE;
				}
			}
		}
		return made[p_type];
	}

	// The type's form without what depends on its parts: their widths and
	// offsets, and the form's own width where it has any. `r_as` is the type
	// whose values it shares.
	Form shape(TyId t, TyId &r_as) const {
		Form f;
		const auto plain = [&](ValueKind p_kind, uint32_t p_width) {
			f.kind = p_kind;
			f.width = p_width;
			return f;
		};
		const auto fields = [&](const auto &p_fields, const std::vector<Str> &p_params, const std::vector<TyId> &p_args) {
			std::vector<Part> parts;
			for (const auto &[name, type] : p_fields) {
				parts.push_back({ source.str(name), subst(type, p_params, p_args), 0, 0 });
			}
			return parts;
		};
		// The form of a declared body, with `p_args` for the parameters.
		const auto body = [&](const TyNode &p_node, const std::vector<Str> &p_params, const std::vector<TyId> &p_args) {
			if (const TyNode::Record *record = p_node.if_is<TyNode::Record>()) {
				f.kind = ValueKind::TUPLE;
				f.cases = { { "fields", 0, fields(record->fields, p_params, p_args) } };
			} else if (const TyNode::Sum *sum = p_node.if_is<TyNode::Sum>()) {
				f.kind = ValueKind::SUM;
				for (const auto &[tag, payload] : sum->arms) {
					f.cases.push_back({ source.str(tag), int64_t(f.cases.size()), fields(payload, p_params, p_args) });
				}
			} else if (const TyNode::Tuple *tuple = p_node.if_is<TyNode::Tuple>(); tuple && tuple->elems.empty()) {
				f.kind = ValueKind::TUPLE; // A struct without fields.
				f.cases = { { "fields", 0, {} } };
			}
			return f;
		};
		const TyNode &n = p.types[t];
		switch (n.kind()) {
			case TyNode::NAMED: {
				const TyNode::Named &x = n.as<TyNode::Named>();
				const std::string &name = source.str(x.name);
				if (name == "Task") {
					return plain(ValueKind::TASK, width::TASK);
				}
				if (name == "Ticket" && x.args.size() == 1) {
					f.inner = x.args[0];
					return plain(ValueKind::TICKET, width::TICKET);
				}
				if (name == "Unowned" && x.args.size() == 1 && class_of(x.args[0])) {
					r_as = x.args[0];
					return f;
				}
				if (x.args.empty()) {
					static const std::pair<const char *, std::pair<ValueKind, uint32_t>> SCALARS[] = {
						{ "int", { ValueKind::INT, width::INT } },
						{ "float", { ValueKind::FLOAT, width::FLOAT } },
						{ "Fault", { ValueKind::FAULT, width::FAULT } },
						{ "Reason", { ValueKind::REASON, width::REASON } },
						{ "Site", { ValueKind::SITE, width::SITE } },
					};
					for (const auto &[scalar, form] : SCALARS) {
						if (name == scalar) {
							return plain(form.first, form.second);
						}
					}
					if (name == "bool") {
						f.cases = { { "false", 0, {} }, { "true", 1, {} } };
						f.tagged = true;
						return plain(ValueKind::BOOL, width::BOOL);
					}
					if (name == "Ctx") {
						f.cases = { { "sync", 0, { { "", int_type(), 0, width::INT } } }, { "run", 1, { { "", task_ref_type(), 0, width::TASK } } } };
						f.tag = width::TASK;
						f.tagged = true;
						return plain(ValueKind::CTX, width::CTX);
					}
				}
				if (const TypeDecl::Cls *c = class_of(t)) {
					f.spare = true;
					return c->bound ? plain(ValueKind::BINDING, width::BINDING) : plain(ValueKind::OBJECT, width::OBJECT);
				}
				const auto d = decls.find(name);
				if (d == decls.end()) {
					return f;
				}
				if (const TypeDecl::Enum *e = d->second->if_is<TypeDecl::Enum>(); e && x.args.empty()) {
					if (e->is_open) {
						return plain(ValueKind::INT, width::INT);
					}
					// Cases of one number are one value, by the first name.
					for (const auto &named : e->cases) {
						if (std::none_of(f.cases.begin(), f.cases.end(), [&](const Case &c) { return c.value == named.second; })) {
							f.cases.push_back({ source.str(named.first), named.second, {} });
						}
					}
					f.tagged = true;
					return plain(ValueKind::ENUM, width::ENUM);
				}
				if (const TypeDecl::Data *data = d->second->if_is<TypeDecl::Data>(); data && data->params.size() == x.args.size() && data->body < p.types.size()) {
					return body(p.types[data->body], data->params, x.args);
				}
				return f;
			}
			case TyNode::OPTION:
				f.kind = ValueKind::SUM;
				f.cases = { { "None", 0, {} }, { "Some", 1, { { "", n.as<TyNode::Option>().a, 0, 0 } } } };
				return f;
			case TyNode::EMPTY_PLUS:
				f.kind = ValueKind::EMPTY_PLUS;
				f.inner = n.as<TyNode::EmptyPlus>().a;
				f.cases = { { "Empty", 0, {} }, { "Full", 1, { { "", f.inner, 0, 0 } } } };
				return f;
			case TyNode::TUPLE: {
				f.kind = ValueKind::TUPLE;
				f.cases = { { "fields", 0, {} } };
				for (TyId e : n.as<TyNode::Tuple>().elems) {
					f.cases[0].parts.push_back({ "_" + std::to_string(f.cases[0].parts.size()), e, 0, 0 });
				}
				return f;
			}
			case TyNode::RECORD:
			case TyNode::SUM:
				return body(n, {}, {});
			case TyNode::BORROW:
				r_as = n.as<TyNode::Borrow>().a;
				return f;
			default:
				return f;
		}
	}

	// The first type that is int, or &Task: what the sync and run arms of a
	// case on a Ctx bind (CoreK.ctxOf); NO_TYPE where the table has none.
	TyId int_type() const {
		for (TyId t = 0; t < p.types.size(); t++) {
			if (is(t, "int")) {
				return t;
			}
		}
		return NO_TYPE;
	}

	TyId task_ref_type() const {
		for (TyId t = 0; t < p.types.size(); t++) {
			if (p.types[t].kind() == TyNode::BORROW && is(p.types[t].as<TyNode::Borrow>().a, "Task")) {
				return t;
			}
		}
		return NO_TYPE;
	}

	// Takes the forms of the parts into the form of `t`.
	void complete(TyId t, Form &f) const {
		const auto lacks = [&](TyId p_missing, Form::Why p_why) {
			f.width = NO_FORM;
			f.kind = ValueKind::OTHER;
			f.missing = p_missing;
			f.why = p_why;
		};
		uint64_t widest = 0;
		for (Case &c : f.cases) {
			uint64_t at = 0;
			for (Part &part : c.parts) {
				if (part.type == NO_TYPE || forms[part.type].width == NO_FORM) {
					// A type whose form is not made yet is `t` or has parts of it.
					const bool open = part.type != NO_TYPE && forms[part.type].missing == NO_TYPE;
					return part.type == NO_TYPE ? lacks(t, Form::UNKNOWN) : (open ? lacks(part.type, Form::ENDLESS) : lacks(forms[part.type].missing, forms[part.type].why));
				}
				part.offset = uint32_t(at);
				part.width = forms[part.type].width;
				at += part.width;
				if (at >= MAX_WIDTH) {
					return lacks(t, Form::WIDE);
				}
			}
			widest = std::max(widest, at);
		}
		if (const TyNode::Option *option = p.types[t].if_is<TyNode::Option>(); option && forms[option->a].spare) {
			// T? of a reference: None is the object that no reference has.
			f.kind = forms[option->a].kind;
			f.width = forms[option->a].width;
			return;
		}
		f.tagged = f.cases.size() > 1;
		f.tag = f.tagged ? uint32_t(widest) : 0;
		f.width = uint32_t(widest) + (f.tagged ? width::TAG : 0);
	}

	// Makes the form of the type after those of its parts, without recursion,
	// as a program nests its types as deep as it likes.
	void make(TyId p_type, std::vector<bool> &r_seen) {
		struct Open {
			TyId type;
			Form form;
			std::vector<TyId> parts;
			size_t next = 0;
			TyId as = NO_TYPE;
		};
		std::vector<Open> open;
		const auto start = [&](TyId t) {
			r_seen[t] = true;
			Open o{ t, {}, {} };
			o.form = shape(t, o.as);
			if (o.as != NO_TYPE) {
				o.parts.push_back(o.as);
			}
			if (o.form.width == NO_FORM) {
				for (const Case &c : o.form.cases) {
					for (const Part &part : c.parts) {
						if (part.type != NO_TYPE) {
							o.parts.push_back(part.type);
						}
					}
				}
			}
			open.push_back(std::move(o));
		};
		start(p_type);
		while (!open.empty()) {
			Open &o = open.back();
			if (o.next < o.parts.size()) {
				const TyId part = o.parts[o.next++];
				if (!r_seen[part]) {
					start(part);
				}
				continue;
			}
			const TyId t = o.type;
			if (o.as != NO_TYPE) {
				o.form = forms[o.as];
				if (o.form.width == NO_FORM && o.form.missing == NO_TYPE) {
					o.form.missing = o.as;
					o.form.why = Form::ENDLESS;
				}
			} else if (o.form.width == NO_FORM && !o.form.cases.empty()) {
				complete(t, o.form);
			} else if (o.form.width == NO_FORM) {
				o.form.missing = t;
			}
			forms[t] = std::move(o.form);
			open.pop_back();
		}
	}
};

} // namespace

const Case &Form::case_of(const Slot *p_value) const {
	for (size_t i = 0; i + 1 < cases.size(); i++) {
		if (int64_t(p_value[tag]) == cases[i].value) {
			return cases[i];
		}
	}
	return cases.back();
}

const Case *Form::find(const std::string &p_tag) const {
	for (const Case &c : cases) {
		if (c.tag == p_tag) {
			return &c;
		}
	}
	return nullptr;
}

bool make_forms(const Artifact &p_source, std::vector<Form> &r_forms, std::string &r_error) {
	const std::vector<TyNode> &types = p_source.program.types;
	for (TyId t = 0; t < types.size(); t++) {
		TyNode node = types[t];
		TyId late = NO_TYPE;
		each_child(node, [&](TyId &c) { late = c >= t ? c : late; });
		if (late != NO_TYPE) {
			r_error = "type " + std::to_string(t) + " refers to type " + std::to_string(late) + ", which does not come before it";
			return false;
		}
	}
	r_forms.assign(types.size(), {});
	Maker maker(p_source, r_forms);
	std::vector<bool> seen(types.size());
	for (TyId t = 0; t < types.size(); t++) {
		if (!seen[t]) {
			maker.make(t, seen);
		}
	}
	return true;
}

} // namespace petrichor::exec
