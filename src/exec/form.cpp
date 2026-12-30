#include "exec/form.h"

#include "exec/print.h"

#include <algorithm>
#include <unordered_map>
#include <unordered_set>
#include <utility>

namespace petrichor::exec {

namespace {

using namespace k;

// Keep a type of reasonable size.
constexpr uint64_t MAX_WIDTH = 1 << 16;
constexpr size_t MAX_TEXT = 1 << 16;

// A half-open range of unused slot values. Only the chosen slot stays
// constrained in the empty arms of a sum. Its other slots may hold anything.
struct Niche {
	uint32_t offset = 0;
	int64_t first = 0;
	int64_t end = 0;

	int64_t size() const { return end - first; }
};

// A type on the way to its record: what the record says, with the program's
// types where the record has records.
struct Draft {
	struct Item {
		std::string name;
		TyId type;
		uint32_t offset;
		uint32_t width;
	};
	struct Arm {
		std::string tag;
		int64_t value;
		std::vector<Item> parts;
	};
	ValueKind kind = ValueKind::OTHER;
	SumRole role = SumRole::VALUE;
	uint8_t engine = 0;
	uint32_t width = NO_FORM;
	std::string name;
	std::vector<Arm> cases;
	uint32_t tag = 0;
	bool tagged = false;
	uint32_t payload = NO_FORM;
	Niche niche;
	bool holds = false;
	bool scripts = false; // A class or interface of a script, which each domain has of its own.
	bool iface = false;
	std::vector<TyId> args;
	TyId inner = NO_TYPE;
	TyId as = NO_TYPE; // A borrow &A: A, whose values it shares.
	TyId like = NO_TYPE; // An Unowned[C]: C, whose slots it has.
	TyId missing = NO_TYPE;
	Form::Why why = Form::UNKNOWN;
};

bool same(const TyNode &a, const TyNode &b) {
	if (a.kind() != b.kind()) {
		return false;
	}
	switch (a.kind()) {
		case TyNode::NAMED:
			return a.as<TyNode::Named>().name == b.as<TyNode::Named>().name && a.as<TyNode::Named>().args == b.as<TyNode::Named>().args;
		case TyNode::TUPLE:
			return a.as<TyNode::Tuple>().elems == b.as<TyNode::Tuple>().elems;
		case TyNode::RECORD:
			return a.as<TyNode::Record>().fields == b.as<TyNode::Record>().fields;
		case TyNode::SUM:
			return a.as<TyNode::Sum>().role == b.as<TyNode::Sum>().role && a.as<TyNode::Sum>().arms == b.as<TyNode::Sum>().arms;
		case TyNode::FUNC: {
			const TyNode::Func &f = a.as<TyNode::Func>(), &g = b.as<TyNode::Func>();
			return f.params == g.params && f.opt == g.opt && f.rest == g.rest && f.res == g.res;
		}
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
	std::vector<Draft> drafts;
	std::vector<TyId> order; // Each type behind those that it has parts of.
	std::unordered_map<std::string, const TypeDecl *> decls;
	std::unordered_set<std::string> released; // The classes that a request releases a holding of.

	explicit Maker(const Artifact &p_source) :
			source(p_source), p(p_source.program), drafts(p_source.program.types.size()) {
		for (const TypeDecl &d : p.type_decls) {
			std::visit([&](const auto &x) { decls.try_emplace(source.str(x.name), &d); }, d.v);
		}
		for (const Request &r : p.requests) {
			if (const TyNode::Named *n = r.releases && !r.params.empty() ? named(r.params[0]) : nullptr) {
				released.insert(source.str(n->name));
			}
		}
	}

	// CoreK.Program.classHolds: a reference of the class carries a holding. One
	// of Object always does, as its object may be of any class.
	bool class_holds(const std::string &p_name) const {
		if (p_name == "Object") {
			return true;
		}
		std::string at = p_name;
		for (size_t i = 0; i <= p.type_decls.size(); i++) { // The bases of an admitted program end.
			if (at == "RefCounted" || (released.count(at) && at != "Object")) {
				return true;
			}
			const auto d = decls.find(at);
			const TypeDecl::Cls *c = d == decls.end() ? nullptr : d->second->if_is<TypeDecl::Cls>();
			if (!c || !c->base) {
				return false;
			}
			at = source.str(*c->base);
		}
		return false;
	}

	const TyNode::Named *named(TyId p_type) const { return p_type < p.types.size() ? p.types[p_type].if_is<TyNode::Named>() : nullptr; }

	// The declaration of the class that the type names, with no arguments or
	// as many as it takes (CoreK.Program.declKind).
	const TypeDecl::Cls *class_of(TyId p_type) const {
		const TyNode::Named *n = named(p_type);
		const auto d = n ? decls.find(source.str(n->name)) : decls.end();
		const TypeDecl::Cls *c = d == decls.end() ? nullptr : d->second->if_is<TypeDecl::Cls>();
		return c && (n->args.empty() || n->args.size() == c->params.size()) ? c : nullptr;
	}

	// Whether the type names an interface, alike.
	bool is_interface(TyId p_type) const {
		const TyNode::Named *n = named(p_type);
		const auto d = n ? decls.find(source.str(n->name)) : decls.end();
		const TypeDecl::Iface *i = d == decls.end() ? nullptr : d->second->if_is<TypeDecl::Iface>();
		return i && (n->args.empty() || n->args.size() == i->params.size());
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

	// The type without what depends on its parts: their offsets, and its own
	// width and holding where it has any.
	Draft shape(TyId t) const {
		Draft f;
		const auto plain = [&](ValueKind p_kind, uint32_t p_width) {
			f.kind = p_kind;
			f.width = p_width;
			return f;
		};
		const auto fields = [&](const auto &p_fields, const std::vector<Str> &p_params, const std::vector<TyId> &p_args) {
			std::vector<Draft::Item> parts;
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
			} else if (const auto *sum = p_node.if_is<TyNode::Sum>(); sum && sum->role == f.role) {
				// A declared type has a value body (CoreK.Program.declKind).
				// Only a direct sum node can carry a protocol role.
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
				f.name = name;
				f.args = x.args;
				if (name == "Task") {
					f.holds = true;
					return plain(ValueKind::TASK, width::TASK);
				}
				if (name == "Ticket" && x.args.size() == 1) {
					f.inner = x.args[0];
					return plain(ValueKind::TICKET, width::TICKET);
				}
				if (name == "Type" && x.args.size() == 1) {
					return plain(ValueKind::TYPE, width::TYPE);
				}
				if (name == "Seg" && x.args.size() == 1) {
					f.holds = true;
					return plain(ValueKind::SEG, width::SEG);
				}
				if (name == "Unowned" && x.args.size() == 1 && (class_of(x.args[0]) || is_interface(x.args[0]))) {
					f.like = x.args[0];
					return f;
				}
				const bool array = name == "Array" && x.args.size() == 1;
				const bool table = name == "Dictionary" && x.args.size() == 2;
				for (const width::EngineType &e : width::ENGINE_TYPES) {
					if (name == e.name && name == "Signal" && x.args.size() == 1) {
						f.holds = true;
						return plain(ValueKind::SIGNAL, width::SIGNAL);
					}
					if (name == e.name && (x.args.empty() || array || table)) {
						f.holds = e.held;
						f.engine = x.args.empty() ? e.number : 0;
						return plain(array ? ValueKind::ARRAY : (table ? ValueKind::DICTIONARY : ValueKind::ENGINE), e.slots);
					}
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
				}
				if (const TypeDecl::Cls *c = class_of(t)) {
					f.holds = class_holds(name);
					f.scripts = c->bound;
					return c->bound ? plain(ValueKind::BINDING, width::BINDING) : plain(ValueKind::OBJECT, width::OBJECT);
				}
				if (is_interface(t)) {
					// Its object may be RefCounted (spec §8.2.1).
					f.holds = true;
					f.scripts = true;
					f.iface = true;
					return plain(ValueKind::BINDING, width::BINDING);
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
						if (std::none_of(f.cases.begin(), f.cases.end(), [&](const Draft::Arm &c) { return c.value == named.second; })) {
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
			case TyNode::TUPLE: {
				f.kind = ValueKind::TUPLE;
				f.cases = { { "fields", 0, {} } };
				for (TyId e : n.as<TyNode::Tuple>().elems) {
					f.cases[0].parts.push_back({ "_" + std::to_string(f.cases[0].parts.size()), e, 0, 0 });
				}
				return f;
			}
			case TyNode::SUM:
				f.role = n.as<TyNode::Sum>().role;
				[[fallthrough]];
			case TyNode::RECORD:
				return body(n, {}, {});
			case TyNode::BORROW:
				f.as = n.as<TyNode::Borrow>().a;
				return f;
			case TyNode::FUNC: {
				const TyNode::Func &g = n.as<TyNode::Func>();
				f.args = g.params;
				if (g.rest) {
					f.args.push_back(*g.rest);
				}
				f.args.push_back(g.res);
				f.holds = true;
				return plain(ValueKind::FUNC, width::FUNC);
			}
			default:
				return f;
		}
	}

	// Takes what the parts are into the draft of `t`.
	void complete(TyId t, Draft &f) const {
		const auto lacks = [&](TyId p_missing, Form::Why p_why) {
			f.width = NO_FORM;
			f.missing = p_missing;
			f.why = p_why;
		};
		// What `t` is made of has no form, or none yet: then it is `t` or has parts of it.
		const auto without = [&](TyId p_part) {
			const Draft &of = drafts[p_part];
			of.missing == NO_TYPE ? lacks(p_part, Form::ENDLESS) : lacks(of.missing, of.why);
		};
		if (const TyId as = f.as != NO_TYPE ? f.as : f.like; as != NO_TYPE) {
			const Draft &of = drafts[as];
			if (of.width == NO_FORM) {
				return without(as);
			}
			f.kind = of.kind;
			f.engine = of.engine;
			f.width = of.width;
			f.niche = of.niche;
			f.inner = of.inner;
			// A borrow and an Unowned view share the referent's bits. Neither
			// contributes a holding to a sum that carries it.
			f.holds = false;
			return;
		}
		if (f.width != NO_FORM) {
			return;
		}
		if (f.cases.empty()) {
			return lacks(t, Form::UNKNOWN);
		}
		uint64_t widest = 0;
		for (Draft::Arm &c : f.cases) {
			uint64_t at = 0;
			for (Draft::Item &part : c.parts) {
				if (part.type == NO_TYPE) {
					return lacks(t, Form::UNKNOWN);
				}
				if (drafts[part.type].width == NO_FORM) {
					return without(part.type);
				}
				part.offset = uint32_t(at);
				part.width = drafts[part.type].width;
				at += part.width;
				f.holds = f.holds || drafts[part.type].holds;
				if (at >= MAX_WIDTH) {
					return lacks(t, Form::WIDE);
				}
			}
			widest = std::max(widest, at);
		}
		f.tagged = f.cases.size() > 1;
		f.tag = f.tagged ? uint32_t(widest) : 0;
		f.width = uint32_t(widest) + (f.tagged ? width::TAG : 0);
	}

	// Each child already has its final layout. No name of a sum, or of a
	// constructor, participates in this decision.
	void compact(Draft &f) const {
		if (f.as != NO_TYPE || f.like != NO_TYPE) {
			return; // A view inherits the original layout.
		}
		switch (f.kind) {
			case ValueKind::OBJECT:
			case ValueKind::BINDING:
			case ValueKind::TASK:
			case ValueKind::FUNC:
				f.niche = { 0, 0, 1 };
				return;
			case ValueKind::BOOL:
				f.niche = { 0, 2, INT64_MAX };
				return;
			case ValueKind::ENUM: {
				// Use a gap in the nonnegative numbers. No +1 on INT64_MAX.
				std::vector<int64_t> used;
				for (const Draft::Arm &c : f.cases) {
					if (c.value >= 0 && c.value < INT64_MAX) {
						used.push_back(c.value);
					}
				}
				std::sort(used.begin(), used.end());
				int64_t first = 0;
				for (int64_t n : used) {
					if (n - first > f.niche.size()) {
						f.niche = { 0, first, n };
					}
					first = n + 1;
				}
				if (INT64_MAX - first > f.niche.size()) {
					f.niche = { 0, first, INT64_MAX };
				}
				return;
			}
			case ValueKind::TUPLE:
			case ValueKind::SUM:
				break;
			default:
				return;
		}
		// A separate tag provides its own unused range to an enclosing sum.
		if (f.tagged) {
			f.niche = { f.tag, int64_t(f.cases.size()), INT64_MAX };
		}
		uint32_t payload = NO_FORM;
		Niche best;
		for (uint32_t i = 0; i < f.cases.size(); i++) {
			if (f.cases[i].parts.empty()) {
				continue;
			}
			if (payload != NO_FORM) {
				return;
			}
			payload = i;
			for (const Draft::Item &part : f.cases[i].parts) {
				const Niche &part_niche = drafts[part.type].niche;
				if (part_niche.size() > best.size()) {
					best = part_niche;
					best.offset += part.offset;
				}
			}
		}
		if (payload == NO_FORM || best.size() < int64_t(f.cases.size() - 1)) {
			return;
		}
		if (f.tagged) {
			f.width -= width::TAG;
			f.tagged = false;
			f.tag = best.offset;
			f.payload = payload;
			for (Draft::Arm &c : f.cases) {
				if (c.parts.empty()) {
					c.value = best.first++;
				}
			}
		}
		f.niche = best;
	}

	// Drafts the type after those that it has parts of, without recursion, as
	// a program nests its types as deep as it likes.
	void make(TyId p_type, std::vector<bool> &r_seen, SumLayout p_layout) {
		struct Open {
			TyId type;
			Draft draft;
			std::vector<TyId> parts;
			size_t next = 0;
		};
		std::vector<Open> open;
		const auto start = [&](TyId t) {
			r_seen[t] = true;
			Open o{ t, shape(t), {} };
			for (TyId as : { o.draft.as, o.draft.like }) {
				if (as != NO_TYPE) {
					o.parts.push_back(as);
				}
			}
			for (const Draft::Arm &c : o.draft.cases) {
				for (const Draft::Item &part : c.parts) {
					if (part.type != NO_TYPE) {
						o.parts.push_back(part.type);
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
			complete(o.type, o.draft);
			if (p_layout == SumLayout::COMPACT && o.draft.width != NO_FORM) {
				compact(o.draft);
			}
			drafts[o.type] = std::move(o.draft);
			order.push_back(o.type);
			open.pop_back();
		}
	}
};

// Finds the record of each drafted type, or makes it. A type can lead back to
// itself through its arguments (a struct with an Array of itself), so the
// types that lead to each other are keyed together: each by all that it leads
// to among them, and by the records of what it leads to outside.
class Recorder {
public:
	const Maker &m;
	const std::vector<std::string> &texts;
	const uint32_t domain;
	TypeRecords &records;
	std::vector<const TypeRecord *> found;

	Recorder(const Maker &p_maker, const std::vector<std::string> &p_texts, uint32_t p_domain, TypeRecords &p_records) :
			m(p_maker), texts(p_texts), domain(p_domain), records(p_records), found(p_maker.drafts.size()) {}

	// A borrow is what it borrows.
	TyId shared(TyId t) const {
		while (t != NO_TYPE && m.drafts[t].as != NO_TYPE) {
			t = m.drafts[t].as;
		}
		return t;
	}

	void link() {
		const std::lock_guard<std::mutex> lock(records.mutex);
		number.assign(m.drafts.size(), 0);
		low = number;
		for (TyId t = 0; t < m.drafts.size(); t++) {
			if (number[t] == 0) {
				walk(t);
			}
		}
		// A borrow shares the record; the parts of a new record come before it.
		for (TyId t : m.order) {
			if (m.drafts[t].as != NO_TYPE) {
				found[t] = found[m.drafts[t].as];
			}
			const auto made = fresh.find(found[t]);
			if (made != fresh.end()) {
				if (made->second->holds) {
					records.hold(*made->second);
				}
				fresh.erase(made);
			}
		}
	}

private:
	std::vector<uint32_t> number, low; // Tarjan's algorithm.
	std::vector<TyId> stack;
	std::unordered_map<const TypeRecord *, TypeRecord *> fresh;
	uint32_t count = 0;

	// What the record of the type points to, in turn; NO_TYPE where it points nowhere.
	std::vector<TyId> leads(TyId t) const {
		std::vector<TyId> out;
		for (const Draft::Arm &c : m.drafts[t].cases) {
			for (const Draft::Item &part : c.parts) {
				out.push_back(shared(part.type));
			}
		}
		for (TyId a : m.drafts[t].args) {
			out.push_back(shared(a));
		}
		for (TyId &u : out) {
			u = u != NO_TYPE && m.drafts[u].width == NO_FORM ? NO_TYPE : u;
		}
		return out;
	}

	void walk(TyId p_root) {
		struct Open {
			TyId type;
			std::vector<TyId> leads;
			size_t next = 0;
		};
		std::vector<Open> open;
		const auto start = [&](TyId t) {
			number[t] = low[t] = ++count;
			stack.push_back(t);
			open.push_back({ t, leads(t) });
		};
		if (m.drafts[p_root].as != NO_TYPE || m.drafts[p_root].width == NO_FORM) {
			number[p_root] = ++count;
			return;
		}
		start(p_root);
		while (!open.empty()) {
			Open &o = open.back();
			if (o.next < o.leads.size()) {
				const TyId u = o.leads[o.next];
				if (u == NO_TYPE || found[u]) {
					o.next++;
				} else if (number[u] == 0) {
					start(u);
				} else {
					low[o.type] = std::min(low[o.type], low[u]);
					o.next++;
				}
				continue;
			}
			const TyId t = o.type;
			open.pop_back();
			if (low[t] == number[t]) {
				const auto first = std::find(stack.begin(), stack.end(), t);
				const std::vector<TyId> group(first, stack.end());
				stack.erase(first, stack.end());
				take(group);
			}
		}
	}

	// All that the record of `t` says, for one that leads back into its group
	// with the rest of the group behind it.
	std::string key(TyId t, const std::unordered_set<TyId> &p_group) const {
		std::string out;
		const auto put = [&](const std::string &p_text) { out += std::to_string(p_text.size()) + ":" + p_text; };
		const auto put_number = [&](uint64_t p_number) { out += std::to_string(p_number) + ","; };
		std::vector<TyId> seen{ t };
		for (size_t i = 0; i < seen.size(); i++) {
			const Draft &d = m.drafts[seen[i]];
			put(texts[seen[i]]);
			put(d.name);
			for (uint64_t x : { uint64_t(d.kind), uint64_t(d.role), uint64_t(d.engine), uint64_t(d.width), uint64_t(d.tag), uint64_t(d.tagged), uint64_t(d.payload), uint64_t(d.holds), uint64_t(d.iface), uint64_t(d.args.size()), uint64_t(d.cases.size()), uint64_t(d.scripts ? domain : 0) }) {
				put_number(x);
			}
			for (const Draft::Arm &c : d.cases) {
				put(c.tag);
				put_number(uint64_t(c.value));
				put_number(c.parts.size());
				for (const Draft::Item &part : c.parts) {
					put(part.name);
					put_number(part.offset);
				}
			}
			for (TyId u : leads(seen[i])) {
				if (u == NO_TYPE || !p_group.count(u)) {
					put_number(u == NO_TYPE ? 0 : uint64_t(uintptr_t(found[u])));
					continue;
				}
				const auto at = std::find(seen.begin(), seen.end(), u);
				out += "^";
				put_number(uint64_t(at - seen.begin()));
				if (at == seen.end()) {
					seen.push_back(u);
				}
			}
		}
		return out;
	}

	void take(const std::vector<TyId> &p_group) {
		const std::unordered_set<TyId> group(p_group.begin(), p_group.end());
		std::vector<std::string> keys;
		for (TyId t : p_group) {
			keys.push_back(key(t, group));
		}
		std::vector<std::pair<TyId, TypeRecord *>> made;
		for (size_t i = 0; i < p_group.size(); i++) {
			std::unique_ptr<TypeRecord> &record = records.by_key[keys[i]];
			if (!record) {
				record = std::make_unique<TypeRecord>();
				made.push_back({ p_group[i], record.get() });
				fresh[record.get()] = record.get();
			}
			found[p_group[i]] = record.get();
		}
		for (const auto &[t, r] : made) {
			const Draft &d = m.drafts[t];
			const auto record = [&](TyId u) { return shared(u) == NO_TYPE ? nullptr : found[shared(u)]; };
			r->text = texts[t];
			r->name = d.name;
			r->kind = d.kind;
			r->role = d.role;
			r->engine = d.engine;
			r->width = d.width;
			r->tag = d.tag;
			r->tagged = d.tagged;
			r->payload = d.payload;
			r->holds = d.holds;
			r->iface = d.iface;
			for (const Draft::Arm &c : d.cases) {
				Case of{ c.tag, c.value, {} };
				for (const Draft::Item &part : c.parts) {
					of.parts.push_back({ part.name, record(part.type), part.offset, part.width });
				}
				r->cases.push_back(std::move(of));
			}
			for (TyId a : d.args) {
				r->args.push_back(record(a));
			}
		}
	}
};

} // namespace

const Case &TypeRecord::case_of(const Slot *p_value) const {
	if (cases.size() == 1) {
		return cases.front();
	}
	const size_t other = payload == NO_FORM ? cases.size() - 1 : payload;
	for (size_t i = 0; i < cases.size(); i++) {
		if (i != other && int64_t(p_value[tag]) == cases[i].value) {
			return cases[i];
		}
	}
	return cases[other];
}

const Case *TypeRecord::find(const std::string &p_tag) const {
	for (const Case &c : cases) {
		if (c.tag == p_tag) {
			return &c;
		}
	}
	return nullptr;
}

bool make_forms(const Artifact &p_source, uint32_t p_domain, TypeRecords &p_records, std::vector<Form> &r_forms, std::string &r_error) {
	const std::vector<TyNode> &types = p_source.program.types;
	for (TyId t = 0; t < types.size(); t++) {
		TyNode node = types[t];
		if (const auto *sum = node.if_is<TyNode::Sum>(); sum && sum->role == SumRole::STORAGE) {
			const auto &arms = sum->arms;
			if (arms.size() != 2 || !arms[0].second.empty() || arms[1].second.size() != 1 ||
					p_source.str(arms[0].first) != "Empty" || p_source.str(arms[1].first) != "Full" || !p_source.str(arms[1].second[0].first).empty()) {
				r_error = "a storage result must be Empty or Full of one value";
				return false;
			}
		}
		std::optional<TyId> late;
		each_child(node, [&](TyId &c) { late = c >= t ? c : late; });
		if (late) {
			r_error = "type " + std::to_string(t) + " refers to type " + std::to_string(*late) + ", which does not come before it";
			return false;
		}
		if (const auto *sum = node.if_is<TyNode::Sum>(); sum && sum->role == SumRole::CONTEXT) {
			// The host constructs these two arms. A program cannot choose the
			// type of the serial or take ownership of the running task.
			const auto &arms = sum->arms;
			const auto named = [&](TyId id, const char *name) {
				const auto *n = types[id].if_is<TyNode::Named>();
				return n && n->args.empty() && p_source.str(n->name) == name;
			};
			const auto arm = [&](size_t i, const char *tag) {
				return p_source.str(arms[i].first) == tag && arms[i].second.size() == 1 &&
						p_source.str(arms[i].second.front().first).empty();
			};
			if (arms.size() != 2 || !arm(0, "sync") || !arm(1, "run") || !named(arms[0].second.front().second, "int")) {
				r_error = "Ctx requires sync(int) and run(&Task)";
				return false;
			}
			const auto *loan = types[arms[1].second.front().second].if_is<TyNode::Borrow>();
			if (!loan || !named(loan->a, "Task")) {
				r_error = "the run arm of Ctx must borrow Task";
				return false;
			}
		}
	}
	Maker maker(p_source);
	std::vector<bool> seen(types.size());
	for (TyId t = 0; t < types.size(); t++) {
		if (!seen[t]) {
			maker.make(t, seen, p_records.layout);
		}
	}
	const std::vector<std::string> texts = print_types(p_source, MAX_TEXT);
	for (TyId t : maker.order) {
		Draft &d = maker.drafts[t];
		// Whatever has such a type as a part or an argument is as long.
		if (d.width != NO_FORM && texts[t].empty()) {
			d.width = NO_FORM;
			d.missing = t;
			d.why = Form::WIDE;
		}
	}
	Recorder recorder(maker, texts, p_domain, p_records);
	recorder.link();
	r_forms.assign(types.size(), {});
	for (TyId t = 0; t < types.size(); t++) {
		const Draft &d = maker.drafts[t];
		Form &f = r_forms[t];
		f.record = recorder.found[t];
		if (const auto *sum = types[t].if_is<TyNode::Sum>(); sum && sum->role == SumRole::STORAGE) {
			r_forms[sum->arms[1].second[0].second].stored = f.record;
		}
		f.inner = d.inner;
		f.missing = d.missing;
		f.why = d.why;
		for (const Draft::Arm &c : maker.drafts[recorder.shared(t)].cases) {
			f.parts.emplace_back();
			for (const Draft::Item &part : c.parts) {
				f.parts.back().push_back(part.type);
			}
		}
	}
	return true;
}

} // namespace petrichor::exec
