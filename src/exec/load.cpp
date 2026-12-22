#include "exec/code.h"
#include "exec/print.h"
#include "ops/prims.gen.h"

#include <algorithm>
#include <map>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

// Turns an artifact into code. What it checks is what the bytes must satisfy
// for the code to stay inside its frames: every index in range, every
// construct known, the counts and widths of each move agreeing. Each operand
// is looked at once.

namespace petrichor::exec {

namespace {

using namespace k;

enum class Scalar : uint8_t {
	NONE,
	INT,
	BOOL,
	CTX, // Only isRun takes one.
};

struct PrimInfo {
	const char *name;
	Op op;
	uint32_t arity;
	Scalar result;
	Scalar args[2];
	Slot (*eval)(Slot, Slot); // Outside the code: a wake's check of the call key.
};

#define PETRICHOR_EVAL_1(m_c) [](Slot a, Slot) { return Slot(m_c(a)); }
#define PETRICHOR_EVAL_2(m_c) [](Slot a, Slot b) { return Slot(m_c(a, b)); }
const PrimInfo PRIMS[] = {
#define PETRICHOR_PRIM(m_name, m_c, m_arity, m_result, m_a0, m_a1) { #m_name, OP_PRIM_##m_name, m_arity, Scalar::m_result, { Scalar::m_a0, Scalar::m_a1 }, PETRICHOR_EVAL_##m_arity(m_c) },
#include "exec/prims.gen.inc"
#undef PETRICHOR_PRIM
};
#undef PETRICHOR_EVAL_1
#undef PETRICHOR_EVAL_2

// Bounds that keep a frame and a type of reasonable size.
constexpr uint32_t MAX_WIDTH = 1 << 16;
constexpr uint64_t MAX_FRAME = 1 << 20;

struct Layout {
	std::vector<uint32_t> offset; // Per variable; NO_SLOT when nothing defines it.
	std::vector<uint32_t> width;
	std::vector<TyId> type; // NO_TYPE when the definition names none (a fault or stop payload).
	std::unordered_map<Slot, uint32_t> literal_slot;
	uint32_t reads = 0; // Where the slots that a check reads into begin.
};

struct Move {
	uint32_t src, dst, width;
};

class Loader {
public:
	Image &image;
	Host &host;
	LoadError &error;
	const Program &p;
	std::vector<Layout> layouts;
	std::map<std::pair<uint32_t, std::vector<TyId>>, uint32_t> ask_sites;
	std::unordered_map<std::string, uint64_t> site_index;
	std::vector<bool> storage_used;
	std::unordered_map<std::string, uint32_t> storage_index; // By name, which is unique in Σ③ while no row has type arguments (sigma_known).

	Loader(Image &p_image, Host &p_host, LoadError &r_error) :
			image(p_image), host(p_host), error(r_error), p(p_image.source.program) {}

	bool fail(LoadError::Kind p_kind, const std::string &p_detail) {
		error = { p_kind, p_detail };
		return false;
	}

	const std::string &s(Str p_index) const { return image.str(p_index); }

	// What of Σ this executor does not run yet (CoreK.Program.pending). An
	// admitted program has none of it: the checker refuses it too.
	bool sigma_known() {
		const char *what = !p.units.empty() ? "rows of other units" : (!p.prims.empty() ? "listed primitives" : (!p.insts.empty() ? "calls at type arguments" : (!p.impls.empty() ? "calls through slots" : nullptr)));
		for (const Storage &st : p.storages) {
			what = !st.targs.empty() ? "storage families with type arguments" : (!st.wpres.empty() ? "preconditions of writing" : what);
		}
		for (const Request &r : p.requests) {
			what = !r.targs.empty() ? "requests with type arguments" : (r.enters ? "requests that name an entry" : what);
		}
		for (const Contract &c : p.contracts) {
			what = c.slot || !c.pres.empty() ? "slots" : what;
		}
		return !what || fail(LoadError::UNSUPPORTED, std::string("the program has ") + what);
	}

	// Types ------------------------------------------------------------

	const TyNode *node(TyId p_type) const { return p_type < p.types.size() ? &p.types[p_type] : nullptr; }

	bool is_named(TyId p_type, const char *p_name) const {
		const TyNode *n = node(p_type);
		return n && n->kind() == TyNode::NAMED && n->as<TyNode::Named>().args.empty() && s(n->as<TyNode::Named>().name) == p_name;
	}

	// A declared class, without arguments or with as many as it takes
	// (CoreK.Program.kindOf).
	bool is_class(TyId p_type) const {
		const TyNode *n = node(p_type);
		if (!n || n->kind() != TyNode::NAMED) {
			return false;
		}
		const TyNode::Named &named = n->as<TyNode::Named>();
		for (const TypeDecl &d : p.type_decls) {
			const TypeDecl::Cls *cls = d.if_is<TypeDecl::Cls>();
			if (cls && s(cls->name) == s(named.name)) {
				return named.args.empty() || named.args.size() == cls->params.size();
			}
		}
		return false;
	}

	// The form of a class's values: one that carries a binding for a class
	// declared bound (spec §8.2.2).
	uint32_t class_width(TyId p_type) const {
		const TypeDecl::Cls *cls = nullptr;
		for (const TypeDecl &d : p.type_decls) {
			const TypeDecl::Cls *c = d.if_is<TypeDecl::Cls>();
			cls = c && s(c->name) == s(node(p_type)->as<TyNode::Named>().name) ? c : cls;
		}
		return cls && cls->bound ? width::BINDING : width::OBJECT;
	}

	// The A of Empty+A, or NO_TYPE.
	TyId empty_plus(TyId p_type) const {
		const TyNode *n = node(p_type);
		return n && n->kind() == TyNode::EMPTY_PLUS ? n->as<TyNode::EmptyPlus>().a : NO_TYPE;
	}

	// The A of Ticket[A], or NO_TYPE.
	TyId ticket(TyId p_type) const {
		const TyNode *n = node(p_type);
		if (n && n->kind() == TyNode::NAMED && s(n->as<TyNode::Named>().name) == "Ticket" && n->as<TyNode::Named>().args.size() == 1) {
			return n->as<TyNode::Named>().args[0];
		}
		return NO_TYPE;
	}

	Scalar scalar(TyId p_type) const {
		return is_named(p_type, "int") ? Scalar::INT : (is_named(p_type, "bool") ? Scalar::BOOL : (is_named(p_type, "Ctx") ? Scalar::CTX : Scalar::NONE));
	}

	// The first type that is int, or &Task: what the sync and run arms of a
	// case on a Ctx bind (CoreK.ctxOf); NO_TYPE where the table has none.
	TyId int_type() const {
		for (TyId t = 0; t < p.types.size(); t++) {
			if (is_named(t, "int")) {
				return t;
			}
		}
		return NO_TYPE;
	}

	TyId task_ref_type() const {
		for (TyId t = 0; t < p.types.size(); t++) {
			if (p.types[t].kind() == TyNode::BORROW && is_named(p.types[t].as<TyNode::Borrow>().a, "Task")) {
				return t;
			}
		}
		return NO_TYPE;
	}

	bool load_types() {
		image.widths.assign(p.types.size(), NO_FORM);
		for (TyId t = 0; t < p.types.size(); t++) {
			const TyNode &n = p.types[t];
			std::vector<TyId> children;
			uint32_t w = NO_FORM;
			switch (n.kind()) {
				case TyNode::NAMED: {
					const TyNode::Named &named = n.as<TyNode::Named>();
					children = named.args;
					const std::string &name = s(named.name);
					if (named.args.empty()) {
						if (name == "int") {
							w = width::INT;
						} else if (name == "bool") {
							w = width::BOOL;
						} else if (name == "Fault") {
							w = width::FAULT;
						} else if (name == "Reason") {
							w = width::REASON;
						} else if (name == "Site") {
							w = width::SITE;
						} else if (name == "Ctx") {
							w = width::CTX;
						} else if (name == "Task") {
							w = width::TASK;
						} else if (is_class(t)) {
							w = class_width(t);
						}
					} else if (name == "Ticket" && named.args.size() == 1) {
						w = width::TICKET;
					} else if (name == "Task") {
						w = width::TASK;
					} else if (is_class(t)) {
						w = class_width(t);
					}
					break;
				}
				case TyNode::OPTION:
					children = { n.as<TyNode::Option>().a };
					w = is_class(children[0]) ? class_width(children[0]) : NO_FORM;
					break;
				case TyNode::RECORD:
					for (const auto &[name, type] : n.as<TyNode::Record>().fields) {
						children.push_back(type);
					}
					break;
				case TyNode::FUNC: {
					const TyNode::Func &f = n.as<TyNode::Func>();
					children = f.params;
					children.push_back(f.res);
					if (f.rest) {
						children.push_back(*f.rest);
					}
					break;
				}
				case TyNode::TUPLE:
					children = n.as<TyNode::Tuple>().elems;
					break;
				case TyNode::SUM:
					for (const auto &arm : n.as<TyNode::Sum>().arms) {
						for (const auto &[name, type] : arm.second) {
							children.push_back(type);
						}
					}
					break;
				case TyNode::EMPTY_PLUS:
					children = { n.as<TyNode::EmptyPlus>().a };
					break;
				case TyNode::BORROW:
					children = { n.as<TyNode::Borrow>().a };
					break;
				case TyNode::EXIST:
					children = { n.as<TyNode::Exist>().body };
					break;
			}
			// Children come first, so that no type holds itself.
			for (TyId c : children) {
				if (c >= t) {
					return fail(LoadError::MALFORMED, "type " + std::to_string(t) + " refers to type " + std::to_string(c) + ", which does not come before it");
				}
			}
			// A tuple is its items one after another (() takes no slot), Empty+A
			// is A's slots and a tag, &A is A's slots.
			if (n.kind() == TyNode::BORROW) {
				w = image.widths[children[0]];
			}
			if (n.kind() == TyNode::TUPLE || n.kind() == TyNode::EMPTY_PLUS) {
				uint64_t sum = n.kind() == TyNode::EMPTY_PLUS ? width::TAG : 0;
				for (TyId c : children) {
					sum += image.widths[c];
				}
				w = sum < MAX_WIDTH ? uint32_t(sum) : NO_FORM;
			}
			image.widths[t] = w;
		}
		return true;
	}

	// Variables --------------------------------------------------------

	bool define(const Entry &e, Layout &l, VarId x, TyId p_type, uint32_t p_width) {
		if (x >= e.vars.size()) {
			return fail(LoadError::MALFORMED, s(e.name) + ": variable " + std::to_string(x) + " is past the variable table");
		}
		if (p_width == NO_FORM) {
			return fail(LoadError::UNSUPPORTED, s(e.name) + ": " + s(e.vars[x]) + " has type " + (p_type == NO_TYPE ? "?" : image.type_text(p_type)) + ", which the executor has no form for");
		}
		if (l.width[x] != NO_FORM && l.width[x] != p_width) {
			return fail(LoadError::MALFORMED, s(e.name) + ": " + s(e.vars[x]) + " is defined with two widths");
		}
		l.width[x] = p_width;
		if (l.type[x] == NO_TYPE) {
			l.type[x] = p_type;
		}
		return true;
	}

	bool define_type(const Entry &e, Layout &l, VarId x, TyId p_type) {
		return define(e, l, x, p_type, image.width(p_type));
	}

	const Contract *contract_of(const std::string &p_name) const {
		for (const Contract &c : p.contracts) {
			if (s(c.name) == p_name) {
				return &c;
			}
		}
		return nullptr;
	}

	const Arm *find_arm(const std::vector<Arm> &p_arms, const char *p_tag) const {
		for (const Arm &a : p_arms) {
			if (s(a.tag) == p_tag) {
				return &a;
			}
		}
		return nullptr;
	}

	// The types that an atom stands for, where a definition gives one.
	TyId atom_type(const Layout &l, const Atom &a) const {
		const Atom::Var *v = a.if_is<Atom::Var>();
		return v && v->x < l.type.size() ? l.type[v->x] : NO_TYPE;
	}

	bool layout_entry(uint32_t p_entry) {
		const Entry &e = p.entries[p_entry];
		Layout &l = layouts[p_entry];
		const size_t n = e.vars.size();
		l.offset.assign(n, NO_SLOT);
		l.width.assign(n, NO_FORM);
		l.type.assign(n, NO_TYPE);
		// Parameters and statements name their types; arm payloads take theirs
		// from the edge, which may read a scrutinee or ticket defined above.
		for (const Block &b : e.blocks) {
			for (const auto &[x, t] : b.params) {
				if (!define_type(e, l, x, t)) {
					return false;
				}
			}
			for (const Stmt &st : b.stmts) {
				VarId x = 0;
				TyId t = 0;
				std::visit([&](const auto &v) { x = v.dst, t = v.ty; }, st.v);
				if (!define_type(e, l, x, t)) {
					return false;
				}
			}
		}
		for (const Block &b : e.blocks) {
			if (!layout_arms(e, l, b.edge)) {
				return false;
			}
		}
		uint64_t next = 0;
		for (size_t x = 0; x < n; x++) {
			if (l.width[x] != NO_FORM) {
				l.offset[x] = uint32_t(next);
				next += l.width[x];
				if (next > MAX_FRAME) {
					return fail(LoadError::UNSUPPORTED, s(e.name) + ": the frame is too large");
				}
			}
		}
		// A check loads each slot it reads, Empty+A, into slots of its own
		// after the variables, which every check of the entry reuses.
		l.reads = uint32_t(next);
		uint64_t reads = 0;
		for (const Block &b : e.blocks) {
			for (const Stmt &st : b.stmts) {
				if (st.kind() != Stmt::CHECK) {
					continue;
				}
				uint64_t sum = 0;
				for (const CArg &arg : st.as<Stmt::Check>().f.args) {
					if (arg.kind() != CArg::READ) {
						continue;
					}
					const uint32_t family = read_family(arg.as<CArg::Read>());
					if (family == NO_SLOT) {
						return fail(LoadError::MALFORMED, s(e.name) + ": a check reads " + s(arg.as<CArg::Read>().s) + ", which is no storage family");
					}
					const uint32_t content = image.width(p.storages[family].content);
					if (content == NO_FORM) {
						return fail(LoadError::UNSUPPORTED, s(p.storages[family].name) + " holds a type the executor has no form for");
					}
					sum += content + width::TAG;
				}
				reads = std::max(reads, sum);
			}
		}
		next += reads;
		if (next > MAX_FRAME) {
			return fail(LoadError::UNSUPPORTED, s(e.name) + ": the frame is too large");
		}
		EntryInfo &info = image.entries[p_entry];
		info.name = s(e.name);
		info.literal_base = uint32_t(next);
		info.contract = contract_of(info.name);
		if (!info.contract) {
			return fail(LoadError::MALFORMED, info.name + " has no contract");
		}
		info.counts = info.contract->delta.value_or(false);
		info.final = info.contract->final;
		if (e.blocks.empty()) {
			return fail(LoadError::MALFORMED, info.name + " has no block");
		}
		for (const auto &[x, t] : e.blocks[0].params) {
			info.param_slots.push_back(l.offset[x]);
			info.param_widths.push_back(l.width[x]);
		}
		return true;
	}

	bool layout_binds(const Entry &e, Layout &l, const Arm &p_arm, const std::vector<std::pair<TyId, uint32_t>> &p_payload) {
		if (p_arm.binds.size() != p_payload.size()) {
			return fail(LoadError::MALFORMED, s(e.name) + ": arm " + s(p_arm.tag) + " binds " + std::to_string(p_arm.binds.size()) + " of " + std::to_string(p_payload.size()));
		}
		for (size_t i = 0; i < p_payload.size(); i++) {
			if (!define(e, l, p_arm.binds[i], p_payload[i].first, p_payload[i].second)) {
				return false;
			}
		}
		return true;
	}

	std::vector<std::pair<TyId, uint32_t>> typed(const std::vector<TyId> &p_types) const {
		std::vector<std::pair<TyId, uint32_t>> out;
		for (TyId t : p_types) {
			out.push_back({ t, image.width(t) });
		}
		return out;
	}

	std::vector<std::pair<TyId, uint32_t>> exit_payload(const Contract &c, ExitKind p_kind) const {
		if (p_kind == ExitKind::OK) {
			return typed(c.outputs);
		}
		return { { NO_TYPE, p_kind == ExitKind::FAULT ? width::FAULT : width::REASON } };
	}

	static const char *exit_tag(ExitKind p_kind) {
		return p_kind == ExitKind::OK ? "ok" : (p_kind == ExitKind::FAULT ? "fault" : "stop");
	}

	bool layout_arms(const Entry &e, Layout &l, const Edge &p_edge) {
		switch (p_edge.kind()) {
			case Edge::CASE: {
				const Edge::Case &c = p_edge.as<Edge::Case>();
				const TyId a = empty_plus(atom_type(l, c.scrut));
				const bool ctx = is_named(atom_type(l, c.scrut), "Ctx");
				for (const Arm &arm : c.arms) {
					if (s(arm.tag) == "Full" && a != NO_TYPE && !layout_binds(e, l, arm, typed({ a }))) {
						return false;
					}
					if (ctx && s(arm.tag) == "sync" && !layout_binds(e, l, arm, { { int_type(), width::INT } })) {
						return false;
					}
					if (ctx && s(arm.tag) == "run" && !layout_binds(e, l, arm, { { task_ref_type(), width::TASK } })) {
						return false;
					}
				}
				return true;
			}
			case Edge::CALL: {
				const Edge::Call &c = p_edge.as<Edge::Call>();
				const Callee::Op *op = c.callee.if_is<Callee::Op>();
				if (!op || op->r.ref >= p.entries.size()) {
					return true; // Refused where the call is emitted.
				}
				const Contract *callee = contract_of(s(p.entries[op->r.ref].name));
				if (!callee) {
					return true;
				}
				for (const ExitSpec &x : callee->exits) {
					const Arm *arm = find_arm(c.arms, exit_tag(x.kind));
					if (arm && !layout_binds(e, l, *arm, exit_payload(*callee, x.kind))) {
						return false;
					}
				}
				return true;
			}
			case Edge::ASK: {
				const Edge::Ask &a = p_edge.as<Edge::Ask>();
				if (a.op.ref >= p.requests.size()) {
					return true;
				}
				for (const Reply &y : p.requests[a.op.ref].replies) {
					const Arm *arm = find_arm(a.arms, s(y.tag).c_str());
					if (arm && !layout_binds(e, l, *arm, typed(y.payload))) {
						return false;
					}
				}
				return true;
			}
			case Edge::PARK: {
				const Edge::Park &k = p_edge.as<Edge::Park>();
				const TyId a = ticket(atom_type(l, k.ticket));
				if (a == NO_TYPE) {
					return fail(LoadError::MALFORMED, s(e.name) + ": park needs a Ticket[A]");
				}
				return define_type(e, l, k.resume, a) && define(e, l, k.stop, NO_TYPE, width::REASON);
			}
			default:
				return true;
		}
	}

	// Code -------------------------------------------------------------

	std::vector<uint32_t> &code = image.code;
	// Operands that wait for the code of a block: (position, block).
	std::vector<std::pair<size_t, BlockId>> patches;

	void emit(std::initializer_list<uint32_t> p_words) { code.insert(code.end(), p_words); }

	bool atom(const Entry &e, uint32_t p_entry, const Atom &a, uint32_t &r_slot, uint32_t &r_width) {
		Layout &l = layouts[p_entry];
		if (const Atom::Var *v = a.if_is<Atom::Var>()) {
			if (v->x >= l.width.size() || l.width[v->x] == NO_FORM) {
				return fail(LoadError::MALFORMED, s(e.name) + ": a variable that nothing defines is read");
			}
			r_slot = l.offset[v->x];
			r_width = l.width[v->x];
			return true;
		}
		const Lit &lit = a.as<Atom::Lit>().l;
		Slot value;
		switch (lit.kind()) {
			case Lit::INT:
				value = Slot(lit.as<Lit::Int>().v);
				break;
			case Lit::BOOL:
				value = lit.as<Lit::Bool>().b;
				break;
			case Lit::LOC: {
				const std::string text = print_loc(image.source, lit.as<Lit::Loc>().l);
				auto [it, added] = site_index.try_emplace(text, image.sites.size());
				if (added) {
					image.sites.push_back(text);
				}
				value = it->second;
				break;
			}
			default:
				return fail(LoadError::UNSUPPORTED, s(e.name) + ": a literal of a kind the executor has no form for");
		}
		EntryInfo &info = image.entries[p_entry];
		auto [it, added] = l.literal_slot.try_emplace(value, uint32_t(info.literal_base + info.literals.size()));
		if (added) {
			info.literals.push_back(value);
		}
		r_slot = it->second;
		r_width = 1;
		return true;
	}

	bool expect(const Entry &e, uint32_t p_got, uint32_t p_want, const char *p_what) {
		return p_got == p_want || fail(LoadError::MALFORMED, s(e.name) + ": " + p_what + " has " + std::to_string(p_got) + " slots where " + std::to_string(p_want) + " are due");
	}

	// The operands (slot width)* of atoms that fill the given widths.
	bool operands(const Entry &e, uint32_t p_entry, const std::vector<Atom> &p_atoms, const std::vector<uint32_t> &p_widths, const char *p_what, std::vector<uint32_t> &r_out) {
		if (p_atoms.size() != p_widths.size()) {
			return fail(LoadError::MALFORMED, s(e.name) + ": " + p_what + " takes " + std::to_string(p_widths.size()) + " values, given " + std::to_string(p_atoms.size()));
		}
		for (size_t i = 0; i < p_atoms.size(); i++) {
			uint32_t slot, w;
			if (p_widths[i] == NO_FORM) {
				return fail(LoadError::UNSUPPORTED, s(e.name) + ": " + p_what + " takes a type the executor has no form for");
			}
			if (!atom(e, p_entry, p_atoms[i], slot, w) || !expect(e, w, p_widths[i], p_what)) {
				return false;
			}
			r_out.push_back(slot);
			r_out.push_back(w);
		}
		return true;
	}

	std::vector<uint32_t> widths_of(const std::vector<TyId> &p_types) const {
		std::vector<uint32_t> out;
		for (TyId t : p_types) {
			out.push_back(image.width(t));
		}
		return out;
	}

	// A pc for the target: its block's code when it moves nothing, else a
	// JUMP emitted here. The pc goes to code[p_at] now or once the block has
	// code.
	bool target(const Entry &e, uint32_t p_entry, const Target &t, size_t p_at) {
		if (t.block >= e.blocks.size()) {
			return fail(LoadError::MALFORMED, s(e.name) + ": a target past the blocks");
		}
		const Layout &l = layouts[p_entry];
		const auto &params = e.blocks[t.block].params;
		if (t.args.size() != params.size()) {
			return fail(LoadError::MALFORMED, s(e.name) + ": " + s(e.blocks[t.block].name) + " takes " + std::to_string(params.size()) + " values");
		}
		std::vector<Move> moves;
		for (size_t i = 0; i < params.size(); i++) {
			uint32_t slot, w;
			if (!atom(e, p_entry, t.args[i], slot, w) || !expect(e, w, l.width[params[i].first], "a target argument")) {
				return false;
			}
			if (w && slot != l.offset[params[i].first]) {
				moves.push_back({ slot, l.offset[params[i].first], w });
			}
		}
		if (moves.empty()) {
			patches.push_back({ p_at, t.block });
			return true;
		}
		code[p_at] = uint32_t(code.size());
		jump(moves, t.block);
		return true;
	}

	static bool overlap(const Move &a_dst, const Move &b_src) {
		return a_dst.dst < b_src.src + b_src.width && b_src.src < a_dst.dst + a_dst.width;
	}

	// Moves all at once (spec §8.2.3 第 1 条: parallel binding).
	void jump(std::vector<Move> moves, BlockId p_block) {
		bool hazard = false;
		for (size_t i = 0; i < moves.size(); i++) {
			for (size_t j = i + 1; j < moves.size(); j++) {
				hazard = hazard || overlap(moves[i], moves[j]);
			}
		}
		if (hazard && moves.size() == 2 && !overlap(moves[1], moves[0])) {
			std::swap(moves[0], moves[1]);
			hazard = false;
		}
		const bool narrow = !hazard && moves.size() <= 2 && moves[0].width == 1 && moves.back().width == 1;
		patches.push_back({ code.size() + 1, p_block });
		if (narrow && moves.size() == 1) {
			emit({ OP_JUMP1, 0, moves[0].src, moves[0].dst });
		} else if (narrow) {
			emit({ OP_JUMP2, 0, moves[0].src, moves[0].dst, moves[1].src, moves[1].dst });
		} else {
			emit({ OP_JUMPN, 0, uint32_t(moves.size()), hazard });
			for (const Move &m : moves) {
				emit({ m.src, m.dst, m.width });
			}
		}
	}

	// An arm record: pc k (dst width)*k.
	bool arm(const Entry &e, uint32_t p_entry, const Arm &p_arm, size_t p_offset_at, size_t p_instruction) {
		const Layout &l = layouts[p_entry];
		code[p_offset_at] = uint32_t(code.size() - p_instruction);
		const size_t record = code.size();
		emit({ 0, uint32_t(p_arm.binds.size()) });
		for (VarId x : p_arm.binds) {
			emit({ l.offset[x], l.width[x] });
		}
		return target(e, p_entry, p_arm.target, record);
	}

	bool statement(const Entry &e, uint32_t p_entry, const Stmt &st) {
		const Layout &l = layouts[p_entry];
		switch (st.kind()) {
			case Stmt::PURE: {
				const Stmt::Pure &x = st.as<Stmt::Pure>();
				const TyId a = empty_plus(x.ty);
				const std::string &name = s(x.op.name);
				if (a != NO_TYPE && (name == "Full" || name == "Empty")) {
					if (name == "Empty") {
						return x.args.empty() ? (emit({ OP_EMPTY, l.offset[x.dst], image.width(a) }), true) : fail(LoadError::MALFORMED, s(e.name) + ": Empty takes nothing");
					}
					std::vector<uint32_t> ops;
					if (!operands(e, p_entry, x.args, { image.width(a) }, "Full", ops)) {
						return false;
					}
					emit({ OP_FULL, l.offset[x.dst], ops[0], ops[1] });
					return true;
				}
				// view(x): x as a value of its class's base, which reads the same
				// slots (spec §8.2.1).
				if (name == "view") {
					uint32_t slot, w;
					TyId inner;
					const auto reference = [&](TyId t) {
						const ValueKind kind = image.kind(t, inner);
						return kind == ValueKind::OBJECT || kind == ValueKind::BINDING || kind == ValueKind::TASK;
					};
					if (x.args.size() != 1 || !atom(e, p_entry, x.args[0], slot, w) || !reference(x.ty) || !reference(atom_type(l, x.args[0])) || w != image.width(x.ty)) {
						return fail(LoadError::MALFORMED, s(e.name) + ": view takes one reference and gives one of the same slots");
					}
					emit({ OP_MOVE, l.offset[x.dst], slot, w });
					return true;
				}
				if (!x.op.args.empty()) {
					return fail(LoadError::UNSUPPORTED, s(e.name) + ": " + name + " with static arguments");
				}
				std::vector<uint32_t> slots;
				std::vector<Scalar> kinds;
				for (const Atom &a : x.args) {
					uint32_t slot, w;
					if (!atom(e, p_entry, a, slot, w)) {
						return false;
					}
					slots.push_back(slot);
					kinds.push_back(atom_scalar(l, a));
				}
				return primitive(e, name, l.offset[x.dst], scalar(x.ty), slots, kinds);
			}
			case Stmt::LOAD:
			case Stmt::SWAP: {
				const bool swap = st.kind() == Stmt::SWAP;
				const OpRef &op = swap ? st.as<Stmt::Swap>().op : st.as<Stmt::Load>().op;
				const std::vector<Atom> &args = swap ? st.as<Stmt::Swap>().args : st.as<Stmt::Load>().args;
				const VarId dst = swap ? st.as<Stmt::Swap>().dst : st.as<Stmt::Load>().dst;
				if (op.ref >= p.storages.size()) {
					return fail(LoadError::MALFORMED, s(e.name) + ": no storage family " + s(op.name));
				}
				if (!op.args.empty()) {
					return fail(LoadError::UNSUPPORTED, s(e.name) + ": " + s(op.name) + " with static arguments");
				}
				const Storage &family = p.storages[op.ref];
				const uint32_t content = image.width(family.content);
				if (content == NO_FORM) {
					return fail(LoadError::UNSUPPORTED, s(family.name) + " holds a type the executor has no form for");
				}
				if (!expect(e, l.width[dst], content + width::TAG, "the result of a load or swap")) {
					return false;
				}
				std::vector<uint32_t> ops;
				if (!operands(e, p_entry, args, widths_of(family.locators), "a storage locator", ops)) {
					return false;
				}
				storage_used[op.ref] = true;
				emit({ swap ? OP_SWAP : OP_LOAD, op.ref, l.offset[dst], uint32_t(args.size()) });
				code.insert(code.end(), ops.begin(), ops.end());
				if (swap) {
					uint32_t slot = NO_SLOT, w = content;
					if (st.as<Stmt::Swap>().new_ && !atom(e, p_entry, *st.as<Stmt::Swap>().new_, slot, w)) {
						return false;
					}
					if (!expect(e, w, content, "the value stored")) {
						return false;
					}
					code.push_back(slot);
				}
				return true;
			}
			case Stmt::CHECK:
				return check(e, p_entry, st.as<Stmt::Check>());
		}
		return fail(LoadError::MALFORMED, s(e.name) + ": a statement of no known kind");
	}

	// The kind of an atom's one slot: a literal's own, a variable's by its type.
	Scalar atom_scalar(const Layout &l, const Atom &a) const {
		const Atom::Lit *lit = a.if_is<Atom::Lit>();
		if (!lit) {
			return scalar(atom_type(l, a));
		}
		return lit->l.kind() == Lit::INT ? Scalar::INT : (lit->l.kind() == Lit::BOOL ? Scalar::BOOL : Scalar::NONE);
	}

	// PRIM_x dst a0 [a1] on operands of the kinds that x takes.
	bool primitive(const Entry &e, const std::string &p_name, uint32_t p_dst, Scalar p_result, const std::vector<uint32_t> &p_slots, const std::vector<Scalar> &p_kinds) {
		// isRun(c), which Lean's Σ④ has for facts (CoreK.Prim.isRun) and the op
		// table has not: the tag of the Ctx, 1 for run(t).
		if (p_name == "isRun") {
			if (p_slots.size() != 1 || p_kinds[0] != Scalar::CTX || p_result != Scalar::BOOL) {
				return fail(LoadError::MALFORMED, s(e.name) + ": isRun takes a Ctx and gives a bool");
			}
			emit({ OP_MOVE, p_dst, p_slots[0] + width::TASK, 1 });
			return true;
		}
		const PrimInfo *prim = nullptr;
		for (const PrimInfo &q : PRIMS) {
			prim = p_name == q.name ? &q : prim;
		}
		if (!prim) {
			return fail(LoadError::UNBOUND, s(e.name) + ": no primitive " + p_name);
		}
		if (p_slots.size() != prim->arity || p_result != prim->result) {
			return fail(LoadError::MALFORMED, s(e.name) + ": " + p_name + " takes other operands or gives another type");
		}
		for (uint32_t i = 0; i < prim->arity; i++) {
			if (p_kinds[i] != prim->args[i]) {
				return fail(LoadError::MALFORMED, s(e.name) + ": operand " + std::to_string(i) + " of " + p_name + " has another type");
			}
		}
		code.push_back(prim->op);
		code.push_back(p_dst);
		code.insert(code.end(), p_slots.begin(), p_slots.end());
		return true;
	}

	// An int or bool literal of a precondition, or false.
	static bool pre_literal(const PArg &p_arg, Slot &r_value, Scalar &r_kind) {
		const PArg::Lit *lit = p_arg.if_is<PArg::Lit>();
		if (!lit || (lit->l.kind() != Lit::INT && lit->l.kind() != Lit::BOOL)) {
			return false;
		}
		r_value = lit->l.kind() == Lit::INT ? Slot(lit->l.as<Lit::Int>().v) : Slot(lit->l.as<Lit::Bool>().b);
		r_kind = lit->l.kind() == Lit::INT ? Scalar::INT : Scalar::BOOL;
		return true;
	}

	// Σ's call key's preconditions, which a wake checks on the store before it
	// takes a park's resume arm (spec §8.2.3 第 5 点). They name no operand.
	bool call_pres() {
		for (const Pre &pre : p.call_pres) {
			CallPre out{ nullptr, {} };
			std::vector<Scalar> kinds;
			for (const PLeaf &leaf : pre.args) {
				Slot value = 0;
				Scalar kind = Scalar::NONE;
				const PLeaf::Read *read = leaf.if_is<PLeaf::Read>();
				if (!read) {
					if (!pre_literal(leaf.as<PLeaf::Val>().a, value, kind)) {
						return fail(LoadError::UNSUPPORTED, "call direct: a precondition on an operand or on a literal other than int or bool");
					}
					out.leaves.push_back({ NO_FORM, value, {} });
					kinds.push_back(kind);
					continue;
				}
				const auto it = read->targs.empty() ? storage_index.find(s(read->s)) : storage_index.end();
				const Storage *st = it == storage_index.end() ? nullptr : &p.storages[it->second];
				if (!st || st->locators.size() != read->locs.size() || image.width(st->content) != 1) {
					return fail(LoadError::UNSUPPORTED, "call direct: a precondition reads " + s(read->s) + ", which is no family of one-slot content on these locators");
				}
				std::vector<Slot> locators;
				for (size_t i = 0; i < read->locs.size(); i++) {
					if (!pre_literal(read->locs[i], value, kind) || image.width(st->locators[i]) != 1) {
						return fail(LoadError::UNSUPPORTED, "call direct: a locator of " + s(read->s) + " other than an int or bool literal");
					}
					locators.push_back(value);
				}
				storage_used[it->second] = true;
				out.leaves.push_back({ it->second, 0, locators });
				kinds.push_back(scalar(st->content));
			}
			const std::string &name = s(pre.check);
			if (name.empty()) {
				if (kinds.size() != 1 || kinds[0] != Scalar::BOOL) {
					return fail(LoadError::MALFORMED, "call direct: a precondition without a primitive is one bool");
				}
			} else {
				const PrimInfo *prim = nullptr;
				for (const PrimInfo &q : PRIMS) {
					prim = name == q.name ? &q : prim;
				}
				if (!prim || prim->result != Scalar::BOOL || kinds.size() != prim->arity || kinds[0] != prim->args[0] || (prim->arity == 2 && kinds[1] != prim->args[1])) {
					return fail(LoadError::MALFORMED, "call direct: " + name + " is no check on these leaves");
				}
				out.prim = prim->eval;
			}
			image.call_pres.push_back(std::move(out));
		}
		return true;
	}

	uint32_t read_family(const CArg::Read &p_read) const {
		const auto it = p_read.targs.empty() ? storage_index.find(s(p_read.s)) : storage_index.end();
		return it == storage_index.end() ? NO_SLOT : it->second;
	}

	// x: bool = check TERM, on the store now: each slot it reads is loaded,
	// the primitive (or the one bool) is computed on the contents, and an
	// Empty slot makes it false (spec §8.2.3). The facts of blocks need no
	// code: admission keeps them.
	bool check(const Entry &e, uint32_t p_entry, const Stmt::Check &x) {
		const Layout &l = layouts[p_entry];
		if (scalar(x.ty) != Scalar::BOOL) {
			return fail(LoadError::MALFORMED, s(e.name) + ": a check gives a bool");
		}
		std::vector<uint32_t> slots, tags;
		std::vector<Scalar> kinds;
		uint32_t at = l.reads;
		for (const CArg &arg : x.f.args) {
			switch (arg.kind()) {
				case CArg::VAR:
				case CArg::LIT: {
					const Atom a = arg.kind() == CArg::VAR ? Atom{ Atom::Var{ arg.as<CArg::Var>().x } } : Atom{ Atom::Lit{ arg.as<CArg::Lit>().l } };
					uint32_t slot, w;
					const Scalar kind = atom_scalar(l, a);
					if (!atom(e, p_entry, a, slot, w) || !expect(e, w, kind == Scalar::CTX ? width::CTX : 1, "an operand of a check")) {
						return false;
					}
					slots.push_back(slot);
					kinds.push_back(kind);
					break;
				}
				case CArg::READ: {
					const CArg::Read &r = arg.as<CArg::Read>();
					const uint32_t family = read_family(r);
					const Storage &st = p.storages[family];
					const uint32_t content = image.width(st.content);
					if (content != 1) {
						return fail(LoadError::UNSUPPORTED, s(e.name) + ": a check reads " + s(st.name) + ", whose content is not one slot");
					}
					std::vector<uint32_t> ops;
					if (!operands(e, p_entry, r.locs, widths_of(st.locators), "a storage locator", ops)) {
						return false;
					}
					storage_used[family] = true;
					emit({ OP_READ, family, at, uint32_t(r.locs.size()) });
					code.insert(code.end(), ops.begin(), ops.end());
					slots.push_back(at);
					tags.push_back(at + content);
					kinds.push_back(scalar(st.content));
					at += content + width::TAG;
					break;
				}
			}
		}
		const std::string &name = s(x.f.pred);
		if (name.empty()) {
			if (kinds.size() != 1 || kinds[0] != Scalar::BOOL) {
				return fail(LoadError::MALFORMED, s(e.name) + ": a check without a primitive takes one bool");
			}
			emit({ OP_MOVE, l.offset[x.dst], slots[0], 1 });
		} else if (!primitive(e, name, l.offset[x.dst], Scalar::BOOL, slots, kinds)) {
			return false;
		}
		if (!tags.empty()) {
			emit({ OP_ALL, l.offset[x.dst], uint32_t(tags.size()) });
			code.insert(code.end(), tags.begin(), tags.end());
		}
		return true;
	}

	bool hand(const Entry &e, uint32_t p_entry, const std::vector<VarId> &p_hand) {
		const Layout &l = layouts[p_entry];
		if (!p_hand.empty() && !image.entries[p_entry].final) {
			return fail(LoadError::MALFORMED, s(e.name) + ": only a final exit hands holdings on");
		}
		code.push_back(uint32_t(p_hand.size()));
		for (VarId x : p_hand) {
			if (x >= l.width.size() || l.width[x] == NO_FORM) {
				return fail(LoadError::MALFORMED, s(e.name) + ": hand lists a variable that nothing defines");
			}
			emit({ l.offset[x], l.width[x], l.type[x] });
		}
		return true;
	}

	bool allows(const Entry &e, uint32_t p_entry, ExitKind p_kind) {
		for (const ExitSpec &x : image.entries[p_entry].contract->exits) {
			if (x.kind == p_kind) {
				return true;
			}
		}
		return fail(LoadError::MALFORMED, s(e.name) + ": its contract has no " + exit_tag(p_kind) + " exit");
	}

	bool edge(const Entry &e, uint32_t p_entry, const Edge &p_edge) {
		const size_t at = code.size();
		switch (p_edge.kind()) {
			case Edge::JUMP:
				emit({ OP_JUMP, 0 });
				return target(e, p_entry, p_edge.as<Edge::Jump>().t, at + 1);
			case Edge::CASE: {
				const Edge::Case &c = p_edge.as<Edge::Case>();
				uint32_t slot, w;
				if (!atom(e, p_entry, c.scrut, slot, w)) {
					return false;
				}
				const TyId type = atom_type(layouts[p_entry], c.scrut);
				const Atom::Lit *lit = c.scrut.if_is<Atom::Lit>();
				if ((lit && lit->l.kind() == Lit::BOOL) || scalar(type) == Scalar::BOOL) {
					const Arm *yes = find_arm(c.arms, "true");
					const Arm *no = find_arm(c.arms, "false");
					if (!yes || !no || !yes->binds.empty() || !no->binds.empty()) {
						return fail(LoadError::MALFORMED, s(e.name) + ": a case on a bool needs the arms true() and false()");
					}
					emit({ OP_BR, slot, 0, 0 });
					return target(e, p_entry, yes->target, at + 2) && target(e, p_entry, no->target, at + 3);
				}
				const Layout &l = layouts[p_entry];
				if (is_named(type, "Ctx")) {
					const Arm *sync = find_arm(c.arms, "sync");
					const Arm *run = find_arm(c.arms, "run");
					if (!sync || !run || sync->binds.size() != 1 || run->binds.size() != 1) {
						return fail(LoadError::MALFORMED, s(e.name) + ": a case on Ctx needs the arms sync(i) and run(t)");
					}
					emit({ OP_CASE, slot, width::CTX - width::TAG, 0, l.offset[sync->binds[0]], 0, l.offset[run->binds[0]] });
					return target(e, p_entry, sync->target, at + 3) && target(e, p_entry, run->target, at + 5);
				}
				const TyId a = empty_plus(type);
				const Arm *empty = find_arm(c.arms, "Empty");
				const Arm *full = find_arm(c.arms, "Full");
				if (a == NO_TYPE) {
					return fail(LoadError::UNSUPPORTED, s(e.name) + ": a case on a type other than bool, Empty+A or Ctx");
				}
				if (!empty || !full || !empty->binds.empty() || full->binds.size() != 1) {
					return fail(LoadError::MALFORMED, s(e.name) + ": a case on Empty+A needs the arms Empty() and Full(x)");
				}
				emit({ OP_CASE, slot, image.width(a), 0, NO_SLOT, 0, l.offset[full->binds[0]] });
				return target(e, p_entry, empty->target, at + 3) && target(e, p_entry, full->target, at + 5);
			}
			case Edge::CALL: {
				const Edge::Call &c = p_edge.as<Edge::Call>();
				const Callee::Op *op = c.callee.if_is<Callee::Op>();
				if (!op) {
					return fail(LoadError::UNSUPPORTED, s(e.name) + ": a call through a function value");
				}
				if (op->r.ref >= p.entries.size() || !op->r.args.empty()) {
					return fail(LoadError::MALFORMED, s(e.name) + ": a call to no entry of the program");
				}
				const EntryInfo &callee = image.entries[op->r.ref];
				if (callee.final) {
					return fail(LoadError::MALFORMED, s(e.name) + ": a call to " + callee.name + ", which a task or the host starts");
				}
				std::vector<uint32_t> ops;
				if (!operands(e, p_entry, c.args, callee.param_widths, "a call", ops)) {
					return false;
				}
				emit({ OP_CALL, op->r.ref, 0, 0, 0, uint32_t(c.args.size()) });
				for (size_t i = 0; i < c.args.size(); i++) {
					emit({ ops[2 * i], callee.param_slots[i], ops[2 * i + 1] });
				}
				// A sync context never stops: a caller that runs only in sync(i)
				// takes no stop arm (spec §8.2.3 第 5 点; CoreK.checkEdge). The run
				// is STUCK where a stop meets no arm, which only a program that no
				// checker admitted reaches.
				bool may_run = false;
				for (ExecCtx x : image.entries[p_entry].contract->ctxs) {
					may_run = may_run || x == ExecCtx::RUN;
				}
				for (const ExitSpec &x : callee.contract->exits) {
					const Arm *a = find_arm(c.arms, exit_tag(x.kind));
					if (!a && x.kind == ExitKind::STOP && !may_run) {
						continue;
					}
					if (!a) {
						return fail(LoadError::MALFORMED, s(e.name) + ": the call to " + callee.name + " has no arm " + exit_tag(x.kind));
					}
					if (!arm(e, p_entry, *a, at + 2 + uint32_t(x.kind), at)) {
						return false;
					}
				}
				return true;
			}
			case Edge::ASK: {
				const Edge::Ask &a = p_edge.as<Edge::Ask>();
				if (a.op.ref >= p.requests.size()) {
					return fail(LoadError::MALFORMED, s(e.name) + ": no request " + s(a.op.name));
				}
				const Request &r = p.requests[a.op.ref];
				std::vector<uint32_t> ops;
				if (!operands(e, p_entry, a.args, widths_of(r.params), "a request", ops)) {
					return false;
				}
				uint32_t site;
				if (!ask_site(a.op.ref, a.op.args, site)) {
					return false;
				}
				uint32_t payload = 0;
				for (const Reply &y : r.replies) {
					uint32_t w = 0;
					for (TyId t : y.payload) {
						w += image.width(t);
					}
					payload = std::max(payload, w);
				}
				emit({ OP_ASK, site, payload, uint32_t(a.args.size()) });
				code.insert(code.end(), ops.begin(), ops.end());
				code.push_back(uint32_t(r.replies.size()));
				const size_t offsets = code.size();
				code.resize(code.size() + r.replies.size());
				for (size_t i = 0; i < r.replies.size(); i++) {
					const Arm *y = find_arm(a.arms, s(r.replies[i].tag).c_str());
					if (!y) {
						return fail(LoadError::MALFORMED, s(e.name) + ": " + s(r.name) + " has no arm " + s(r.replies[i].tag));
					}
					if (!arm(e, p_entry, *y, offsets + i, at)) {
						return false;
					}
				}
				return true;
			}
			case Edge::PARK: {
				const Edge::Park &k = p_edge.as<Edge::Park>();
				uint32_t slot, w;
				if (!atom(e, p_entry, k.ticket, slot, w)) {
					return false;
				}
				// Only a task body parks: its own frame sleeps, and no call enters
				// it (spec §8.2.3 第 5 点; CoreK.checkEdge, inv5/park).
				if (!image.entries[p_entry].final) {
					return fail(LoadError::MALFORMED, s(e.name) + ": a park outside a task body");
				}
				const Layout &l = layouts[p_entry];
				emit({ OP_PARK, slot, 0, l.offset[k.resume], l.width[k.resume], 0, l.offset[k.stop], l.type[k.resume], NO_SLOT });
				return target(e, p_entry, k.on_resume, at + 2) && target(e, p_entry, k.on_stop, at + 5) && (!k.on_deep || target(e, p_entry, *k.on_deep, at + 8));
			}
			case Edge::END_OK: {
				const Edge::EndOk &x = p_edge.as<Edge::EndOk>();
				std::vector<uint32_t> ops;
				if (!allows(e, p_entry, ExitKind::OK) || !operands(e, p_entry, x.vals, widths_of(image.entries[p_entry].contract->outputs), "ok", ops)) {
					return false;
				}
				emit({ OP_END_OK, uint32_t(x.vals.size()) });
				code.insert(code.end(), ops.begin(), ops.end());
				return hand(e, p_entry, x.hand);
			}
			case Edge::END_FAULT:
			case Edge::END_STOP: {
				const bool fault = p_edge.kind() == Edge::END_FAULT;
				const Atom &a = fault ? p_edge.as<Edge::EndFault>().a : p_edge.as<Edge::EndStop>().a;
				uint32_t slot, w;
				if (!allows(e, p_entry, fault ? ExitKind::FAULT : ExitKind::STOP) || !atom(e, p_entry, a, slot, w) || !expect(e, w, 1, fault ? "fault" : "stop")) {
					return false;
				}
				emit({ fault ? OP_END_FAULT : OP_END_STOP, slot });
				return hand(e, p_entry, fault ? p_edge.as<Edge::EndFault>().hand : p_edge.as<Edge::EndStop>().hand);
			}
		}
		return fail(LoadError::MALFORMED, s(e.name) + ": an edge of no known kind");
	}

	bool ask_site(uint32_t p_request, const std::vector<TyId> &p_static, uint32_t &r_site) {
		auto [it, added] = ask_sites.try_emplace({ p_request, p_static }, uint32_t(image.asks.size()));
		if (added) {
			for (TyId t : p_static) {
				if (t >= p.types.size()) {
					return fail(LoadError::MALFORMED, "a static argument past the types");
				}
			}
			RequestFn fn{};
			std::string why;
			if (!host.bind_request(image, p_request, p_static, fn, why)) {
				return fail(LoadError::UNBOUND, image.request_text(p_request) + ": " + why);
			}
			image.asks.push_back(fn);
		}
		r_site = it->second;
		return true;
	}

	bool emit_entry(uint32_t p_entry) {
		const Entry &e = p.entries[p_entry];
		EntryInfo &info = image.entries[p_entry];
		patches.clear();
		std::vector<uint32_t> block_pc(e.blocks.size());
		for (size_t b = 0; b < e.blocks.size(); b++) {
			block_pc[b] = uint32_t(code.size());
			for (const Stmt &st : e.blocks[b].stmts) {
				if (!statement(e, p_entry, st)) {
					return false;
				}
			}
			if (!edge(e, p_entry, e.blocks[b].edge)) {
				return false;
			}
		}
		for (const auto &[at, block] : patches) {
			code[at] = block_pc[block];
		}
		info.start = block_pc[0];
		info.slots = info.literal_base + uint32_t(info.literals.size());
		return true;
	}

	bool run() {
		if (!sigma_known() || !load_types()) {
			return false;
		}
		std::string foreign;
		if (!host.check_sigma(image, foreign)) {
			return fail(LoadError::UNBOUND, foreign);
		}
		for (uint32_t i = 0; i < p.storages.size(); i++) {
			storage_index.try_emplace(s(p.storages[i].name), i);
		}
		image.entries.resize(p.entries.size());
		layouts.resize(p.entries.size());
		for (uint32_t i = 0; i < p.entries.size(); i++) {
			if (!layout_entry(i)) {
				return false;
			}
		}
		storage_used.assign(p.storages.size(), false);
		for (uint32_t i = 0; i < p.entries.size(); i++) {
			if (!emit_entry(i)) {
				return false;
			}
		}
		if (!call_pres()) {
			return false;
		}
		image.storages.resize(p.storages.size());
		for (uint32_t i = 0; i < p.storages.size(); i++) {
			std::string why;
			if (storage_used[i] && !host.bind_storage(image, i, image.storages[i], why)) {
				return fail(LoadError::UNBOUND, image.storage_text(i) + ": " + why);
			}
		}
		return true;
	}
};

} // namespace

// CoreK.Program.owns: the class of the type, or of A for Empty+A, or one of
// its bases, is what a request of the program releases. A class is named with
// or without its type arguments: Task is Task[R] for every R.
bool Image::owns(k::TyId p_type) const {
	const k::Program &p = source.program;
	const auto class_name = [&](k::TyId t) -> const std::string * {
		const k::TyNode::Named *named = t < p.types.size() ? p.types[t].if_is<k::TyNode::Named>() : nullptr;
		for (const k::TypeDecl &d : p.type_decls) {
			const k::TypeDecl::Cls *c = d.if_is<k::TypeDecl::Cls>();
			if (named && c && str(c->name) == str(named->name) && (named->args.empty() || named->args.size() == c->params.size())) {
				return &str(c->name);
			}
		}
		return nullptr;
	};
	if (p_type >= p.types.size()) {
		return false;
	}
	const k::TyId t = p.types[p_type].kind() == k::TyNode::EMPTY_PLUS ? p.types[p_type].as<k::TyNode::EmptyPlus>().a : p_type;
	const std::string *name = class_name(t);
	// Up the chain of bases; a chain longer than the declarations has a cycle.
	for (size_t depth = 0; name && depth <= p.type_decls.size(); depth++) {
		for (const k::Request &r : p.requests) {
			const std::string *released = r.releases && !r.params.empty() ? class_name(r.params[0]) : nullptr;
			if (released && *released == *name) {
				return true;
			}
		}
		const std::string *base = nullptr;
		for (const k::TypeDecl &d : p.type_decls) {
			const k::TypeDecl::Cls *c = d.if_is<k::TypeDecl::Cls>();
			if (c && str(c->name) == *name && c->base) {
				base = &str(*c->base);
			}
		}
		name = base;
	}
	return false;
}

std::string Image::type_text(k::TyId p_type) const {
	return print_type(source, p_type);
}

std::string Image::storage_text(uint32_t p_storage) const {
	return print_storage(source, p_storage);
}

std::string Image::request_text(uint32_t p_request) const {
	return print_request(source, p_request);
}

ValueKind Image::kind(k::TyId p_type, k::TyId &r_inner) const {
	const k::Program &p = source.program;
	if (p_type >= p.types.size() || widths[p_type] == NO_FORM) {
		return ValueKind::OTHER;
	}
	const k::TyNode &n = p.types[p_type];
	if (const k::TyNode::Borrow *b = n.if_is<k::TyNode::Borrow>()) {
		return kind(b->a, r_inner);
	}
	if (const k::TyNode::EmptyPlus *e = n.if_is<k::TyNode::EmptyPlus>()) {
		r_inner = e->a;
		return ValueKind::EMPTY_PLUS;
	}
	if (n.kind() == k::TyNode::TUPLE) {
		return ValueKind::TUPLE;
	}
	// A class, or T? of one, by whether its values carry a binding.
	const k::TyNode::Option *option = n.if_is<k::TyNode::Option>();
	const std::string &name = str((option ? p.types[option->a] : n).as<k::TyNode::Named>().name);
	ValueKind object = ValueKind::OBJECT;
	for (const k::TypeDecl &d : p.type_decls) {
		const k::TypeDecl::Cls *c = d.if_is<k::TypeDecl::Cls>();
		object = c && c->bound && str(c->name) == name ? ValueKind::BINDING : object;
	}
	if (option) {
		return object;
	}
	if (name == "Ticket") {
		r_inner = n.as<k::TyNode::Named>().args[0];
		return ValueKind::TICKET;
	}
	static const std::pair<const char *, ValueKind> NAMES[] = {
		{ "int", ValueKind::INT },
		{ "bool", ValueKind::BOOL },
		{ "Fault", ValueKind::FAULT },
		{ "Reason", ValueKind::REASON },
		{ "Site", ValueKind::SITE },
		{ "Task", ValueKind::TASK },
		{ "Ctx", ValueKind::CTX },
	};
	for (const auto &[text, kind] : NAMES) {
		if (name == text) {
			return kind;
		}
	}
	return object;
}

int32_t Image::find_entry(const std::string &p_name) const {
	for (size_t i = 0; i < entries.size(); i++) {
		if (entries[i].name == p_name) {
			return int32_t(i);
		}
	}
	return -1;
}

std::shared_ptr<const Image> load(const uint8_t *p_data, size_t p_size, Host &p_host, bool p_require_admission, LoadError &r_error) {
	std::shared_ptr<Image> image = std::make_shared<Image>();
	std::string why;
	if (!k::decode(p_data, p_size, image->source, why)) {
		r_error = { LoadError::CORRUPT, why };
		return nullptr;
	}
	const k::Header &h = image->source.header;
	if (p_require_admission && (h.checker_id != k::CHECKER_ID || h.admitted_hash != h.body_hash)) {
		r_error = { LoadError::NOT_ADMITTED, "no checker of this build admitted the program" };
		return nullptr;
	}
	if (!Loader(*image, p_host, r_error).run()) {
		return nullptr;
	}
	return image;
}

} // namespace petrichor::exec
