#include "exec/load.h"

#include "exec/code.h"
#include "exec/domain.h"
#include "exec/function.h"
#include "exec/lines.h"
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
	FLOAT,
};

struct PrimInfo {
	const char *name;
	Op op;
	uint32_t arity;
	Scalar result;
	Scalar args[MAX_PRIM_ARITY];
	Slot (*eval)(const Slot *p_args); // Outside the code: a wake's check of the call key.
};

const PrimInfo PRIMS[] = {
#define PETRICHOR_OPERAND(m_i) p_args[m_i]
#define PETRICHOR_PRIM(m_name, m_c, m_arity, m_result, m_k0, m_k1, m_k2) { #m_name, OP_PRIM_##m_name, m_arity, Scalar::m_result, { Scalar::m_k0, Scalar::m_k1, Scalar::m_k2 }, [](const Slot *p_args) -> Slot { return PETRICHOR_CALL_##m_arity(m_c, m_result, PETRICHOR_OPERAND, m_k0, m_k1, m_k2); } },
#include "exec/prims.gen.inc"
#undef PETRICHOR_PRIM
#undef PETRICHOR_OPERAND
};

// Keeps a frame of reasonable size.
constexpr uint64_t MAX_FRAME = 1 << 20;
constexpr VarId NO_VAR = 0xFFFFFFFF;

struct Layout {
	std::vector<uint32_t> offset; // Per variable; NO_SLOT when nothing defines it.
	std::vector<uint32_t> width;
	std::vector<TyId> type; // NO_TYPE when the definition names none (a fault or stop payload).
	// The variable whose slots this one's are among, `offset` slots into
	// them, or NO_VAR: see Loader::name.
	std::vector<VarId> whole;
	std::unordered_map<Slot, uint32_t> literal_slot;
	uint32_t reads = 0; // Where the slots that a check reads into begin.
};

struct Move {
	uint32_t src, dst, width;
};

struct Piece {
	uint32_t src, width;
};

class Loader final : public Loading {
public:
	Image &image;
	Host &host;
	std::set<std::string> &slot_names;
	LoadError &error;
	const Program &p;
	std::vector<Layout> layouts;
	std::unordered_map<std::string, uint32_t> site_index;
	std::map<std::pair<Lit::Kind, Str>, Slot> texts;
	std::vector<bool> storage_used, request_used;
	std::vector<EntryRef> func_targets;
	std::unordered_map<std::string, uint32_t> storage_index, prim_index; // By row_key.
	std::unordered_map<std::string, uint32_t> contract_index, extern_index, slot_index; // By name.

	Lines lines;

	Loader(Image &p_image, Host &p_host, std::set<std::string> &r_slots, LoadError &r_error) :
			image(p_image), host(p_host), slot_names(r_slots), error(r_error), p(p_image.source.program) {}

	template <typename T>
	static void add_unique(std::vector<T> &r_items, const T &p_item) {
		if (std::find(r_items.begin(), r_items.end(), p_item) == r_items.end()) {
			r_items.push_back(p_item);
		}
	}

	bool fail(LoadError::Kind p_kind, const std::string &p_detail) {
		error = { p_kind, p_detail };
		return false;
	}

	const std::string &s(Str p_index) const { return image.str(p_index); }

	// What of Σ this executor does not run yet, though the checker admits it
	// (CoreK.checkOthers and checkContracts), as tests/core-k/check/accept/others.k.
	bool sigma_known() {
		return p.insts.empty() || fail(LoadError::UNSUPPORTED, "the program has calls at type arguments");
	}

	// So that a sum without a name is always the Args[G] of a function (together). A borrow has the
	// record of what it borrows.
	bool functions_known() {
		const auto lent = [&](TyId t) {
			const TyNode::Borrow *b = p.types[t].if_is<TyNode::Borrow>();
			const TyNode::Sum *sum = b ? p.types[b->a].if_is<TyNode::Sum>() : nullptr;
			return sum && sum->role == SumRole::VALUE;
		};
		for (TyId t = 0; t < p.types.size(); t++) {
			const TyNode::Func *f = p.types[t].if_is<TyNode::Func>();
			if (f && (!takes_arguments(image, f->params, 0) || std::any_of(f->params.begin(), f->params.end(), lent))) {
				return fail(LoadError::UNSUPPORTED, image.type_text(t) + " takes its arguments neither one by one nor together, with a case A<j> for each number j of them");
			}
		}
		return true;
	}

	// A row's name and type arguments, which together are its key.
	std::string row_key(Str p_name, const std::vector<TyId> &p_types) const {
		std::string key = s(p_name);
		for (TyId t : p_types) {
			key += "," + std::to_string(t);
		}
		return key;
	}

	// The records of a row's type arguments.
	bool row_types(const std::string &p_line, const std::vector<TyId> &p_types, Host::Types &r_types) {
		r_types.clear();
		for (TyId t : p_types) {
			if (image.width(t) == NO_FORM) {
				return fail(LoadError::UNSUPPORTED, "Σ: " + p_line + ": it takes " + image.type_text(t) + no_form(t));
			}
			r_types.push_back(&image.record(t));
		}
		return true;
	}

	// Each primitive that the program lists is one that runs here: that of
	// lean/Ops/Table.lean, with its types and its precondition, or the host's.
	bool prims_known() {
		image.prims.assign(p.prims.size(), {});
		for (uint32_t i = 0; i < p.prims.size(); i++) {
			const PrimDecl &q = p.prims[i];
			prim_index.try_emplace(row_key(q.name, q.targs), i);
			const std::string line = print_prim(image.source, i);
			if (const ops::Prim *row = q.targs.empty() ? ops::find_prim(s(q.name)) : nullptr) {
				if (line != row->line) {
					return fail(LoadError::UNBOUND, "Σ: " + line + ": the run time's line is " + row->line);
				}
				continue;
			}
			Host::Types types;
			std::string why;
			if (!row_types(line, q.targs, types)) {
				return false;
			}
			if (!host.bind_prim(image, i, types, image.prims[i], why)) {
				return fail(LoadError::UNBOUND, "Σ: " + line + ": " + why);
			}
		}
		return true;
	}

	// Types ------------------------------------------------------------

	const TyNode *node(TyId p_type) const { return p_type < p.types.size() ? &p.types[p_type] : nullptr; }

	bool is_named(TyId p_type, const char *p_name) const {
		const TyNode *n = node(p_type);
		return n && n->kind() == TyNode::NAMED && n->as<TyNode::Named>().args.empty() && s(n->as<TyNode::Named>().name) == p_name;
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
		switch (image.record(p_type).kind) {
			case ValueKind::INT:
				return is_named(p_type, "int") ? Scalar::INT : Scalar::NONE;
			case ValueKind::BOOL:
				return Scalar::BOOL;
			case ValueKind::FLOAT:
				return Scalar::FLOAT;
			default:
				return Scalar::NONE;
		}
	}

	// Why the executor cannot run a value of the type.
	std::string no_form(TyId p_type) const {
		const Form &f = image.form(p_type);
		const std::string why = ", which the executor has no form for";
		if (f.missing == NO_TYPE || f.why == Form::UNKNOWN) {
			return why + (f.missing == NO_TYPE || f.missing == p_type ? "" : ": it has " + image.type_text(f.missing) + " in it");
		}
		return why + ": " + image.type_text(f.missing) + " is too large";
	}

	// Variables --------------------------------------------------------

	bool define(const Entry &e, Layout &l, VarId x, TyId p_type, uint32_t p_width) {
		if (x >= e.vars.size()) {
			return fail(LoadError::MALFORMED, s(e.name) + ": variable " + std::to_string(x) + " is past the variable table");
		}
		if (p_width == NO_FORM) {
			return fail(LoadError::UNSUPPORTED, s(e.name) + ": " + s(e.vars[x]) + " has type " + (p_type == NO_TYPE ? "?" : image.type_text(p_type)) + no_form(p_type));
		}
		if (l.width[x] != NO_FORM) {
			return fail(LoadError::MALFORMED, s(e.name) + ": " + s(e.vars[x]) + " is defined twice");
		}
		l.width[x] = p_width;
		l.type[x] = p_type;
		return true;
	}

	// Has the defined variable `x` name slots of the atom, from `p_at` in it,
	// instead of taking a copy into slots of its own. Nothing writes them
	// while `x` can be read. Only the definition of the atom's variable does:
	// to run it again, a run enters its block again, and from there no path to
	// a use of `x` misses the definition of `x`, or a path that comes to the
	// block for the first time would reach the use without one, which
	// admission rules out (spec §8.2.3 第 1 条).
	void name(Layout &l, VarId x, const Atom &a, uint32_t p_at) {
		if (const Atom::Var *v = a.if_is<Atom::Var>()) {
			l.whole[x] = v->x;
			l.offset[x] = p_at;
		}
	}

	// Which slots of the operand a projection reads.
	bool names(const Stmt::Pure &x, uint32_t &r_at, bool &r_indirect) const {
		r_indirect = false;
		const std::string &op = s(x.op.name);
		r_at = 0;
		if (x.args.size() != 1) {
			return false;
		}
		if (op == "borrow" || op == "view") {
			return true;
		}
		if (const Part *part = field(x)) {
			r_at = part->offset;
			r_indirect = image.record(x.op.args[0]).body != 0;
			return true;
		}
		// A payload with one part and no separate tag is exactly its operand.
		const Case *c = making(x);
		return c && c->parts.size() == 1 && image.record(x.ty).payload != NO_FORM;
	}

	// The part that `field.x[T]` reads, or null.
	const Part *field(const Stmt::Pure &x) const {
		const std::string &op = s(x.op.name);
		const TypeRecord *of = op.rfind("field.", 0) == 0 && x.op.args.size() == 1 ? &image.record(x.op.args[0]) : nullptr;
		if (of && of->width != NO_FORM && of->kind == ValueKind::TUPLE) {
			for (const Part &part : of->cases[0].parts) {
				if (op.compare(6, std::string::npos, part.name) == 0) {
					return &part;
				}
			}
		}
		return nullptr;
	}

	// The case of the declared type that `make`, `make.Tag`, or Empty and Full
	// of an Empty+A build, or null.
	const Case *making(const Stmt::Pure &x) const {
		const std::string &op = s(x.op.name);
		const TypeRecord &f = image.record(x.ty);
		if (f.width == NO_FORM) {
			return nullptr;
		}
		switch (f.kind) {
			case ValueKind::TUPLE:
				return op == "make" ? &f.cases[0] : nullptr;
			case ValueKind::BOOL:
				return nullptr;
			case ValueKind::SUM:
				if (f.is_context()) {
					return nullptr;
				}
				if (f.role == SumRole::STORAGE) {
					return f.find(op);
				}
				[[fallthrough]];
			default:
				return op.rfind("make.", 0) == 0 ? f.find(op.substr(5)) : nullptr;
		}
	}

	bool define_type(const Entry &e, Layout &l, VarId x, TyId p_type) {
		return define(e, l, x, p_type, image.width(p_type));
	}

	// Gives every defined variable its slots: those of its own one after
	// another, then the others' among them.
	bool place(const Entry &e, Layout &l, uint64_t &r_next) {
		std::vector<VarId> path;
		for (size_t x = 0; x < l.width.size(); x++) {
			if (l.width[x] == NO_FORM || l.whole[x] != NO_VAR) {
				continue;
			}
			l.offset[x] = uint32_t(r_next);
			r_next += l.width[x];
			if (r_next > MAX_FRAME) {
				return fail(LoadError::UNSUPPORTED, s(e.name) + ": the frame is too large");
			}
		}
		for (size_t x = 0; x < l.width.size(); x++) {
			for (VarId y = VarId(x); l.width[y] != NO_FORM && l.whole[y] != NO_VAR; y = l.whole[y]) {
				const VarId whole = l.whole[y];
				if (whole >= l.width.size() || l.width[whole] == NO_FORM || path.size() > l.width.size()) {
					return fail(LoadError::MALFORMED, s(e.name) + ": " + s(e.vars[y]) + " is a part of no value");
				}
				if (uint64_t(l.offset[y]) + l.width[y] > l.width[whole]) {
					return fail(LoadError::MALFORMED, s(e.name) + ": " + s(e.vars[y]) + " is no part of " + s(e.vars[whole]));
				}
				path.push_back(y);
			}
			for (; !path.empty(); path.pop_back()) {
				const VarId y = path.back();
				l.offset[y] += l.offset[l.whole[y]];
				l.whole[y] = NO_VAR;
			}
		}
		return true;
	}

	template <typename F>
	static void each_target(const Edge &p_edge, F f) {
		const auto arms = [&](const std::vector<Arm> &p_arms) {
			for (const Arm &a : p_arms) {
				f(a.target);
			}
		};
		switch (p_edge.kind()) {
			case Edge::JUMP:
				return f(p_edge.as<Edge::Jump>().t);
			case Edge::CASE:
				return arms(p_edge.as<Edge::Case>().arms);
			case Edge::CALL:
				return arms(p_edge.as<Edge::Call>().arms);
			case Edge::ASK:
				return arms(p_edge.as<Edge::Ask>().arms);
			case Edge::PARK: {
				const Edge::Park &k = p_edge.as<Edge::Park>();
				f(k.on_resume);
				f(k.on_stop);
				if (k.on_deep) {
					f(*k.on_deep);
				}
				return;
			}
			default:
				return;
		}
	}

	// The parameters of a block that one edge alone enters name what the edge
	// passes. A block that no path from the first one reaches keeps its own:
	// there an edge may pass a parameter to itself.
	void name_params(const Entry &e, Layout &l) {
		std::vector<const Target *> only(e.blocks.size());
		std::vector<uint32_t> edges(e.blocks.size());
		std::vector<BlockId> reached;
		const auto enter = [&](const Target &t) {
			if (t.block < e.blocks.size()) {
				only[t.block] = &t;
				if (edges[t.block]++ == 0) {
					reached.push_back(t.block);
				}
			}
		};
		if (!e.blocks.empty()) {
			edges[0] = 1; // The entry's callers.
			reached.push_back(0);
		}
		while (!reached.empty()) {
			const BlockId b = reached.back();
			reached.pop_back();
			each_target(e.blocks[b].edge, enter);
		}
		for (size_t b = 1; b < e.blocks.size(); b++) {
			const auto &params = e.blocks[b].params;
			if (edges[b] == 1 && only[b]->args.size() == params.size()) {
				for (size_t i = 0; i < params.size(); i++) {
					name(l, params[i].first, only[b]->args[i], 0);
				}
			}
		}
	}

	const Contract *contract_of(const std::string &p_name) const {
		const auto found = contract_index.find(p_name);
		return found == contract_index.end() ? nullptr : &p.contracts[found->second];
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
		l.whole.assign(n, NO_VAR);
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
				uint32_t at;
				bool indirect;
				if (const Stmt::Pure *pure = st.if_is<Stmt::Pure>(); pure && names(*pure, at, indirect) && !indirect) {
					name(l, x, pure->args[0], at);
				}
			}
		}
		for (const Block &b : e.blocks) {
			if (!layout_arms(e, l, b.edge)) {
				return false;
			}
		}
		name_params(e, l);
		uint64_t next = 0;
		if (!place(e, l, next)) {
			return false;
		}
		// A check needs each operand and the success bit that OP_ALL
		// reads. These temporaries are outside the variables of the entry.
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
		static const std::string init = ".func._init";
		if (info.name.size() >= init.size() && info.name.compare(info.name.size() - init.size(), init.size(), init) == 0) {
			const Loc declaration{ Loc::Code{ e.name, {}, Spot{ Spot::Name{ 0 } } } };
			info.init_declaration = &image.sites[site_of(declaration)];
		}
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
			info.params.push_back(&image.record(t));
		}
		for (TyId t : info.contract->outputs) {
			info.outputs.push_back(&image.record(t));
		}
		// Whoever calls it by the contract, of another file too, fills these.
		if (info.param_widths != widths_of(info.contract->inputs)) {
			return fail(LoadError::MALFORMED, info.name + " takes other values than its contract says");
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
				const TyId scrut = atom_type(l, c.scrut);
				const std::vector<Case> &cases = image.record(scrut).cases;
				for (size_t j = 0; j < cases.size(); j++) {
					const Case &of = cases[j];
					const Arm *arm = find_arm(c.arms, of.tag.c_str());
					if (!arm) {
						continue; // Refused where the case is emitted.
					}
					std::vector<std::pair<TyId, uint32_t>> payload;
					for (size_t i = 0; i < of.parts.size(); i++) {
						payload.push_back({ image.form(scrut).parts[j][i], of.parts[i].width });
					}
					if (!layout_binds(e, l, *arm, payload)) {
						return false;
					}
					if (image.record(scrut).body) {
						continue;
					}
					for (size_t i = 0; i < of.parts.size(); i++) {
						name(l, arm->binds[i], c.scrut, of.parts[i].offset);
					}
				}
				return true;
			}
			case Edge::CALL: {
				const Edge::Call &c = p_edge.as<Edge::Call>();
				if (const TyNode::Func *f = called(l, c.callee)) {
					for (ExitKind kind : { ExitKind::OK, ExitKind::FAULT, ExitKind::STOP }) {
						const Arm *arm = find_arm(c.arms, exit_tag(kind));
						if (arm && !layout_binds(e, l, *arm, function_payload(*f, kind))) {
							return false;
						}
					}
					return true;
				}
				const Contract *callee = contract_of(c.callee);
				if (!callee) {
					return true; // Refused where the call is emitted.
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
			case Lit::FLOAT:
				value = lit.as<Lit::Float>().bits;
				break;
			case Lit::LOC: {
				const Loc &loc = lit.as<Lit::Loc>().l;
				value = loc.kind() == Loc::NONE ? 0 : Slot(uintptr_t(&image.sites[site_of(loc)]));
				break;
			}
			case Lit::STR:
			case Lit::NAME:
			case Lit::PATH: {
				const Str text = lit.kind() == Lit::STR ? lit.as<Lit::Str>().text : (lit.kind() == Lit::NAME ? lit.as<Lit::Name>().text : lit.as<Lit::Path>().text);
				auto [it, added] = texts.try_emplace({ lit.kind(), text }, 0);
				if (added && !host.make_text(lit.kind(), s(text), image.kept.emplace_back(), it->second)) {
					return fail(LoadError::UNSUPPORTED, s(e.name) + ": the host has no value for a text literal");
				}
				value = it->second;
				break;
			}
			default:
				return fail(LoadError::MALFORMED, s(e.name) + ": a literal that fits no type");
		}
		r_slot = literal(p_entry, value);
		r_width = 1;
		return true;
	}

	// The number of the place (Image::sites).
	uint32_t site_of(const Loc &p_loc) {
		const std::string text = print_loc(image.source, p_loc);
		auto [it, added] = site_index.try_emplace(text, uint32_t(image.sites.size()));
		if (added) {
			const Loc::Code *at = p_loc.if_is<Loc::Code>();
			image.sites.push_back({ &image, text, lines.line(image.source, p_loc), at && !at->role });
		}
		return it->second;
	}

	// The same of a step, or NO_SITE where no source writes it.
	uint32_t step_site(const Loc &p_loc) { return p_loc.kind() == Loc::NONE ? NO_SITE : site_of(p_loc); }

	// The slot of the frame that holds the number.
	uint32_t literal(uint32_t p_entry, Slot p_value) {
		EntryInfo &info = image.entries[p_entry];
		auto [it, added] = layouts[p_entry].literal_slot.try_emplace(p_value, uint32_t(info.literal_base + info.literals.size()));
		if (added) {
			info.literals.push_back(p_value);
		}
		return it->second;
	}

	// Writes the pieces one after another from `p_dst` on, neighbours as one.
	bool build(const Entry &e, uint32_t p_dst, const std::vector<Piece> &p_pieces) {
		std::vector<Piece> pieces;
		uint32_t end = p_dst;
		for (const Piece &x : p_pieces) {
			end += x.width;
			if (!pieces.empty() && pieces.back().src + pieces.back().width == x.src) {
				pieces.back().width += x.width;
			} else if (x.width) {
				pieces.push_back(x);
			}
		}
		for (const Piece &x : pieces) {
			if (x.src < end && p_dst < x.src + x.width) {
				return fail(LoadError::MALFORMED, s(e.name) + ": a value is made of itself");
			}
		}
		if (pieces.size() == 1) {
			emit({ OP_MOVE, p_dst, pieces[0].src, pieces[0].width });
		} else if (!pieces.empty()) {
			emit({ OP_MAKE, p_dst, uint32_t(pieces.size()) });
			for (const Piece &x : pieces) {
				emit({ x.src, x.width });
			}
		}
		return true;
	}

	// The parts and then the tag of a value that a statement makes.
	bool make(const Entry &e, uint32_t p_entry, const Stmt::Pure &x, const Case &p_case) {
		const TypeRecord &f = image.record(x.ty);
		const uint32_t dst = layouts[p_entry].offset[x.dst];
		std::vector<uint32_t> widths, ops;
		for (const Part &part : p_case.parts) {
			widths.push_back(part.width);
		}
		if (!operands(e, p_entry, x.args, widths, "a make", ops)) {
			return false;
		}
		if (f.body) {
			emit({ OP_NODE, dst, x.ty, uint32_t(&p_case - f.cases.data()), uint32_t(x.args.size()) });
			code.insert(code.end(), ops.begin(), ops.end());
			return true;
		}
		std::vector<Piece> pieces;
		uint32_t end = 0;
		for (size_t i = 0; i < ops.size(); i += 2) {
			pieces.push_back({ ops[i], ops[i + 1] });
			end += ops[i + 1];
		}
		const bool tells = f.writes_tag(p_case);
		const Piece tag{ tells ? literal(p_entry, Slot(p_case.value)) : 0, tells ? 1u : 0u };
		if (end == f.tag) {
			pieces.push_back(tag);
			return build(e, dst, pieces);
		}
		return build(e, dst, pieces) && build(e, dst + f.tag, { tag });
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

	// The moves that bind the target's parameters.
	bool moves_to(const Entry &e, uint32_t p_entry, const Target &t, std::vector<Move> &r_moves) {
		if (t.block >= e.blocks.size()) {
			return fail(LoadError::MALFORMED, s(e.name) + ": a target past the blocks");
		}
		const Layout &l = layouts[p_entry];
		const auto &params = e.blocks[t.block].params;
		if (t.args.size() != params.size()) {
			return fail(LoadError::MALFORMED, s(e.name) + ": " + s(e.blocks[t.block].name) + " takes " + std::to_string(params.size()) + " values");
		}
		for (size_t i = 0; i < params.size(); i++) {
			uint32_t slot, w;
			if (!atom(e, p_entry, t.args[i], slot, w) || !expect(e, w, l.width[params[i].first], "a target argument")) {
				return false;
			}
			if (w && slot != l.offset[params[i].first]) {
				r_moves.push_back({ slot, l.offset[params[i].first], w });
			}
		}
		return true;
	}

	// A pc for the target: its block's code when it moves nothing, else a
	// JUMP emitted here. The pc goes to code[p_at] now or once the block has
	// code.
	bool target(const Entry &e, uint32_t p_entry, const Target &t, size_t p_at) {
		std::vector<Move> moves;
		if (!moves_to(e, p_entry, t, moves)) {
			return false;
		}
		if (moves.empty()) {
			patches.push_back({ p_at, t.block });
			return true;
		}
		code[p_at] = uint32_t(code.size());
		jump(moves, t.block);
		return true;
	}

	// Goes to the target from here.
	bool go(const Entry &e, uint32_t p_entry, const Target &t) {
		std::vector<Move> moves;
		if (!moves_to(e, p_entry, t, moves)) {
			return false;
		}
		jump(moves, t.block);
		return true;
	}

	// Goes to the target of the case that the slot tells.
	bool branch(const Entry &e, uint32_t p_entry, uint32_t p_slot, const std::vector<Case> &p_cases, const std::vector<const Target *> &p_targets, uint32_t p_payload) {
		const size_t at = code.size(), n = p_cases.size();
		if (p_payload != NO_FORM) {
			// The payload word can be outside any dense jump table. Only empty
			// arms have numbers to test. MATCH takes its last arm by default.
			if (n == 2 && p_cases[1 - p_payload].value == 0) {
				emit({ OP_BR, p_slot, 0, 0 });
				return target(e, p_entry, *p_targets[p_payload], at + 2) && target(e, p_entry, *p_targets[1 - p_payload], at + 3);
			}
			std::vector<size_t> order;
			for (size_t i = 0; i < n; i++) {
				if (i != p_payload) {
					order.push_back(i);
				}
			}
			order.push_back(p_payload);
			emit({ OP_MATCH, p_slot, uint32_t(n) });
			for (size_t i : order) {
				emit({ literal(p_entry, Slot(p_cases[i].value)), 0 });
			}
			for (size_t i = 0; i < n; i++) {
				if (!target(e, p_entry, *p_targets[order[i]], at + 4 + 2 * i)) {
					return false;
				}
			}
			return true;
		}
		if (n == 2 && (p_cases[0].value == 0 || p_cases[1].value == 0)) {
			const size_t zero = p_cases[0].value == 0 ? 0 : 1;
			emit({ OP_BR, p_slot, 0, 0 });
			return target(e, p_entry, *p_targets[1 - zero], at + 2) && target(e, p_entry, *p_targets[zero], at + 3);
		}
		const auto [low, high] = std::minmax_element(p_cases.begin(), p_cases.end(), [](const Case &a, const Case &b) { return a.value < b.value; });
		const uint64_t span = uint64_t(high->value) - uint64_t(low->value);
		if (span < 4 * n) {
			// The numbers between that no case has go where the last one does.
			std::vector<size_t> place(span + 1, n - 1);
			for (size_t i = 0; i < n; i++) {
				place[uint64_t(p_cases[i].value) - uint64_t(low->value)] = i;
			}
			emit({ OP_SWITCH, p_slot, literal(p_entry, Slot(low->value)), uint32_t(place.size()) });
			code.resize(code.size() + place.size());
			for (size_t i = 0; i < place.size(); i++) {
				if (!target(e, p_entry, *p_targets[place[i]], at + 4 + i)) {
					return false;
				}
			}
			return true;
		}
		emit({ OP_MATCH, p_slot, uint32_t(n) });
		for (const Case &c : p_cases) {
			emit({ literal(p_entry, Slot(c.value)), 0 });
		}
		for (size_t i = 0; i < n; i++) {
			if (!target(e, p_entry, *p_targets[i], at + 4 + 2 * i)) {
				return false;
			}
		}
		return true;
	}

	static bool overlap(const Move &a_dst, const Move &b_src) {
		return a_dst.dst < b_src.src + b_src.width && b_src.src < a_dst.dst + a_dst.width;
	}

	// Moves all at once (spec §8.2.3 第 1 条: parallel binding).
	void jump(std::vector<Move> moves, BlockId p_block) {
		patches.push_back({ code.size() + 1, p_block });
		if (moves.empty()) {
			emit({ OP_JUMP, 0 });
			return;
		}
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
				const std::string &name = s(x.op.name);
				uint32_t at;
				bool indirect;
				if (names(x, at, indirect)) {
					uint32_t slot, w;
					if (!atom(e, p_entry, x.args[0], slot, w)) {
						return false;
					}
					// view(x): x as a value of a type above its own, such as a base of
					// its class, which reads the same slots (spec §8.2.1).
					const Part *part = field(x);
					const uint32_t whole = part ? image.width(x.op.args[0]) : l.width[x.dst];
					if (!expect(e, w, whole, name.c_str()) || (part && !expect(e, l.width[x.dst], part->width, "a field"))) {
						return false;
					}
					if (indirect) {
						emit({ OP_FIELD, l.offset[x.dst], slot, at, l.width[x.dst] });
					} else if (x.args[0].kind() == Atom::LIT) {
						emit({ OP_MOVE, l.offset[x.dst], slot + at, l.width[x.dst] });
					}
					return true;
				}
				if (const Case *c = making(x)) {
					return make(e, p_entry, x, *c);
				}
				if (name == "make" && image.record(x.ty).kind == ValueKind::SEG) {
					const TypeRecord &seg = image.record(x.ty);
					if (seg.args.size() != 1 || !seg.args[0]) {
						return fail(LoadError::UNSUPPORTED, s(e.name) + ": " + image.type_text(x.ty) + no_form(x.ty));
					}
					const uint32_t w = seg.args[0]->width;
					std::vector<uint32_t> widths(x.args.size(), w), ops;
					if (!operands(e, p_entry, x.args, widths, "a make", ops)) {
						return false;
					}
					emit({ OP_MAKE_SEG, l.offset[x.dst], x.ty, uint32_t(x.args.size()) });
					for (size_t i = 0; i < ops.size(); i += 2) {
						code.push_back(ops[i]);
					}
					return true;
				}
				if (name == "make" || name.rfind("make.", 0) == 0 || name.rfind("field.", 0) == 0 || name == "borrow" || name == "view" || name == "Empty" || name == "Full") {
					const TyId of = x.op.args.empty() ? x.ty : x.op.args[0];
					return fail(LoadError::MALFORMED, s(e.name) + ": there is no " + name + " of " + image.type_text(of) + " on these operands");
				}
				// type(): the record of the T of Type[T].
				if (name == "type" && x.args.empty() && image.record(x.ty).kind == ValueKind::TYPE && image.record(x.ty).args[0]) {
					emit({ OP_MOVE, l.offset[x.dst], literal(p_entry, Slot(uintptr_t(image.record(x.ty).args[0]))), width::TYPE });
					return true;
				}
				Operands ops;
				for (const Atom &a : x.args) {
					uint32_t slot, w;
					if (!atom(e, p_entry, a, slot, w)) {
						return false;
					}
					ops.add(slot, w, atom_scalar(l, a), atom_type(l, a));
				}
				return primitive(e, x.op.name, x.op.args, l.offset[x.dst], l.width[x.dst], scalar(x.ty), ops);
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
				const Storage &family = p.storages[op.ref];
				if (op.args != family.targs) {
					return fail(LoadError::MALFORMED, s(e.name) + ": " + s(op.name) + " on other types than its family's");
				}
				const uint32_t content = image.width(family.content);
				if (content == NO_FORM) {
					return fail(LoadError::UNSUPPORTED, s(family.name) + " holds a type the executor has no form for");
				}
				const TyId result = l.type[dst];
				const auto *sum = p.types[result].if_is<TyNode::Sum>();
				if (!sum || sum->role != SumRole::STORAGE || image.record(result).cases[1].parts[0].width != content) {
					return fail(LoadError::MALFORMED, s(e.name) + ": load or swap needs a storage result of the content width");
				}
				std::vector<uint32_t> ops;
				if (!operands(e, p_entry, args, widths_of(family.locators), "a storage locator", ops)) {
					return false;
				}
				storage_used[op.ref] = true;
				emit({ swap ? OP_SWAP : OP_LOAD, op.ref, l.offset[dst], uint32_t(args.size()) });
				code.insert(code.end(), ops.begin(), ops.end());
				code.push_back(result);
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
		switch (lit->l.kind()) {
			case Lit::INT:
				return Scalar::INT;
			case Lit::BOOL:
				return Scalar::BOOL;
			case Lit::FLOAT:
				return Scalar::FLOAT;
			default:
				return Scalar::NONE;
		}
	}

	struct Operands {
		std::vector<uint32_t> slots, widths;
		std::vector<Scalar> kinds;
		TyId first = NO_TYPE; // The type of the operand of a unary primitive.
		void add(uint32_t p_slot, uint32_t p_width, Scalar p_kind, TyId p_type) {
			if (slots.empty()) {
				first = p_type;
			}
			slots.push_back(p_slot);
			widths.push_back(p_width);
			kinds.push_back(p_kind);
		}
	};

	// APPLY prim dst n slot*n, a primitive of the host's.
	bool apply(const Entry &e, uint32_t p_prim, uint32_t p_dst, uint32_t p_width, const Operands &p_ops) {
		const PrimDecl &q = p.prims[p_prim];
		const std::string &name = s(q.name);
		if (p_ops.slots.size() != q.params.size() || p_width != image.width(q.result)) {
			return fail(LoadError::MALFORMED, s(e.name) + ": " + name + " takes other operands or gives another type");
		}
		if (q.params.size() > MAX_PRIM_ARGS) {
			return fail(LoadError::UNSUPPORTED, s(e.name) + ": " + name + " takes more than " + std::to_string(MAX_PRIM_ARGS) + " operands");
		}
		for (size_t i = 0; i < p_ops.slots.size(); i++) {
			if (!expect(e, p_ops.widths[i], image.width(q.params[i]), name.c_str())) {
				return false;
			}
			if (p_ops.slots[i] < p_dst + p_width && p_dst < p_ops.slots[i] + p_ops.widths[i]) {
				return fail(LoadError::MALFORMED, s(e.name) + ": " + name + " is given its own result");
			}
		}
		emit({ OP_APPLY, p_prim, p_dst, uint32_t(p_ops.slots.size()) });
		code.insert(code.end(), p_ops.slots.begin(), p_ops.slots.end());
		return true;
	}

	// The program's row of the name and types whose function is the host's, or NO_SLOT.
	uint32_t host_prim(Str p_name, const std::vector<TyId> &p_types) const {
		const auto it = prim_index.find(row_key(p_name, p_types));
		return it != prim_index.end() && image.prims[it->second].call ? it->second : NO_SLOT;
	}

	// PRIM_x dst a0 [a1 [a2]] on operands of the kinds that x takes, or the host's.
	bool primitive(const Entry &e, Str p_op, const std::vector<TyId> &p_types, uint32_t p_dst, uint32_t p_width, Scalar p_result, const Operands &p_ops) {
		if (const uint32_t row = host_prim(p_op, p_types); row != NO_SLOT) {
			return apply(e, row, p_dst, p_width, p_ops);
		}
		if (!p_types.empty()) {
			return fail(LoadError::UNBOUND, s(e.name) + ": no primitive " + image.row_text(p_op, p_types));
		}
		const std::string &p_name = s(p_op);
		const std::vector<uint32_t> &p_slots = p_ops.slots;
		const std::vector<Scalar> &p_kinds = p_ops.kinds;
		// isRun(c), which Lean's Σ④ has for facts (CoreK.Prim.isRun) and the op
		// table has not: the tag of the Ctx, 1 for run(t).
		if (p_name == "isRun") {
			const TypeRecord &ctx = image.record(p_ops.first);
			if (p_slots.size() != 1 || !ctx.is_context() || p_result != Scalar::BOOL) {
				return fail(LoadError::MALFORMED, s(e.name) + ": isRun takes a Ctx and gives a bool");
			}
			emit({ OP_MOVE, p_dst, p_slots[0] + ctx.tag, 1 });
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
				const auto it = storage_index.find(row_key(read->s, read->targs));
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
				if (!prim || prim->result != Scalar::BOOL || kinds.size() != prim->arity || !std::equal(kinds.begin(), kinds.end(), prim->args)) {
					return fail(LoadError::MALFORMED, "call direct: " + name + " is no check on these leaves");
				}
				out.prim = prim->eval;
			}
			image.call_pres.push_back(std::move(out));
		}
		return true;
	}

	uint32_t read_family(const CArg::Read &p_read) const {
		const auto it = storage_index.find(row_key(p_read.s, p_read.targs));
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
		const bool hosts = host_prim(x.f.pred, {}) != NO_SLOT;
		Operands loaded;
		std::vector<uint32_t> tags;
		uint32_t at = l.reads;
		for (const CArg &arg : x.f.args) {
			switch (arg.kind()) {
				case CArg::VAR:
				case CArg::LIT: {
					const Atom a = arg.kind() == CArg::VAR ? Atom{ Atom::Var{ arg.as<CArg::Var>().x } } : Atom{ Atom::Lit{ arg.as<CArg::Lit>().l } };
					uint32_t slot, w;
					if (!atom(e, p_entry, a, slot, w)) {
						return false;
					}
					loaded.add(slot, w, atom_scalar(l, a), atom_type(l, a));
					break;
				}
				case CArg::READ: {
					const CArg::Read &r = arg.as<CArg::Read>();
					const uint32_t family = read_family(r);
					const Storage &st = p.storages[family];
					const uint32_t content = image.width(st.content);
					if (content != 1 && !hosts) {
						return fail(LoadError::UNSUPPORTED, s(e.name) + ": a check reads " + s(st.name) + ", whose content is not one slot");
					}
					std::vector<uint32_t> ops;
					if (!operands(e, p_entry, r.locs, widths_of(st.locators), "a storage locator", ops)) {
						return false;
					}
					storage_used[family] = true;
					emit({ OP_READ, family, at, uint32_t(r.locs.size()) });
					code.insert(code.end(), ops.begin(), ops.end());
					code.push_back(content);
					loaded.add(at, content, scalar(st.content), st.content);
					tags.push_back(at + content);
					at += content + width::TAG;
					break;
				}
			}
		}
		const std::string &name = s(x.f.pred);
		if (name.empty()) {
			if (loaded.kinds.size() != 1 || loaded.kinds[0] != Scalar::BOOL) {
				return fail(LoadError::MALFORMED, s(e.name) + ": a check without a primitive takes one bool");
			}
			emit({ OP_MOVE, l.offset[x.dst], loaded.slots[0], 1 });
		} else if (!primitive(e, x.f.pred, {}, l.offset[x.dst], l.width[x.dst], Scalar::BOOL, loaded)) {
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
				return go(e, p_entry, p_edge.as<Edge::Jump>().t);
			case Edge::CASE: {
				const Edge::Case &c = p_edge.as<Edge::Case>();
				uint32_t slot, w;
				if (!atom(e, p_entry, c.scrut, slot, w)) {
					return false;
				}
				const TyId type = atom_type(layouts[p_entry], c.scrut);
				const Atom::Lit *lit = c.scrut.if_is<Atom::Lit>();
				static const std::vector<Case> BOOL = { { "false", 0, {} }, { "true", 1, {} } };
				const std::vector<Case> &cases = lit && lit->l.kind() == Lit::BOOL ? BOOL : image.record(type).cases;
				if (cases.empty()) {
					return fail(LoadError::MALFORMED, s(e.name) + ": a case on " + (type == NO_TYPE ? "a literal" : image.type_text(type)));
				}
				const bool indirect = !lit && image.record(type).body;
				if (indirect) {
					emit({ OP_UNPACK, slot, type, uint32_t(node(type)->kind() != TyNode::BORROW) });
					code.resize(code.size() + cases.size());
				}
				std::vector<const Target *> targets;
				for (const Case &of : cases) {
					const Arm *a = find_arm(c.arms, of.tag.c_str());
					if (!a || a->binds.size() != of.parts.size()) {
						return fail(LoadError::MALFORMED, s(e.name) + ": a case needs the arm " + of.tag + " with " + std::to_string(of.parts.size()) + " names");
					}
					if (indirect) {
						if (!arm(e, p_entry, *a, at + 4 + of.value, at)) {
							return false;
						}
					} else {
						targets.push_back(&a->target);
					}
				}
				if (indirect) {
					return true;
				}
				if (targets.size() == 1) {
					return go(e, p_entry, *targets[0]);
				}
				return branch(e, p_entry, slot + (lit ? 0 : image.record(type).tag), cases, targets, lit ? NO_FORM : image.record(type).payload);
			}
			case Edge::CALL: {
				const Edge::Call &c = p_edge.as<Edge::Call>();
				if (c.callee.if_is<Callee::Var>()) {
					return call_function(e, p_entry, c, at);
				}
				const Callee::Slot *slot = c.callee.if_is<Callee::Slot>();
				const OpRef &r = slot ? slot->r : c.callee.as<Callee::Op>().r;
				const std::string &name = s(r.name);
				const Contract *contract = contract_of(name);
				if (!contract || !r.args.empty() || contract->slot != bool(slot)) {
					return fail(LoadError::UNSUPPORTED, s(e.name) + ": a call to " + image.row_text(r.name, r.args) + ", which is no " + (slot ? "slot" : "entry") + " of the program");
				}
				if (contract->final) {
					return fail(LoadError::MALFORMED, s(e.name) + ": a call to " + name + ", which a task or the host starts");
				}
				std::vector<uint32_t> ops;
				if (!operands(e, p_entry, c.args, widths_of(contract->inputs), "a call", ops)) {
					return false;
				}
				const uint32_t given = uint32_t(c.args.size()), site = step_site(c.loc);
				if (slot) {
					// The linker has compared what each class has in the slot with the contract.
					if (contract->inputs.size() < 2 || image.record(contract->inputs[1]).kind != ValueKind::BINDING) {
						return fail(LoadError::MALFORMED, s(e.name) + ": the slot " + name + " has no receiver");
					}
					emit({ OP_CALLD, slot_of(name), 0, 0, 0, site, given });
					code.insert(code.end(), ops.begin(), ops.end());
					for (TyId t : contract->inputs) {
						code.push_back(node(t)->kind() == TyNode::BORROW ? NO_TYPE : t);
					}
				} else if (const int32_t own = image.find_entry(name); own >= 0) {
					add_unique(image.entries[p_entry].calls, EntryRef{ &image, uint32_t(own) });
					emit({ OP_CALL, uint32_t(own), 0, 0, 0, site, given });
					for (size_t i = 0; i < c.args.size(); i++) {
						emit({ ops[2 * i], image.entries[size_t(own)].param_slots[i], ops[2 * i + 1] });
					}
				} else {
					uint32_t outside;
					if (!extern_of(name, s(e.name) + ": a call to " + name, outside)) {
						return false;
					}
					add_unique(image.entries[p_entry].calls, image.externs[outside]);
					emit({ OP_CALLX, outside, 0, 0, 0, site, given });
					code.insert(code.end(), ops.begin(), ops.end());
				}
				// A sync context never stops: a caller that runs only in sync(i)
				// takes no stop arm (spec §8.2.3 第 5 点; CoreK.checkEdge). The run
				// is STUCK where a stop meets no arm, which only a program that no
				// checker admitted reaches.
				bool may_run = false;
				for (ExecCtx x : image.entries[p_entry].contract->ctxs) {
					may_run = may_run || x == ExecCtx::RUN;
				}
				for (const ExitSpec &x : contract->exits) {
					const Arm *a = find_arm(c.arms, exit_tag(x.kind));
					if (!a && x.kind == ExitKind::STOP && !may_run) {
						continue;
					}
					if (!a) {
						return fail(LoadError::MALFORMED, s(e.name) + ": the call to " + name + " has no arm " + exit_tag(x.kind));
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
				if (a.op.args != r.targs) {
					return fail(LoadError::MALFORMED, s(e.name) + ": " + s(a.op.name) + " on other types than its row's");
				}
				request_used[a.op.ref] = true;
				add_unique(image.entries[p_entry].asks, a.op.ref);
				uint32_t payload = 0;
				for (const Reply &y : r.replies) {
					uint32_t w = 0;
					for (TyId t : y.payload) {
						w += image.width(t);
					}
					payload = std::max(payload, w);
				}
				emit({ OP_ASK, a.op.ref, payload, uint32_t(a.args.size()) });
				code.insert(code.end(), ops.begin(), ops.end());
				code.push_back(uint32_t(r.replies.size()));
				const size_t offsets = code.size();
				code.resize(code.size() + r.replies.size());
				const auto fault = std::find_if(r.replies.begin(), r.replies.end(), [](const Reply &y) { return y.kind == ReplyKind::FAULT; });
				emit({ fault == r.replies.end() ? NO_ANSWER : uint32_t(fault - r.replies.begin()), step_site(a.loc) });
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

	// The number of the slot (Image::slots).
	uint32_t slot_of(const std::string &p_name) {
		const auto [it, added] = slot_index.try_emplace(p_name, uint32_t(image.slots.size()));
		if (added) {
			image.slots.push_back(&*slot_names.insert(p_name).first);
		}
		return it->second;
	}

	// The number of another file's entry (Image::externs). It has the contract that this program
	// has of it, as the linker has compared the rows.
	bool extern_of(const std::string &p_name, const std::string &p_line, uint32_t &r_extern) {
		const auto [it, added] = extern_index.try_emplace(p_name, uint32_t(image.externs.size()));
		r_extern = it->second;
		if (added) {
			image.externs.push_back(image.find(p_name));
		}
		return image.externs[r_extern] || fail(LoadError::UNLINKED, p_line + ", which has no code");
	}

	// The contract by which a direct call or one through a slot is made. The name says which:
	// the number of an entry is only that of the program's own.
	const Contract *contract_of(const Callee &p_callee) const {
		if (const Callee::Slot *slot = p_callee.if_is<Callee::Slot>()) {
			return contract_of(s(slot->r.name));
		}
		const Callee::Op *op = p_callee.if_is<Callee::Op>();
		return op ? contract_of(s(op->r.name)) : nullptr;
	}

	// func.new.E(captured...), func.bind.E(function, ...), func.static.E() and func.method.E(receiver) make
	// a function of the entry E, or of the one in the slot E, which func.static.E(receiver) looks into for a receiver that it does
	// not keep. func.method.engine.Class.m.E, func.static.engine.Class.m.E and func.static.new.C.E say which function it is.
	bool makes_function(uint32_t p_request) {
		const Request &r = p.requests[p_request];
		const std::string line = image.request_text(p_request), name = s(r.name), &enters = s(*r.enters);
		const FunctionSite::Kind kind = name.rfind("func.method.", 0) == 0 ? FunctionSite::METHOD : (name.rfind("func.static.", 0) == 0 ? FunctionSite::STATIC : FunctionSite::CLOSURE);
		const Contract *contract = contract_of(enters);
		// The receiver's binding is all that a call through a value checks
		// (rt.callable).
		if (!contract || contract->pres.size() > (kind == FunctionSite::METHOD || contract->slot ? 1 : 0) || (!contract->pres.empty() && s(contract->pres[0].fault) != "BindingTerminated")) {
			return fail(LoadError::UNSUPPORTED, line + ": the executor cannot check what " + enters + " needs before a call");
		}
		FunctionSite site{ &image, {}, nullptr, kind, {} };
		site.binds = name.rfind("func.bind.", 0) == 0;
		site.self = name.rfind("func.self.", 0) == 0;
		const std::string engine = "func.method.engine.", of_class = "func.static.";
		if (const std::string &before = kind == FunctionSite::STATIC ? of_class : engine; name.rfind(before, 0) == 0 && name.size() > before.size() + enters.size()) {
			site.known = &*slot_names.insert(name.substr(before.size(), name.size() - before.size() - enters.size() - 1)).first;
		}
		if (contract->slot) {
			site.slot = image.slots[slot_of(enters)];
		} else if (site.target = image.find(enters); !site.target) {
			return fail(LoadError::UNSUPPORTED, line + ": there is no entry " + enters);
		}
		// It takes the Ctx, these values, and then the function's parameters.
		const TyNode *made = r.replies.size() == 1 && r.replies[0].payload.size() == 1 ? node(r.replies[0].payload[0]) : nullptr;
		const TyNode::Func *f = made ? made->if_is<TyNode::Func>() : nullptr;
		if (!f || contract->final) {
			return fail(LoadError::MALFORMED, line + ": it makes no function of an entry that a call enters");
		}
		if (f->opt || f->rest) {
			return fail(LoadError::UNSUPPORTED, line + ": a function with parameters that can be left out");
		}
		if (contract->inputs.empty() || !image.record(contract->inputs[0]).is_context()) {
			return fail(LoadError::MALFORMED, line + ": the function takes its context first");
		}
		const TypeRecord &signature = image.record(r.replies[0].payload[0]);
		site.optional = together(signature) ? &signature : nullptr;
		std::vector<uint32_t> widths{ image.width(contract->inputs[0]) };
		if (site.self) {
			if (contract->inputs.size() < 2) {
				return fail(LoadError::MALFORMED, line + ": " + enters + " takes other values");
			}
			const TyNode *self_arg = node(contract->inputs[1]);
			if (!self_arg || self_arg->kind() != TyNode::BORROW || self_arg->as<TyNode::Borrow>().a != r.replies[0].payload[0]) {
				return fail(LoadError::MALFORMED, line + ": " + enters + " takes other values");
			}
			widths.push_back(image.width(contract->inputs[1]));
		}
		std::vector<const TypeRecord *> &bound = site.bound;
		for (TyId t : r.params) {
			widths.push_back(image.width(t));
			bound.push_back(&image.record(t));
		}
		if (kind == FunctionSite::STATIC && !contract->slot && contract->inputs.size() == 2 + f->params.size()) {
			widths.push_back(image.width(contract->inputs[1]));
			bound.push_back(&image.record(contract->inputs[1]));
		}
		for (TyId t : f->params) {
			widths.push_back(image.width(t));
		}
		const bool receives = bound.size() == 1 && bound[0]->kind == (kind == FunctionSite::METHOD && site.known ? ValueKind::OBJECT : ValueKind::BINDING);
		if (widths_of(contract->inputs) != widths || ((kind == FunctionSite::METHOD || contract->slot || (kind == FunctionSite::STATIC && !bound.empty())) && !receives)) {
			return fail(LoadError::MALFORMED, line + ": " + enters + " takes other values");
		}
		func_targets[p_request] = site.target;
		image.functions.push_back(std::make_unique<FunctionSite>(std::move(site)));
		const auto make = [](Thread &, void *p_site, const Slot *p_args, Slot *r_payload) -> uint32_t {
			r_payload[0] = make_function(*static_cast<const FunctionSite *>(p_site), p_args);
			return 0;
		};
		image.asks[p_request] = { make, image.functions.back().get() };
		return true;
	}

	// The type of a function that a call goes through, or null.
	const TyNode::Func *called(const Layout &l, const Callee &p_callee) const {
		const Callee::Var *v = p_callee.if_is<Callee::Var>();
		const TyNode *n = v ? node(atom_type(l, Atom{ Atom::Var{ v->x } })) : nullptr;
		n = n && n->kind() == TyNode::BORROW ? node(n->as<TyNode::Borrow>().a) : n;
		return n ? n->if_is<TyNode::Func>() : nullptr;
	}

	// What each exit of such a call gives. A function that returns nothing has
	// the type () for its result.
	std::vector<std::pair<TyId, uint32_t>> function_payload(const TyNode::Func &p_func, ExitKind p_kind) const {
		if (p_kind != ExitKind::OK) {
			return { { NO_TYPE, p_kind == ExitKind::FAULT ? width::FAULT : width::REASON } };
		}
		const TyNode *res = node(p_func.res);
		const TyNode::Tuple *none = res ? res->if_is<TyNode::Tuple>() : nullptr;
		return none && none->elems.empty() ? typed({}) : typed({ p_func.res });
	}

	bool call_function(const Entry &e, uint32_t p_entry, const Edge::Call &c, size_t p_at) {
		const Layout &l = layouts[p_entry];
		const TyNode::Func *f = called(l, c.callee);
		if (!f) {
			return fail(LoadError::MALFORMED, s(e.name) + ": a call through a value that is no function");
		}
		const VarId fn = c.callee.as<Callee::Var>().x;
		if (f->opt || f->rest) {
			return fail(LoadError::UNSUPPORTED, s(e.name) + ": a call through a value of " + image.type_text(l.type[fn]) + ", which has parameters that can be left out");
		}
		if (c.args.empty() || !image.record(atom_type(l, c.args[0])).is_context()) {
			return fail(LoadError::MALFORMED, s(e.name) + ": the call takes a context first");
		}
		std::vector<uint32_t> widths{ image.width(atom_type(l, c.args[0])) }, ops;
		for (TyId t : f->params) {
			widths.push_back(image.width(t));
		}
		if (!operands(e, p_entry, c.args, widths, "a call through a value", ops)) {
			return false;
		}
		emit({ OP_CALLV, l.offset[fn], 0, 0, 0, step_site(c.loc), uint32_t(c.args.size()) });
		code.insert(code.end(), ops.begin(), ops.end());
		code.push_back(l.type[fn]);
		for (ExitKind kind : { ExitKind::OK, ExitKind::FAULT, ExitKind::STOP }) {
			const Arm *a = find_arm(c.arms, exit_tag(kind));
			if (!a && kind != ExitKind::STOP) {
				return fail(LoadError::MALFORMED, s(e.name) + ": a call through a value has no arm " + exit_tag(kind));
			}
			if (a && !arm(e, p_entry, *a, p_at + 2 + uint32_t(kind), p_at)) {
				return false;
			}
		}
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

	bool layout() override {
		std::string foreign;
		if (!sigma_known() || !functions_known()) {
			return false;
		}
		if (!host.check_sigma(image, foreign)) {
			return fail(LoadError::UNBOUND, foreign);
		}
		if (!prims_known()) {
			return false;
		}
		for (uint32_t i = 0; i < p.storages.size(); i++) {
			storage_index.try_emplace(row_key(p.storages[i].name, p.storages[i].targs), i);
		}
		for (uint32_t i = 0; i < p.contracts.size(); i++) {
			contract_index.try_emplace(s(p.contracts[i].name), i);
		}
		image.entries.resize(p.entries.size());
		layouts.resize(p.entries.size());
		for (uint32_t i = 0; i < p.entries.size(); i++) {
			if (!layout_entry(i)) {
				return false;
			}
			image.entry_index.try_emplace(image.entries[i].name, i);
		}
		return true;
	}

	bool generate() override {
		storage_used.assign(p.storages.size(), false);
		request_used.assign(p.requests.size(), false);
		func_targets.assign(p.requests.size(), {});
		for (const auto &signal : p.signals) {
			step_site(signal.loc);
		}
		for (const auto &decl : p.decls) {
			for (const auto &member : decl.required) {
				step_site(member.loc);
			}
		}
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
			Host::Types types;
			if (storage_used[i] && !row_types(image.storage_text(i), p.storages[i].targs, types)) {
				return false;
			}
			if (storage_used[i] && !host.bind_storage(image, i, types, image.storages[i], why)) {
				return fail(LoadError::UNBOUND, image.storage_text(i) + ": " + why);
			}
		}
		image.asks.assign(p.requests.size(), {});
		for (uint32_t i = 0; i < p.requests.size(); i++) {
			std::string why;
			Host::Types types;
			if (request_used[i] && !row_types(image.request_text(i), p.requests[i].targs, types)) {
				return false;
			}
			if (request_used[i] && p.requests[i].enters && s(p.requests[i].name).rfind("func.", 0) == 0) {
				if (!makes_function(i)) {
					return false;
				}
				continue;
			}
			if (request_used[i] && !host.bind_request(image, i, types, image.asks[i], why)) {
				return fail(LoadError::UNBOUND, image.request_text(i) + ": " + why);
			}
		}
		for (EntryInfo &entry : image.entries) {
			for (uint32_t req : entry.asks) {
				if (func_targets[req]) {
					add_unique(entry.calls, func_targets[req]);
				}
			}
		}
		return true;
	}
};

} // namespace

std::string Image::type_text(k::TyId p_type) const {
	return print_type(source, p_type);
}

std::string Image::storage_text(uint32_t p_storage) const {
	return print_storage(source, p_storage);
}

std::string Image::request_text(uint32_t p_request) const {
	return print_request(source, p_request);
}

const Form &Image::form(k::TyId p_type) const {
	static const Form none;
	return p_type < forms.size() ? forms[p_type] : none;
}

const TypeRecord &Image::record(k::TyId p_type) const {
	static const TypeRecord none;
	const TypeRecord *r = form(p_type).record;
	return r ? *r : none;
}

ValueKind Image::kind(k::TyId p_type, k::TyId &r_inner) const {
	const Form &f = form(p_type);
	r_inner = f.inner != NO_TYPE ? f.inner : r_inner;
	return record(p_type).kind;
}

std::string Image::row_text(k::Str p_name, const std::vector<k::TyId> &p_types) const {
	std::string text = str(p_name);
	for (size_t i = 0; i < p_types.size(); i++) {
		text += (i ? ", " : "[") + type_text(p_types[i]);
	}
	return p_types.empty() ? text : text + "]";
}

bool Host::bind_prim(const Image &p_image, uint32_t p_prim, const Types &, PrimFn &, std::string &r_error) {
	const k::PrimDecl &q = p_image.program().prims[p_prim];
	r_error = "the run time has no " + p_image.row_text(q.name, q.targs);
	return false;
}

TypeRecords &Host::records() {
	static TypeRecords plain;
	return plain;
}

ClassOf Host::class_of() const {
	return nullptr;
}

int32_t Image::find_entry(const std::string &p_name) const {
	const auto found = entry_index.find(p_name);
	return found == entry_index.end() ? -1 : int32_t(found->second);
}

const Image &Image::owner(const std::string &p_name) const {
	const auto path = foreign.find(p_name);
	return path == foreign.end() ? *this : *needs.at(path->second);
}

EntryRef Image::find(const std::string &p_name) const {
	const Image &of = owner(p_name);
	const int32_t entry = of.find_entry(p_name);
	return entry < 0 ? EntryRef() : EntryRef{ &of, uint32_t(entry) };
}

const Class *Image::find_class(const std::string &p_name) const {
	const auto found = classes.find(p_name);
	return found == classes.end() ? nullptr : found->second;
}

const Place *Image::place_of(const k::Loc &p_loc) const {
	const std::string text = print_loc(source, p_loc);
	const auto found = std::find_if(sites.begin(), sites.end(), [&](const Place &p_place) { return p_place.text == text; });
	return found == sites.end() ? nullptr : &*found;
}

std::unique_ptr<Loading> start_loading(Image &r_image, Host &p_host, std::set<std::string> &r_slots, const std::vector<uint8_t> &p_lines, LoadError &r_error) {
	std::unique_ptr<Loader> loader = std::make_unique<Loader>(r_image, p_host, r_slots, r_error);
	loader->lines.read(p_lines.data(), p_lines.size(), r_image.source.header.body_hash); // Without it an error has no line.
	return loader;
}

} // namespace petrichor::exec
