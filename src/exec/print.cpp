#include "exec/print.h"

#include <cstdint>
#include <cstdio>
#include <string>
#include <vector>

// Follows CoreK.Program.print and showTy in lean/CoreK/Text.lean, branch for
// branch, so that the two texts of one program compare byte for byte.

namespace petrichor::exec {

namespace {

using namespace k;

template <typename T, typename F>
std::string commas(const std::vector<T> &p_items, F p_show) {
	std::string out;
	for (size_t i = 0; i < p_items.size(); i++) {
		out += (i ? ", " : "") + p_show(p_items[i]);
	}
	return out;
}

// CoreK.quote: a string literal of the text.
std::string quote(const std::string &p_text) {
	std::string out = "\"";
	for (const char c : p_text) {
		switch (c) {
			case '"':
				out += "\\\"";
				break;
			case '\\':
				out += "\\\\";
				break;
			case '\n':
				out += "\\n";
				break;
			case '\r':
				out += "\\r";
				break;
			case '\t':
				out += "\\t";
				break;
			default:
				if (uint8_t(c) < 0x20 || c == 0x7F) {
					char digits[8];
					std::snprintf(digits, sizeof(digits), "\\u{%x}", unsigned(uint8_t(c)));
					out += digits;
				} else {
					out += c;
				}
		}
	}
	return out + "\"";
}

// CoreK.hexBits: a float by the 16 digits of its bits.
std::string hex_bits(uint64_t p_bits) {
	std::string out = "0x";
	for (int shift = 60; shift >= 0; shift -= 4) {
		out += "0123456789abcdef"[p_bits >> shift & 15];
	}
	return out;
}

std::string index_list(const std::vector<uint32_t> &p_items) {
	return "[" + commas(p_items, [](uint32_t i) { return std::to_string(i); }) + "]";
}

struct Printer {
	const Artifact &a;
	const std::vector<std::string> *texts = nullptr; // Of the first types, already printed; empty where too long.
	mutable bool cut = false; // One of those was in what was printed.

	const std::string &s(Str p_index) const { return a.str(p_index); }

	std::string ty(TyId p_type) const {
		const std::vector<TyNode> &types = a.program.types;
		if (p_type >= types.size()) {
			return "?" + std::to_string(p_type);
		}
		if (texts && p_type < texts->size()) {
			cut = cut || (*texts)[p_type].empty();
			return (*texts)[p_type];
		}
		const auto list = [this](const std::vector<TyId> &p_list) { return commas(p_list, [this](TyId t) { return ty(t); }); };
		const TyNode &node = types[p_type];
		switch (node.kind()) {
			case TyNode::NAMED: {
				const TyNode::Named &n = node.as<TyNode::Named>();
				if (s(n.name) != "Option" || n.args.size() != 1) {
					return n.args.empty() ? s(n.name) : s(n.name) + "[" + list(n.args) + "]";
				}
				// What a function or a prefix ends with would take the `?` for itself.
				const TyId item = n.args[0];
				const int kind = item < types.size() ? types[item].kind() : TyNode::NAMED;
				const bool open = kind == TyNode::FUNC || (kind == TyNode::SUM && types[item].as<TyNode::Sum>().role == SumRole::STORAGE) || kind == TyNode::BORROW || kind == TyNode::EXIST;
				return open ? "(" + ty(item) + ")?" : ty(item) + "?";
			}
			case TyNode::TUPLE:
				return "(" + list(node.as<TyNode::Tuple>().elems) + ")";
			case TyNode::RECORD:
				return "(" + fields(node.as<TyNode::Record>().fields) + ")";
			case TyNode::SUM: {
				const TyNode::Sum &sum = node.as<TyNode::Sum>();
				if (sum.role == SumRole::CONTEXT) {
					return "Ctx";
				}
				if (sum.role == SumRole::STORAGE && sum.arms.size() == 2 && sum.arms[1].second.size() == 1) {
					return "Empty+" + ty(sum.arms[1].second.front().second);
				}
				if (sum.arms.empty()) {
					return "{ }";
				}
				return "{ " + commas(sum.arms, [&](const std::pair<Str, std::vector<std::pair<Str, TyId>>> &arm) { return s(arm.first) + "(" + fields(arm.second) + ")"; }) + " }";
			}
			case TyNode::FUNC: {
				const TyNode::Func &f = node.as<TyNode::Func>();
				std::string out = "func(";
				for (size_t i = 0; i < f.params.size(); i++) {
					out += (i ? ", " : "") + ty(f.params[i]) + (f.params.size() <= i + f.opt ? " =" : "");
				}
				out += f.rest ? (f.params.empty() ? "..." : ", ...") + ty(*f.rest) : "";
				return out + ") -> " + ty(f.res);
			}
			case TyNode::BORROW:
				return "&" + ty(node.as<TyNode::Borrow>().a);
			case TyNode::EXIST:
				return "%" + s(node.as<TyNode::Exist>().x) + ". " + ty(node.as<TyNode::Exist>().body);
		}
		return "";
	}

	// Fields, or a payload's positions, which may have no name.
	std::string fields(const std::vector<std::pair<Str, TyId>> &p_fields) const {
		return commas(p_fields, [this](const std::pair<Str, TyId> &x) { return s(x.first).empty() ? ty(x.second) : s(x.first) + ": " + ty(x.second); });
	}

	std::string names(const std::vector<Str> &p_names) const {
		return commas(p_names, [this](Str x) { return s(x); });
	}

	// showArgs: `[a, b]`, or nothing where there are none.
	std::string type_args(const std::vector<TyId> &p_args) const {
		return p_args.empty() ? "" : "[" + types(p_args) + "]";
	}

	std::string types(const std::vector<TyId> &p_list) const {
		return commas(p_list, [this](TyId t) { return ty(t); });
	}

	std::string role(const Role &p_role) const {
		switch (p_role.kind()) {
			case Role::FUNC:
				return "func";
			case Role::INIT:
				return "init";
			case Role::DEFAULT:
				return "default" + std::to_string(p_role.as<Role::Default>().param);
			case Role::GETTER:
				return "getter";
			case Role::SETTER:
				return "setter";
			case Role::ANNOTATION:
				return "annotation" + std::to_string(p_role.as<Role::Annotation>().i);
		}
		return "";
	}

	std::string loc(const Loc &p_loc) const {
		if (p_loc.kind() == Loc::NONE) {
			return "ℓ";
		}
		const Loc::Code &at = p_loc.as<Loc::Code>();
		std::string out = s(at.decl) + "#" + (at.role ? role(*at.role) : "decl") + "_";
		switch (at.spot.kind()) {
			case Spot::NODE:
				return out + std::to_string(at.spot.as<Spot::Node>().id);
			case Spot::NAME:
				return out + std::to_string(at.spot.as<Spot::Name>().id) + "_name";
			case Spot::OPERATOR:
				return out + std::to_string(at.spot.as<Spot::Operator>().id) + "_" + std::to_string(at.spot.as<Spot::Operator>().i);
		}
		return out;
	}

	std::string lit(const Lit &p_lit) const {
		switch (p_lit.kind()) {
			case Lit::INT:
				return std::to_string(p_lit.as<Lit::Int>().v);
			case Lit::FLOAT:
				return hex_bits(p_lit.as<Lit::Float>().bits);
			case Lit::BOOL:
				return p_lit.as<Lit::Bool>().b ? "true" : "false";
			case Lit::NONE:
				return "None";
			case Lit::STR:
				return quote(s(p_lit.as<Lit::Str>().text));
			case Lit::NAME:
				return "&" + quote(s(p_lit.as<Lit::Name>().text));
			case Lit::PATH:
				return "^" + quote(s(p_lit.as<Lit::Path>().text));
			case Lit::LOC:
				return loc(p_lit.as<Lit::Loc>().l);
		}
		return "";
	}

	std::string type_params(const std::vector<TypeParam> &p_params) const {
		if (p_params.empty()) {
			return "";
		}
		return "[" + commas(p_params, [this](const TypeParam &x) {
			std::string out = s(x.name);
			for (size_t i = 0; i < x.bounds.size(); i++) {
				out += (i ? " & " : ": ") + ty(x.bounds[i]);
			}
			return out;
		}) + "]";
	}

	std::string var(const std::vector<Str> &p_vars, VarId p_var) const {
		return p_var < p_vars.size() ? s(p_vars[p_var]) : "?" + std::to_string(p_var);
	}

	std::string atom(const std::vector<Str> &p_vars, const Atom &p_atom) const {
		return p_atom.kind() == Atom::VAR ? var(p_vars, p_atom.as<Atom::Var>().x) : lit(p_atom.as<Atom::Lit>().l);
	}

	// showFact: `q(args)`, or the one argument alone when `q` is empty.
	std::string fact(const std::vector<Str> &p_vars, const Fact &p_fact) const {
		const std::string args = commas(p_fact.args, [&](const CArg &arg) -> std::string {
			switch (arg.kind()) {
				case CArg::VAR:
					return var(p_vars, arg.as<CArg::Var>().x);
				case CArg::LIT:
					return lit(arg.as<CArg::Lit>().l);
				case CArg::READ: {
					const CArg::Read &r = arg.as<CArg::Read>();
					return "@" + s(r.s) + type_args(r.targs) + "(" + commas(r.locs, [&](const Atom &x) { return atom(p_vars, x); }) + ")";
				}
			}
			return "";
		});
		return s(p_fact.pred).empty() ? args : s(p_fact.pred) + "(" + args + ")";
	}

	// showPres: ` pre TERM else K` for each.
	std::string pres(const std::vector<Pre> &p_pres) const {
		const auto parg = [this](const PArg &x) { return x.kind() == PArg::ARG ? "#" + std::to_string(x.as<PArg::Arg>().i) : lit(x.as<PArg::Lit>().l); };
		std::string out;
		for (const Pre &pr : p_pres) {
			const std::string t = commas(pr.args, [&](const PLeaf &leaf) {
				if (leaf.kind() == PLeaf::VAL) {
					return parg(leaf.as<PLeaf::Val>().a);
				}
				const PLeaf::Read &r = leaf.as<PLeaf::Read>();
				return "@" + s(r.s) + type_args(r.targs) + "(" + commas(r.locs, parg) + ")";
			});
			out += " pre " + (s(pr.check).empty() ? t : s(pr.check) + "(" + t + ")") + " else " + s(pr.fault);
		}
		return out;
	}

	std::string opref(const OpRef &p_op) const {
		return s(p_op.name) + type_args(p_op.args);
	}

	// showTypeDecl
	std::string type_decl(const TypeDecl &d) const {
		const auto head = [this](Str p_name, const std::vector<Str> &p_params) {
			return "type " + s(p_name) + (p_params.empty() ? "" : "[" + names(p_params) + "]") + " = ";
		};
		const auto listed = [this](const char *p_word, const std::vector<TyId> &p_types) {
			return p_types.empty() ? "" : p_word + type_args(p_types);
		};
		switch (d.kind()) {
			case TypeDecl::CLS: {
				const TypeDecl::Cls &c = d.as<TypeDecl::Cls>();
				return head(c.name, c.params) + "class" + (c.base ? " extends " + s(*c.base) + type_args(c.base_args) : "") + (c.bound ? " bound" : "") + listed(" implements ", c.ifaces);
			}
			case TypeDecl::IFACE: {
				const TypeDecl::Iface &c = d.as<TypeDecl::Iface>();
				return head(c.name, c.params) + "interface" + listed(" extends ", c.parents);
			}
			case TypeDecl::DATA: {
				const TypeDecl::Data &c = d.as<TypeDecl::Data>();
				return head(c.name, c.params) + ty(c.body);
			}
			case TypeDecl::ENUM: {
				const TypeDecl::Enum &c = d.as<TypeDecl::Enum>();
				const std::string cases = commas(c.cases, [this](const std::pair<Str, int64_t> &x) { return s(x.first) + " = " + std::to_string(x.second); });
				return "type " + s(c.name) + " = enum" + (c.is_open ? " open" : "") + (cases.empty() ? " { }" : " { " + cases + " }");
			}
		}
		return "";
	}

	// showDecl
	std::string decl(const DeclInfo &d) const {
		const char *form = d.form == DeclForm::CONCRETE ? " concrete" : (d.form == DeclForm::ABSTRACT ? " abstract" : " interface");
		return "decl " + s(d.name) + form + (d.outer ? " in " + s(*d.outer) : "") + (d.required.empty() ? "" : " required [" + commas(d.required, [this](const Required &r) { return s(r.name) + (r.loc.kind() == Loc::NONE ? "" : " @" + loc(r.loc)); }) + "]") + " at " + quote(s(d.print));
	}

	std::string storage(const Storage &st) const {
		std::string out = "storage " + s(st.name) + type_args(st.targs) + "(" + types(st.locators) + "): " + ty(st.content);
		out += st.access == Access::READ ? " ro" : "";
		out += st.shared ? " shared" : "";
		out += pres(st.pres);
		out += st.wpres.empty() ? "" : " write" + pres(st.wpres);
		out += st.empty ? " empty " + s(*st.empty) : "";
		return out;
	}

	std::string request(const Request &r) const {
		std::string out = "request " + s(r.name) + type_args(r.targs) + "(" + types(r.params) + ")";
		out += r.take.empty() ? "" : " take " + index_list(r.take);
		out += r.borrows.empty() ? "" : " borrow " + index_list(r.borrows);
		out += r.yields ? " yields" : "";
		out += r.releases ? " releases" : "";
		out += r.fails ? " fails " + s(*r.fails) : "";
		out += r.enters ? " enters " + s(*r.enters) : "";
		out += pres(r.pres);
		out += " {";
		for (const Reply &y : r.replies) {
			out += " " + s(y.tag) + "(" + types(y.payload) + ")";
			out += y.kind == ReplyKind::FAULT ? " fault" : "";
			out += y.kind == ReplyKind::STOP ? " stop" : "";
		}
		return out + " }";
	}

	std::string contract(const Contract &c) const {
		std::string out = "contract " + s(c.name) + type_params(c.type_params) + "(" + types(c.inputs) + ") -> (" + types(c.outputs) + ")";
		if (c.ctxs.size() == 1) {
			out += c.ctxs[0] == ExecCtx::SYNC ? " ctx sync" : " ctx run";
		}
		out += c.final ? " final" : "";
		out += c.slot ? " slot" : "";
		if (c.delta) {
			out += *c.delta ? " delta 1" : " delta 0";
		}
		out += c.version ? " version " + s(*c.version) : "";
		out += pres(c.pres);
		out += " {";
		for (const ExitSpec &x : c.exits) {
			out += x.kind == ExitKind::OK ? " ok" : (x.kind == ExitKind::FAULT ? " fault" : " stop");
		}
		return out + " }";
	}

	std::string call_key() const {
		return a.program.call_pres.empty() ? "" : "call direct" + pres(a.program.call_pres);
	}

	std::string prim(const PrimDecl &q) const {
		return "prim " + s(q.name) + type_args(q.targs) + "(" + types(q.params) + ") -> " + ty(q.result) + pres(q.pres);
	}

	std::string program() const {
		const Program &p = a.program;
		std::string out = p.home ? "home " + quote(s(p.home->path)) + " " + s(p.home->root) + "\n" : "";
		for (const UnitRef &u : p.units) {
			out += "unit " + quote(s(u.name)) + " at " + quote(s(u.print)) + " [" + names(u.names) + "]\n";
		}
		for (const TypeDecl &d : p.type_decls) {
			out += type_decl(d) + "\n";
		}
		for (const DeclInfo &d : p.decls) {
			out += decl(d) + "\n";
		}
		for (const PrimDecl &q : p.prims) {
			out += prim(q) + "\n";
		}
		for (const Storage &st : p.storages) {
			out += storage(st) + "\n";
		}
		for (const Request &r : p.requests) {
			out += request(r) + "\n";
		}
		out += call_key().empty() ? "" : call_key() + "\n";
		for (const Contract &c : p.contracts) {
			out += contract(c) + "\n";
		}
		for (const Inst &i : p.insts) {
			out += "inst " + s(i.name) + type_args(i.targs) + "(" + types(i.inputs) + ") -> (" + types(i.outputs) + ")\n";
		}
		for (const Impl &i : p.impls) {
			out += "impl " + s(i.owner) + ": " + s(i.key) + " = " + s(i.entry) + "\n";
		}
		for (const HostProperty &x : p.properties) {
			out += "property " + s(x.owner) + ": " + quote(s(x.name)) + " " + index_list({ x.usage, x.hint }) + " " + (x.text ? quote(s(*x.text)) : "auto");
			if (x.kind) {
				out += " kind " + std::to_string(*x.kind);
			}
			if (!s(x.class_name).empty()) {
				out += " named " + quote(s(x.class_name));
			}
			if (!x.parts.empty()) {
				out += " parts [" + commas(x.parts, [this](const auto &p) {
					return quote(s(p.first)) + " {" + commas(p.second, [this](const auto &item) { return quote(s(item.first)) + " = " + std::to_string(item.second); }) + "}";
				}) + "]";
			}
			if (!x.numbers.empty()) {
				out += " numbers [" + commas(x.numbers, hex_bits) + "]";
			}
			out += "\n";
		}
		for (const HostSignal &x : p.signals) {
			out += "signal " + s(x.owner) + ": " + s(x.name) + "(" + names(x.names) + "): " + ty(x.type) + " @" + loc(x.loc) + "\n";
		}
		for (const HostRpc &x : p.rpcs) {
			out += "rpc " + s(x.owner) + ": " + s(x.name) + " " + std::to_string(x.mode);
			if (x.call_local) {
				out += *x.call_local ? " local true" : " local false";
			}
			if (x.transfer_mode) {
				out += " transfer " + std::to_string(*x.transfer_mode);
			}
			if (x.channel) {
				out += " channel " + std::to_string(*x.channel);
			}
			out += "\n";
		}
		for (const Entry &e : p.entries) {
			const auto v = [&](VarId x) { return var(e.vars, x); };
			const auto loan = [&](const Loan &l) {
				const Lender::Held *held = l.lender.if_is<Lender::Held>();
				return v(l.var) + (held ? " of " + v(held->x) : (l.lender.kind() == Lender::SLOT ? " slot" : " caller"));
			};
			for (const Block &b : e.blocks) {
				const BlockContract &c = b.contract;
				if (c.uses.empty() && c.facts.empty() && c.borrows.empty()) {
					continue;
				}
				out += "block " + s(e.name) + " " + s(b.name);
				out += c.uses.empty() ? "" : " uses [" + commas(c.uses, v) + "]";
				out += c.facts.empty() ? "" : " facts [" + commas(c.facts, [&](const Fact &f) { return fact(e.vars, f); }) + "]";
				out += c.borrows.empty() ? "" : " borrows [" + commas(c.borrows, loan) + "]";
				out += "\n";
			}
		}
		bool first = out.empty();
		for (const Entry &e : p.entries) {
			out += first ? "" : "\n";
			first = false;
			out += entry(e);
		}
		return out;
	}

	std::string entry(const Entry &e) const {
		const auto v = [&](VarId x) { return var(e.vars, x); };
		const auto atoms = [&](const std::vector<Atom> &xs) { return commas(xs, [&](const Atom &x) { return atom(e.vars, x); }); };
		const auto hand = [&](const std::vector<VarId> &h) { return h.empty() ? std::string() : " hand(" + commas(h, v) + ")"; };
		const auto target = [&](const Target &t) {
			const std::string name = t.block < e.blocks.size() ? s(e.blocks[t.block].name) : "?" + std::to_string(t.block);
			return name + "(" + atoms(t.args) + ")";
		};
		const auto arms = [&](const std::vector<Arm> &xs) {
			if (xs.empty()) {
				return std::string(" { }\n");
			}
			std::string out = " {\n";
			for (const Arm &r : xs) {
				out += "        " + s(r.tag) + "(" + commas(r.binds, v) + ") -> " + target(r.target) + "\n";
			}
			return out + "    }\n";
		};
		std::string out = s(e.name) + type_params(e.type_params) + "(" + types(e.inputs) + ") -> (" + types(e.outputs) + ") {\n";
		for (const Block &b : e.blocks) {
			out += s(b.name) + "(" + commas(b.params, [&](const std::pair<VarId, TyId> &x) { return v(x.first) + ": " + ty(x.second); }) + "):\n";
			for (const Stmt &st : b.stmts) {
				switch (st.kind()) {
					case Stmt::PURE: {
						const Stmt::Pure &x = st.as<Stmt::Pure>();
						out += "    " + v(x.dst) + ": " + ty(x.ty) + " = pure " + opref(x.op) + "(" + atoms(x.args) + ")\n";
						break;
					}
					case Stmt::LOAD: {
						const Stmt::Load &x = st.as<Stmt::Load>();
						out += "    " + v(x.dst) + ": " + ty(x.ty) + " = load " + opref(x.op) + "(" + atoms(x.args) + ")\n";
						break;
					}
					case Stmt::SWAP: {
						const Stmt::Swap &x = st.as<Stmt::Swap>();
						const std::string last = x.new_ ? "Full(" + atom(e.vars, *x.new_) + ")" : "Empty";
						const std::string all = x.args.empty() ? last : atoms(x.args) + ", " + last;
						out += "    " + v(x.dst) + ": " + ty(x.ty) + " = swap " + opref(x.op) + "(" + all + ")\n";
						break;
					}
					case Stmt::CHECK: {
						const Stmt::Check &x = st.as<Stmt::Check>();
						out += "    " + v(x.dst) + ": " + ty(x.ty) + " = check " + fact(e.vars, x.f) + "\n";
						break;
					}
				}
			}
			const Edge &edge = b.edge;
			switch (edge.kind()) {
				case Edge::JUMP:
					out += "    jump " + target(edge.as<Edge::Jump>().t) + "\n";
					break;
				case Edge::CASE:
					out += "    case " + atom(e.vars, edge.as<Edge::Case>().scrut) + arms(edge.as<Edge::Case>().arms);
					break;
				case Edge::CALL: {
					const Edge::Call &x = edge.as<Edge::Call>();
					const Callee::Op *op = x.callee.if_is<Callee::Op>();
					const Callee::Slot *slot = x.callee.if_is<Callee::Slot>();
					const std::string callee = op ? opref(op->r) : (slot ? "dispatch " + opref(slot->r) : v(x.callee.as<Callee::Var>().x));
					out += "    call " + callee + "(" + atoms(x.args) + ") @" + loc(x.loc) + arms(x.arms);
					break;
				}
				case Edge::ASK: {
					const Edge::Ask &x = edge.as<Edge::Ask>();
					out += "    ask " + opref(x.op) + "(" + atoms(x.args) + ") @" + loc(x.loc) + arms(x.arms);
					break;
				}
				case Edge::PARK: {
					const Edge::Park &x = edge.as<Edge::Park>();
					const std::string deep = x.on_deep ? ",\n        deep -> " + target(*x.on_deep) : "";
					out += "    park " + atom(e.vars, x.ticket) + " {\n        resume(" + v(x.resume) + ") -> " + target(x.on_resume) + ",\n        stop(" + v(x.stop) + ") -> " + target(x.on_stop) + deep + "\n    }\n";
					break;
				}
				case Edge::END_OK:
					out += "    end ok(" + atoms(edge.as<Edge::EndOk>().vals) + ")" + hand(edge.as<Edge::EndOk>().hand) + "\n";
					break;
				case Edge::END_FAULT:
					out += "    end fault(" + atom(e.vars, edge.as<Edge::EndFault>().a) + ")" + hand(edge.as<Edge::EndFault>().hand) + "\n";
					break;
				case Edge::END_STOP:
					out += "    end stop(" + atom(e.vars, edge.as<Edge::EndStop>().a) + ")" + hand(edge.as<Edge::EndStop>().hand) + "\n";
					break;
			}
		}
		return out + "}\n";
	}
};

} // namespace

std::string print(const Artifact &p_artifact) {
	return Printer{ p_artifact }.program();
}

std::string print_type(const Artifact &p_artifact, TyId p_type) {
	return Printer{ p_artifact }.ty(p_type);
}

std::vector<std::string> print_types(const Artifact &p_artifact, size_t p_max) {
	std::vector<std::string> texts;
	const Printer printer{ p_artifact, &texts };
	for (TyId t = 0; t < p_artifact.program.types.size(); t++) {
		printer.cut = false;
		std::string text = printer.ty(t);
		texts.push_back(printer.cut || text.size() > p_max ? "" : std::move(text));
	}
	return texts;
}

std::string print_loc(const Artifact &p_artifact, const Loc &p_loc) {
	return Printer{ p_artifact }.loc(p_loc);
}

std::string print_type_decl(const Artifact &p_artifact, uint32_t p_decl) {
	return Printer{ p_artifact }.type_decl(p_artifact.program.type_decls[p_decl]);
}

std::string print_decl(const Artifact &p_artifact, uint32_t p_decl) {
	return Printer{ p_artifact }.decl(p_artifact.program.decls[p_decl]);
}

std::string print_contract(const Artifact &p_artifact, uint32_t p_contract) {
	return Printer{ p_artifact }.contract(p_artifact.program.contracts[p_contract]);
}

std::string print_prim(const Artifact &p_artifact, uint32_t p_prim) {
	return Printer{ p_artifact }.prim(p_artifact.program.prims[p_prim]);
}

std::string print_storage(const Artifact &p_artifact, uint32_t p_storage) {
	return Printer{ p_artifact }.storage(p_artifact.program.storages[p_storage]);
}

std::string print_request(const Artifact &p_artifact, uint32_t p_request) {
	return Printer{ p_artifact }.request(p_artifact.program.requests[p_request]);
}

std::string print_call_key(const Artifact &p_artifact) {
	return Printer{ p_artifact }.call_key();
}

} // namespace petrichor::exec
