#include "exec/print.h"

#include <cstdint>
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

std::string index_list(const std::vector<uint32_t> &p_items) {
	return "[" + commas(p_items, [](uint32_t i) { return std::to_string(i); }) + "]";
}

struct Printer {
	const Artifact &a;

	const std::string &s(Str p_index) const { return a.str(p_index); }

	std::string ty(TyId p_type) const {
		const std::vector<TyNode> &types = a.program.types;
		if (p_type >= types.size()) {
			return "?" + std::to_string(p_type);
		}
		const auto list = [this](const std::vector<TyId> &p_list) { return commas(p_list, [this](TyId t) { return ty(t); }); };
		const TyNode &node = types[p_type];
		switch (node.kind()) {
			case TyNode::NAMED: {
				const TyNode::Named &n = node.as<TyNode::Named>();
				return n.args.empty() ? s(n.name) : s(n.name) + "[" + list(n.args) + "]";
			}
			case TyNode::OPTION:
				return ty(node.as<TyNode::Option>().a) + "?";
			case TyNode::TUPLE:
				return "(" + list(node.as<TyNode::Tuple>().elems) + ")";
			case TyNode::SUM: {
				const TyNode::Sum &sum = node.as<TyNode::Sum>();
				if (sum.arms.empty()) {
					return "{ }";
				}
				return "{ " + commas(sum.arms, [&](const std::pair<Str, std::vector<TyId>> &arm) { return s(arm.first) + "(" + list(arm.second) + ")"; }) + " }";
			}
			case TyNode::EMPTY_PLUS:
				return "Empty+" + ty(node.as<TyNode::EmptyPlus>().a);
			case TyNode::BORROW:
				return "&" + ty(node.as<TyNode::Borrow>().a);
			case TyNode::EXIST:
				return "∃" + s(node.as<TyNode::Exist>().x) + ". " + ty(node.as<TyNode::Exist>().body);
		}
		return "";
	}

	std::string types(const std::vector<TyId> &p_list) const {
		return commas(p_list, [this](TyId t) { return ty(t); });
	}

	std::string lit(const Lit &p_lit) const {
		switch (p_lit.kind()) {
			case Lit::INT:
				return std::to_string(p_lit.as<Lit::Int>().v);
			case Lit::FLOAT:
				return s(p_lit.as<Lit::Float>().text);
			case Lit::BOOL:
				return p_lit.as<Lit::Bool>().b ? "true" : "false";
			case Lit::NONE:
				return "None";
			case Lit::LOC:
				return s(p_lit.as<Lit::Loc>().text);
		}
		return "";
	}

	std::string type_params(const std::vector<TypeParam> &p_params) const {
		if (p_params.empty()) {
			return "";
		}
		return "[" + commas(p_params, [this](const TypeParam &x) { return x.bound ? s(x.name) + ": " + ty(*x.bound) : s(x.name); }) + "]";
	}

	std::string var(const std::vector<Str> &p_vars, VarId p_var) const {
		return p_var < p_vars.size() ? s(p_vars[p_var]) : "?" + std::to_string(p_var);
	}

	std::string fact(const std::vector<Str> &p_vars, const Fact &p_fact) const {
		return s(p_fact.pred) + "(" + commas(p_fact.args, [&](const CArg &arg) -> std::string {
			switch (arg.kind()) {
				case CArg::POS:
					return "#" + std::to_string(arg.as<CArg::Pos>().i);
				case CArg::VAR:
					return var(p_vars, arg.as<CArg::Var>().x);
				case CArg::LIT:
					return lit(arg.as<CArg::Lit>().l);
			}
			return "";
		}) + ")";
	}

	std::string opref(const OpRef &p_op) const {
		return p_op.args.empty() ? s(p_op.name) : s(p_op.name) + "[" + types(p_op.args) + "]";
	}

	std::string storage(const Storage &st) const {
		std::string out = "storage " + s(st.name) + "(" + types(st.locators) + "): " + ty(st.content);
		out += st.access == Access::READ ? " ro" : "";
		out += st.shared ? " shared" : "";
		out += st.own ? " own" : "";
		return out;
	}

	std::string request(const Request &r) const {
		std::string out = "request " + s(r.name) + "(" + types(r.params) + ")";
		out += r.take.empty() ? "" : " take " + index_list(r.take);
		out += r.borrows.empty() ? "" : " borrow " + index_list(r.borrows);
		out += r.yields ? " yields" : "";
		out += r.releases ? " releases" : "";
		out += " {";
		for (const Reply &y : r.replies) {
			out += " " + s(y.tag) + "(" + types(y.payload) + ")";
			out += y.give.empty() ? "" : " give " + index_list(y.give);
			out += y.kind == ReplyKind::FAULT ? " fault" : "";
			out += y.kind == ReplyKind::STOP ? " stop" : "";
		}
		return out + " }";
	}

	std::string program() const {
		const Program &p = a.program;
		std::string out;
		for (const TypeDecl &d : p.type_decls) {
			if (const TypeDecl::Cls *cls = d.if_is<TypeDecl::Cls>()) {
				out += "type " + s(cls->name) + " = class\n";
			} else {
				const TypeDecl::Sum &sum = d.as<TypeDecl::Sum>();
				const std::string params = sum.params.empty() ? "" : "[" + commas(sum.params, [this](Str x) { return s(x); }) + "]";
				out += "type " + s(sum.name) + params + " = " + ty(sum.body) + "\n";
			}
		}
		for (const Storage &st : p.storages) {
			out += storage(st) + "\n";
		}
		for (const Request &r : p.requests) {
			out += request(r) + "\n";
		}
		for (const Contract &c : p.contracts) {
			out += "contract " + s(c.name) + type_params(c.type_params) + "(" + types(c.inputs) + ") -> (" + types(c.outputs) + ")";
			if (c.ctx) {
				out += *c.ctx == ExecCtx::SYNC ? " ctx sync" : " ctx run";
			}
			out += c.final ? " final" : "";
			if (c.delta) {
				out += *c.delta ? " delta 1" : " delta 0";
			}
			out += c.thread ? " thread " + s(*c.thread) : "";
			out += c.version ? " version " + s(*c.version) : "";
			if (!c.pre.empty()) {
				out += " pre [" + commas(c.pre, [this](const Fact &f) { return fact({}, f); }) + "]";
			}
			out += c.take.empty() ? "" : " take " + index_list(c.take);
			if (!c.effects.empty()) {
				out += " effects [" + commas(c.effects, [this](Str x) { return s(x); }) + "]";
			}
			out += " {";
			for (const ExitSpec &x : c.exits) {
				out += x.kind == ExitKind::OK ? " ok" : (x.kind == ExitKind::FAULT ? " fault" : " stop");
				out += x.give.empty() ? "" : " give " + index_list(x.give);
			}
			out += " }\n";
		}
		for (const Entry &e : p.entries) {
			const auto v = [&](VarId x) { return var(e.vars, x); };
			for (const Block &b : e.blocks) {
				const BlockContract &c = b.contract;
				if (c.uses.empty() && c.facts.empty() && c.holds.empty() && c.borrows.empty()) {
					continue;
				}
				out += "block " + s(e.name) + " " + s(b.name);
				out += c.uses.empty() ? "" : " uses [" + commas(c.uses, v) + "]";
				out += c.facts.empty() ? "" : " facts [" + commas(c.facts, [&](const Fact &f) { return fact(e.vars, f); }) + "]";
				out += c.holds.empty() ? "" : " holds [" + commas(c.holds, v) + "]";
				out += c.borrows.empty() ? "" : " borrows [" + commas(c.borrows, v) + "]";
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
		const auto atom = [&](const Atom &x) { return x.kind() == Atom::VAR ? v(x.as<Atom::Var>().x) : lit(x.as<Atom::Lit>().l); };
		const auto atoms = [&](const std::vector<Atom> &xs) { return commas(xs, atom); };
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
						const std::string last = x.new_ ? "Full(" + atom(*x.new_) + ")" : "Empty";
						const std::string all = x.args.empty() ? last : atoms(x.args) + ", " + last;
						out += "    " + v(x.dst) + ": " + ty(x.ty) + " = swap " + opref(x.op) + "(" + all + ")\n";
						break;
					}
					case Stmt::HOLD: {
						const Stmt::Hold &x = st.as<Stmt::Hold>();
						out += "    " + v(x.dst) + ": " + ty(x.ty) + " = hold Empty\n";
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
					out += "    case " + atom(edge.as<Edge::Case>().scrut) + arms(edge.as<Edge::Case>().arms);
					break;
				case Edge::CALL: {
					const Edge::Call &x = edge.as<Edge::Call>();
					const std::string callee = x.callee.kind() == Callee::OP ? opref(x.callee.as<Callee::Op>().r) : v(x.callee.as<Callee::Var>().x);
					out += "    call " + callee + "(" + atoms(x.args) + ") @" + s(x.loc) + arms(x.arms);
					break;
				}
				case Edge::ASK: {
					const Edge::Ask &x = edge.as<Edge::Ask>();
					out += "    ask " + opref(x.op) + "(" + atoms(x.args) + ") @" + s(x.loc) + arms(x.arms);
					break;
				}
				case Edge::PARK: {
					const Edge::Park &x = edge.as<Edge::Park>();
					out += "    park " + atom(x.ticket) + " {\n        resume(" + v(x.resume) + ") -> " + target(x.on_resume) + ",\n        stop(" + v(x.stop) + ") -> " + target(x.on_stop) + "\n    }\n";
					break;
				}
				case Edge::END_OK:
					out += "    end ok(" + atoms(edge.as<Edge::EndOk>().vals) + ")" + hand(edge.as<Edge::EndOk>().hand) + "\n";
					break;
				case Edge::END_FAULT:
					out += "    end fault(" + atom(edge.as<Edge::EndFault>().a) + ")" + hand(edge.as<Edge::EndFault>().hand) + "\n";
					break;
				case Edge::END_STOP:
					out += "    end stop(" + atom(edge.as<Edge::EndStop>().a) + ")" + hand(edge.as<Edge::EndStop>().hand) + "\n";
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

std::string print_storage(const Artifact &p_artifact, uint32_t p_storage) {
	return Printer{ p_artifact }.storage(p_artifact.program.storages[p_storage]);
}

std::string print_request(const Artifact &p_artifact, uint32_t p_request) {
	return Printer{ p_artifact }.request(p_artifact.program.requests[p_request]);
}

} // namespace petrichor::exec
