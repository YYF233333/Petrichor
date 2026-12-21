#include "compiler/body/judgment.h"

namespace petrichor::compiler::body {

Round::Round(core_e::Builder &p_code, Flow p_flow) :
		code_(&p_code), mark_(p_code.mark()), flow_(std::move(p_flow)) {}

void Round::read(uint32_t p_local, Judgment<Reading> p_judgment) {
	readings_.emplace_back(p_local, std::move(p_judgment));
}

GroupSolver::GroupSolver(core_e::Builder &p_code, std::function<base::Location(uint32_t)> p_place) :
		code_(&p_code), place_(std::move(p_place)) {}

Committed GroupSolver::commit(Round &p_round) {
	Committed committed;
	for (auto &[local, judgment] : p_round.readings_) {
		if (const Pending *pending = std::get_if<Pending>(&judgment)) {
			(void)pending;
			committed.readings_.emplace_back(local, Refuted{ p_round.diagnostics_.error(place_(local), "The type here depends on itself; write it.") });
		} else if (auto *settled = std::get_if<Settled<Reading>>(&judgment)) {
			committed.readings_.emplace_back(local, *settled);
		} else if (std::holds_alternative<Unreachable>(judgment)) {
			committed.readings_.emplace_back(local, Unreachable{});
		} else {
			committed.readings_.emplace_back(local, std::get<Refuted>(judgment));
		}
	}
	committed.diagnostics_ = p_round.diagnostics_.take();
	committed.flow_ = p_round.out_ ? std::move(*p_round.out_) : std::move(p_round.flow_);
	committed.fragment_ = p_round.fragment_;
	if (!open_.empty()) {
		// Committed into the round around it, with which it stays or goes.
		Round &outer = *open_.back();
		for (const auto &[local, final] : committed.readings_) {
			std::visit([&, local = local](const auto &p_answer) { outer.readings_.emplace_back(local, p_answer); }, final);
		}
		for (const base::Diagnostic &diagnostic : committed.diagnostics_) {
			outer.diagnostics_.report(diagnostic);
		}
	}
	return committed;
}

Committed GroupSolver::single(GroupKind p_kind, const Flow &p_flow, const RoundFn &p_round) {
	(void)p_kind;
	Round round(*code_, p_flow);
	open_.push_back(&round);
	p_round(round);
	open_.pop_back();
	return commit(round);
}

namespace {

// The head hypothesis after a round: a local is carried once a back edge
// gives it another name than the head, and its view there is the declared
// type once a back edge sees another (spec §3.7.2 第 2 项: widening, which
// also ends an oscillation).
Flow next_hypothesis(const Flow &p_head, const std::vector<Flow> &p_back_edges) {
	Flow next = p_head;
	for (const Flow &edge : p_back_edges) {
		if (!edge.reachable) {
			continue;
		}
		for (size_t i = 0; i < next.locals.size() && i < edge.locals.size(); i++) {
			Flow::Local &local = next.locals[i];
			if (local.current.index != core_e::NONE && edge.locals[i].current.index != local.current.index) {
				local.current = core_e::Var();
			}
			if (edge.locals[i].view != local.view) {
				local.view = local.declared;
			}
		}
	}
	return next;
}

bool same_hypothesis(const Flow &p_a, const Flow &p_b) {
	if (p_a.locals.size() != p_b.locals.size()) {
		return false;
	}
	for (size_t i = 0; i < p_a.locals.size(); i++) {
		if (p_a.locals[i].current.index != p_b.locals[i].current.index || p_a.locals[i].view != p_b.locals[i].view) {
			return false;
		}
	}
	return true;
}

} // namespace

Committed GroupSolver::fix(const Flow &p_entry, const RoundFn &p_round) {
	Flow hypothesis = p_entry;
	for (;;) {
		Round round(*code_, hypothesis);
		open_.push_back(&round);
		p_round(round);
		open_.pop_back();
		Flow next = next_hypothesis(hypothesis, round.back_edges_);
		// Each round carries more locals or widens more views, or is the last:
		// the hypothesis only moves up a finite order.
		if (same_hypothesis(next, hypothesis)) {
			return commit(round);
		}
		code_->rewind(round.mark_);
		hypothesis = std::move(next);
	}
}

} // namespace petrichor::compiler::body
