#include "exec/function.h"

#include "exec/domain.h"

#include <algorithm>
#include <utility>

namespace petrichor::exec {

Slot make_function(const FunctionSite &p_site, const Slot *p_bound) {
	Function *f = new Function;
	f->image = p_site.image->hold();
	f->site = &p_site;
	f->target = f->same = p_site.target;
	if (p_site.slot) {
		f->target = dispatched(*p_site.image, p_site.slot, { p_bound[0], p_bound[1] }, f->implementation, &f->same);
	}
	size_t width = 0;
	for (const TypeRecord *type : p_site.bound) {
		width += type->width;
	}
	if (p_site.kind == FunctionSite::STATIC) {
		f->bound.assign(width, 0);
	} else {
		f->bound.assign(p_bound, p_bound + width);
	}
	if (p_site.known && p_site.kind == FunctionSite::METHOD) {
		f->bound[1] = 0; // `self` seen as the engine's class still carries its script's binding.
	}
	if (p_site.retain) {
		p_site.retain(p_site.retain_context, f->retained);
	}
	return Slot(uintptr_t(f));
}

bool hold_function(const TypeRecord &, const Slot *p_from, Slot *r_to) {
	function_of(p_from[0]).holds.fetch_add(1, std::memory_order_relaxed);
	r_to[0] = p_from[0];
	return true;
}

void drop_function(const TypeRecord &, Slot *p_value) {
	// A chain of bound functions has no call-depth limit. Keep each
	// enclosing image until its captures have gone in reverse order.
	struct Pending {
		std::unique_ptr<Function> fn;
		size_t next;
		size_t end;
	};
	std::vector<Pending> pending;
	const auto release = [&](Slot p_slot) {
		Function &f = function_of(p_slot);
		if (f.holds.fetch_sub(1, std::memory_order_acq_rel) == 1) {
			std::unique_ptr<Function> last(&f);
			if (f.site->kind == FunctionSite::CLOSURE && !f.site->bound.empty()) {
				pending.push_back({ std::move(last), f.site->bound.size(), f.bound.size() });
			}
		}
	};
	release(*p_value);
	while (!pending.empty()) {
		Pending &p = pending.back();
		if (!p.next) {
			pending.pop_back();
			continue;
		}
		const TypeRecord &type = *p.fn->site->bound[--p.next];
		p.end -= type.width;
		Slot *at = p.fn->bound.data() + p.end;
		if (type.drop == drop_function) {
			release(*at);
		} else if (type.drop) {
			type.drop(type, at);
		}
	}
}

std::pair<const void *, uint32_t> entered(const Function &p_function) {
	if (p_function.site->known) {
		return { p_function.site->known, 0 };
	}
	return { p_function.same.image, p_function.same.entry };
}

bool same_function(Slot p_a, Slot p_b) {
	const Function &a = function_of(p_a), &b = function_of(p_b);
	return &a == &b || (a.site->kind != FunctionSite::CLOSURE && a.site->kind == b.site->kind && entered(a) == entered(b) && a.bound == b.bound);
}

uint64_t hash_function(Slot p_value) {
	const Function &f = function_of(p_value);
	if (f.site->kind == FunctionSite::CLOSURE) {
		return p_value;
	}
	const auto [at, number] = entered(f);
	uint64_t hash = uint64_t(uintptr_t(at)) + number;
	for (Slot slot : f.bound) {
		hash = (hash ^ slot) * 0x100000001b3; // FNV-1a's prime.
	}
	return hash;
}

Slot connection_target(Slot p_function) {
	while (function_of(p_function).site->binds) {
		p_function = function_of(p_function).bound.front();
	}
	return p_function;
}

const BindingRef *receiver_of(Slot p_function) {
	const Function &f = function_of(connection_target(p_function));
	return f.site->kind == FunctionSite::METHOD ? reinterpret_cast<const BindingRef *>(f.bound.data()) : nullptr;
}

bool takes_arguments(const Image &p_image, const std::vector<k::TyId> &p_inputs, size_t p_from) {
	const k::TyNode::Sum *all = nullptr;
	for (size_t i = p_from; i < p_inputs.size(); i++) {
		if (const auto *sum = p_image.program().types[p_inputs[i]].if_is<k::TyNode::Sum>(); sum && sum->role == k::SumRole::VALUE) {
			all = sum;
		}
	}
	if (!all) {
		return true;
	}
	if (p_inputs.size() != p_from + 1 || all->arms.size() < 2 || all->arms.back().second.size() + 1 < all->arms.size()) {
		return false;
	}
	const auto &longest = all->arms.back().second;
	size_t count = longest.size() + 1 - all->arms.size();
	return std::all_of(all->arms.begin(), all->arms.end(), [&](const auto &p_arm) {
		const auto &[tag, given] = p_arm;
		const size_t n = count++;
		return given.size() == n && p_image.str(tag) == "A" + std::to_string(n) && std::equal(given.begin(), given.end(), longest.begin(), [](const auto &a, const auto &b) { return a.second == b.second; });
	});
}

const TypeRecord *together(const TypeRecord &p_signature) {
	const TypeRecord *all = p_signature.args.size() == 2 ? p_signature.args.front() : nullptr;
	return all && all->kind == ValueKind::SUM && all->role == k::SumRole::VALUE && all->name.empty() ? all : nullptr;
}

void regroup(const TypeRecord &p_as, const TypeRecord &p_own, const Slot *p_args, Slot *r_args) {
	const TypeRecord *some = together(p_as), &all = *together(p_own);
	const size_t count = some ? some->case_of(p_args).parts.size() : p_as.args.size() - 1;
	const Case &to = all.cases[count - all.cases.front().parts.size()];
	all.mark(to, r_args);
	for (const Part &part : to.parts) {
		std::copy_n(p_args, part.width, r_args + part.offset);
		p_args += part.width;
	}
}

Outcome run_function(Thread &p_thread, Slot p_function, const Slot *p_args, const TypeRecord *p_as) {
	const Function &f = function_of(p_function);
	const std::shared_ptr<const Image> image = f.target.image->hold();
	const EntryInfo &entry = f.target.info();
	const uint32_t context = entry.param_widths.front();
	std::vector<Slot> args(p_args, p_args + context);
	if (f.site->self) {
		args.push_back(p_function);
	}
	args.insert(args.end(), f.bound.begin(), f.bound.end());
	const Slot *given = p_args + context;
	if (const TypeRecord *own = f.site->optional; own && p_as && p_as != own) {
		const size_t at = args.size();
		args.resize(at + together(*own)->width);
		regroup(*p_as, *own, given, args.data() + at);
		return run_sync(p_thread, *image, f.target.entry, args.data());
	}
	const size_t start = 1 + size_t(f.site->self) + f.site->bound.size();
	for (size_t i = start; i < entry.param_widths.size(); i++) {
		args.insert(args.end(), given, given + entry.param_widths[i]);
		given += entry.param_widths[i];
	}
	return run_sync(p_thread, *image, f.target.entry, args.data());
}

} // namespace petrichor::exec
