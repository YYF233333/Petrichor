#include "exec/function.h"

#include "exec/domain.h"

#include <utility>

namespace petrichor::exec {

Slot make_function(const FunctionSite &p_site, const Slot *p_bound) {
	Function *f = new Function;
	f->image = p_site.image->hold();
	f->site = &p_site;
	f->target = p_site.slot ? dispatched(*p_site.image, p_site.slot, { p_bound[0], p_bound[1] }) : p_site.target;
	if (p_site.slot && f->target && f->target.image->group != f->image->group) {
		f->implementation = f->target.image->hold();
	}
	size_t width = 0;
	for (const TypeRecord *type : p_site.bound) {
		width += type->width;
	}
	f->bound.assign(p_bound, p_bound + width);
	if (p_site.host) {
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
	if (p_function.site->host) {
		return { p_function.site->host, 0 };
	}
	return { p_function.target.image, p_function.target.entry };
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

const BindingRef *receiver_of(Slot p_function) {
	const Function *f = &function_of(p_function);
	while (f->site->binds) {
		f = &function_of(f->bound.front());
	}
	return f->site->kind == FunctionSite::METHOD ? reinterpret_cast<const BindingRef *>(f->bound.data()) : nullptr;
}

Outcome run_function(Thread &p_thread, Slot p_function, const Slot *p_args) {
	const Function &f = function_of(p_function);
	const std::shared_ptr<const Image> image = f.target.image->hold();
	const EntryInfo &entry = f.target.info();
	const uint32_t context = entry.param_widths.front();
	std::vector<Slot> args(p_args, p_args + context);
	args.insert(args.end(), f.bound.begin(), f.bound.end());
	const Slot *given = p_args + context;
	for (size_t i = 1 + f.site->bound.size(); i < entry.param_widths.size(); i++) {
		args.insert(args.end(), given, given + entry.param_widths[i]);
		given += entry.param_widths[i];
	}
	return run_sync(p_thread, *image, f.target.entry, args.data());
}

} // namespace petrichor::exec
