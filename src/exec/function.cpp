#include "exec/function.h"

#include "exec/domain.h"
#include "exec/sigma.h"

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

bool copy_seg(const TypeRecord &, const Slot *p_from, Slot *r_to) {
	const Seg *src = seg_of(*p_from);
	if (!src) {
		*r_to = 0;
		return true;
	}
	const TypeRecord &elem = *src->elem;
	const uint32_t w = elem.width;
	auto *dst = new Seg{ &elem, src->count, std::vector<Slot>(src->count * w), src->sites };
	for (size_t i = 0; i < src->count; i++) {
		const Slot *at = src->slots.data() + i * w;
		Slot *out = dst->slots.data() + i * w;
		if (elem.copy) {
			if (!elem.copy(elem, at, out)) {
				if (elem.drop) {
					while (i-- > 0) {
						elem.drop(elem, dst->slots.data() + i * w);
					}
				}
				delete dst;
				return false;
			}
		} else {
			std::copy_n(at, w, out);
		}
	}
	*r_to = Slot(uintptr_t(dst));
	return true;
}

void drop_seg(const TypeRecord &, Slot *p_value) {
	Seg *seg = seg_of(*p_value);
	if (!seg) {
		return;
	}
	*p_value = 0;
	if (seg->elem->drop) {
		const uint32_t w = seg->elem->width;
		for (size_t i = seg->count; i-- > 0;) {
			seg->elem->drop(*seg->elem, seg->slots.data() + i * w);
		}
	}
	delete seg;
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
	if (p_inputs.size() != p_from + 1 || all->arms.empty()) {
		return false;
	}
	const auto &longest = all->arms.back().second;
	const auto is_seg = [&](k::TyId t) {
		const auto *n = p_image.program().types[t].if_is<k::TyNode::Named>();
		return n && p_image.str(n->name) == "Seg" && n->args.size() == 1;
	};
	const bool has_rest = !longest.empty() && is_seg(longest.back().second);
	const size_t fixed = has_rest ? longest.size() - 1 : longest.size();
	if ((!has_rest && all->arms.size() < 2) || fixed + 1 < all->arms.size()) {
		return false;
	}
	size_t count = fixed + 1 - all->arms.size();
	for (size_t i = 0; i < all->arms.size(); i++) {
		const auto &[tag, given] = all->arms[i];
		const size_t n = count++;
		const bool last = i + 1 == all->arms.size();
		const size_t want = n + (last && has_rest ? 1 : 0);
		if (given.size() != want || p_image.str(tag) != "A" + std::to_string(n) ||
				!std::equal(given.begin(), given.begin() + n, longest.begin(), [](const auto &a, const auto &b) { return a.second == b.second; })) {
			return false;
		}
	}
	return true;
}

const TypeRecord *together(const TypeRecord &p_signature) {
	const TypeRecord *all = p_signature.args.size() == 2 ? p_signature.args.front() : nullptr;
	return all && all->kind == ValueKind::SUM && all->role == k::SumRole::VALUE && all->name.empty() ? all : nullptr;
}

const TypeRecord *rest_of(const TypeRecord &p_args) {
	if (p_args.cases.empty() || p_args.cases.back().parts.empty()) {
		return nullptr;
	}
	const TypeRecord *last = p_args.cases.back().parts.back().type;
	return last && last->kind == ValueKind::SEG && !last->args.empty() ? last->args.front() : nullptr;
}

Signature::Signature(const TypeRecord &p_type) :
		params(p_type.args.begin(), p_type.args.end() - 1), least(params.size()), rest(nullptr), result(p_type.args.back()) {
	if (const TypeRecord *all = together(p_type)) {
		const std::vector<Part> &parts = all->cases.back().parts;
		rest = rest_of(*all);
		params.clear();
		for (size_t i = 0; i < parts.size() - size_t(rest != nullptr); i++) {
			params.push_back(parts[i].type);
		}
		least = params.size() + 1 - all->cases.size();
	}
}

namespace {

struct Upcast {
	const TypeRecords &records;
	const EngineFacts &engine;

	bool allows(const TypeRecord *p_from, const TypeRecord *p_to) const {
		if (!p_from || !p_to) {
			return false;
		}
		if (p_from == p_to) {
			return true;
		}
		if (p_from->kind == ValueKind::FUNC && p_to->kind == ValueKind::FUNC) {
			return replaces(Signature(*p_from), Signature(*p_to));
		}
		if (p_from->kind == ValueKind::BINDING) {
			if (p_from->iface) {
				if (!p_to->iface) {
					return p_to->name == "Object";
				}
				const auto bases = records.interface_bases.find(p_from);
				return bases != records.interface_bases.end() && std::find(bases->second.begin(), bases->second.end(), p_to) != bases->second.end();
			}
			const auto cls = p_from->declared.lock();
			if (p_to->kind == ValueKind::BINDING) {
				return cls && cls->derives(*p_to);
			}
			return cls && p_to->kind == ValueKind::OBJECT && p_to->args.empty() && engine.derives(cls->engine, p_to->name);
		}
		if (p_from->kind == ValueKind::OBJECT && p_to->kind == ValueKind::OBJECT && p_to->args.empty()) {
			return engine.derives(p_from->name, p_to->name);
		}
		const auto &name = p_from->name;
		if (name != p_to->name || (name != "Option" && name != "Result" && name != "Task" && name != "Settled" && name != "PackedScene")) {
			return false;
		}
		return std::equal(p_from->args.begin(), p_from->args.end(), p_to->args.begin(), p_to->args.end(),
				[&](const TypeRecord *a, const TypeRecord *b) { return allows(a, b); });
	}

	bool replaces(const Signature &f, const Signature &g) const {
		if (f.least > g.least || (!f.rest && (g.rest || f.params.size() < g.params.size()))) {
			return false;
		}
		const size_t fixed = g.rest ? std::max(f.params.size(), g.params.size()) : g.params.size();
		for (size_t i = 0; i < fixed; i++) {
			if (!allows(i < g.params.size() ? g.params[i] : g.rest, i < f.params.size() ? f.params[i] : f.rest)) {
				return false;
			}
		}
		return (!g.rest || allows(g.rest, f.rest)) && allows(f.result, g.result);
	}
};

} // namespace

bool substitutes(TypeRecords &p_records, const EngineFacts &p_engine, const TypeRecord &p_given, const TypeRecord &p_wanted) {
	if (&p_given == &p_wanted) {
		return true;
	}
	const std::lock_guard<std::mutex> lock(p_records.mutex);
	const auto [it, added] = p_records.substitutions.try_emplace(std::make_pair(&p_given, &p_wanted));
	if (added) {
		it->second = Upcast{ p_records, p_engine }.allows(&p_given, &p_wanted);
	}
	return it->second;
}

void regroup(const TypeRecord &p_as, const TypeRecord &p_own, const Slot *p_args, Slot *r_args) {
	const TypeRecord *some = together(p_as), &all = *together(p_own);
	const Case *from = some ? &some->case_of(p_args) : nullptr;
	const bool from_has_seg = from && from == &some->cases.back() && rest_of(*some) != nullptr;
	const size_t from_fixed = from ? from->parts.size() - size_t(from_has_seg) : p_as.args.size() - 1;
	Seg *in_seg = from_has_seg ? seg_of(p_args[from->parts.back().offset]) : nullptr;
	const size_t seg_count = in_seg ? in_seg->count : 0;
	const size_t total = from_fixed + seg_count;

	const TypeRecord *own_rest = rest_of(all);
	const size_t own_fixed = all.cases.back().parts.size() - size_t(own_rest != nullptr);
	const size_t own_least = own_fixed + 1 - all.cases.size();
	const bool to_has_seg = own_rest != nullptr && total >= own_fixed;
	const Case &to = to_has_seg ? all.cases.back() : all.cases[total - own_least];
	all.mark(to, r_args);

	std::vector<const Slot *> fixed_src(from_fixed);
	if (from) {
		for (size_t i = 0; i < from_fixed; i++) {
			fixed_src[i] = p_args + from->parts[i].offset;
		}
	} else {
		const Slot *at = p_args;
		for (size_t i = 0; i < from_fixed; i++) {
			fixed_src[i] = at;
			at += p_as.args[i]->width;
		}
	}
	const auto source_of = [&](size_t i) -> const Slot * {
		return i < from_fixed ? fixed_src[i] : in_seg->slots.data() + (i - from_fixed) * in_seg->elem->width;
	};

	const size_t n_fixed = std::min(total, own_fixed);
	for (size_t i = 0; i < n_fixed; i++) {
		const Part &part = to.parts[i];
		std::copy_n(source_of(i), part.width, r_args + part.offset);
	}
	if (to_has_seg) {
		const size_t rem = total - own_fixed;
		Slot &out_slot = r_args[to.parts.back().offset];
		if (rem == 0) {
			out_slot = 0;
		} else if (own_fixed == from_fixed && in_seg && in_seg->elem == own_rest) {
			out_slot = Slot(uintptr_t(in_seg));
			in_seg = nullptr;
		} else {
			const uint32_t w = own_rest->width;
			auto *out_seg = new Seg{ own_rest, rem, std::vector<Slot>(rem * w) };
			if (in_seg && !in_seg->sites.empty()) {
				out_seg->sites.resize(rem);
			}
			for (size_t k = 0; k < rem; k++) {
				std::copy_n(source_of(own_fixed + k), w, out_seg->slots.data() + k * w);
				if (!out_seg->sites.empty() && own_fixed + k >= from_fixed) {
					out_seg->sites[k] = in_seg->sites[own_fixed + k - from_fixed];
				}
			}
			out_slot = Slot(uintptr_t(out_seg));
		}
	}
	delete in_seg;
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
