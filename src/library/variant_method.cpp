#include "library/variant_method.h"

#include "library/handed.h"
#include "library/item.h"

#include <godot_cpp/variant/callable_custom.hpp>

#include <algorithm>
#include <atomic>
#include <memory>
#include <mutex>
#include <unordered_map>
#include <utility>

using namespace godot;

namespace petrichor::library {

namespace {

class VariantMethod;

struct VariantGroup {
	std::vector<VariantMethod *> members;
};

struct VariantTable {
	std::mutex mutex;
	std::unordered_map<uint32_t, std::vector<std::unique_ptr<VariantGroup>>> by_hash;
	std::atomic<size_t> count{ 0 };
};

VariantTable &variant_table() {
	static VariantTable table;
	return table;
}

bool same_wrapped_target(const Variant &p_a, const Variant &p_b) {
	const Variant::Type t = type_of(p_a);
	if (t != type_of(p_b)) {
		return false;
	}
	if (t == Variant::ARRAY) {
		return *payload(p_a) == *payload(p_b);
	}
	if (t == Variant::SIGNAL) {
		return *static_cast<const Signal *>(inside(p_a)) == *static_cast<const Signal *>(inside(p_b));
	}
	if (t == Variant::CALLABLE) {
		const auto &ca = *static_cast<const Callable *>(inside(p_a)), &cb = *static_cast<const Callable *>(inside(p_b));
		return !ca.is_custom() && !cb.is_custom() && ca == cb;
	}
	return false;
}

class VariantMethod final : public CallableCustom {
	Variant target;
	StringName method;
	uint32_t hashed;
	String text;
	int arg_count;
	bool valid;
	VariantGroup *group = nullptr;
	size_t slot = 0;

	static bool equal(const CallableCustom *p_a, const CallableCustom *p_b) {
		return static_cast<const VariantMethod *>(p_a)->hashed == static_cast<const VariantMethod *>(p_b)->hashed;
	}
	static bool less(const CallableCustom *p_a, const CallableCustom *p_b) {
		return static_cast<const VariantMethod *>(p_a)->hashed < static_cast<const VariantMethod *>(p_b)->hashed;
	}
	void link() {
		auto &t = variant_table();
		const std::lock_guard<std::mutex> lock(t.mutex);
		auto &groups = t.by_hash[hashed];
		for (auto &g : groups) {
			const VariantMethod *rep = g->members.front();
			if (rep->method == method && same_wrapped_target(rep->target, target)) {
				group = g.get();
				break;
			}
		}
		if (!group) {
			groups.push_back(std::make_unique<VariantGroup>());
			group = groups.back().get();
		}
		slot = group->members.size();
		group->members.push_back(this);
		t.count.fetch_add(1, std::memory_order_relaxed);
	}

public:
	VariantMethod(const Variant &p_target, const StringName &p_method, const Callable &p_engine) :
			target(p_target), method(p_method), hashed(p_engine.hash()), text(Variant(p_engine).stringify()), arg_count(int(p_engine.get_argument_count())), valid(p_engine.is_valid()) {
		link();
	}
	VariantMethod(const Variant &p_target, const VariantEntry &p_from) :
			target(p_target), method(p_from.method), hashed(p_from.hashed), text(p_from.text), arg_count(p_from.arg_count), valid(p_from.valid) {
		link();
	}
	~VariantMethod() override {
		auto &t = variant_table();
		const std::lock_guard<std::mutex> lock(t.mutex);
		auto &m = group->members;
		VariantMethod *back = m.back();
		m[slot] = back;
		back->slot = slot;
		m.pop_back();
		if (m.empty()) {
			if (const auto it = t.by_hash.find(hashed); it != t.by_hash.end()) {
				auto &groups = it->second;
				groups.erase(std::remove_if(groups.begin(), groups.end(), [&](const auto &g) { return g.get() == group; }), groups.end());
				if (groups.empty()) {
					t.by_hash.erase(it);
				}
			}
		}
		t.count.fetch_sub(1, std::memory_order_relaxed);
	}

	VariantEntry entry() const { return { target, method, text, hashed, arg_count, valid }; }
	uint32_t hash() const override { return hashed; }
	String get_as_text() const override { return text; }
	CompareEqualFunc get_compare_equal_func() const override { return &VariantMethod::equal; }
	CompareLessFunc get_compare_less_func() const override { return &VariantMethod::less; }
	ObjectID get_object() const override { return ObjectID(); }
	bool is_valid() const override { return valid; }
	int get_argument_count(bool &r_is_valid) const override {
		r_is_valid = valid;
		return arg_count;
	}
	void call(const Variant **p_args, int p_count, Variant &r_return, GDExtensionCallError &r_error) const override {
		if (!handed_active()) {
			r_error = { GDEXTENSION_CALL_ERROR_INSTANCE_IS_NULL, 0, 0 };
			return;
		}
		Variant copy = target, out;
		const StringName name = method;
		const String label = text;
		Handed args;
		for (int i = 0; i < p_count; i++) {
			args.add(*p_args[i]);
		}
		if (!args.prepare_variant(copy, name)) {
			report_freed(label.utf8().get_data());
			r_return = Variant();
			r_error = { GDEXTENSION_CALL_OK, 0, 0 };
			return;
		}
		copy.callp(name, const_cast<const Variant **>(args.at.data()), int(args.at.size()), out, r_error);
		r_return = std::move(out);
	}
};

} // namespace

Callable make_variant_method(const Variant &p_target, const VariantEntry &p_from) {
	return Callable(memnew(VariantMethod(p_target, p_from)));
}

std::optional<VariantEntry> own_variant_method(const Callable &p_callable) {
	if (const auto *own = dynamic_cast<const VariantMethod *>(p_callable.get_custom())) {
		return own->entry();
	}
	return std::nullopt;
}

std::vector<VariantEntry> lookup_variant_methods(const Callable &p_callable) {
	if (const auto own = own_variant_method(p_callable)) {
		return { *own };
	}
	auto &t = variant_table();
	if (p_callable.get_object_id() || t.count.load(std::memory_order_relaxed) == 0) {
		return {};
	}
	std::vector<VariantEntry> found;
	{
		const std::lock_guard<std::mutex> lock(t.mutex);
		if (const auto it = t.by_hash.find(p_callable.hash()); it != t.by_hash.end()) {
			found.reserve(it->second.size());
			for (const auto &g : it->second) {
				found.push_back(g->members.front()->entry());
			}
		}
	}
	if (!found.empty()) {
		const String shown = Variant(p_callable).stringify();
		found.erase(std::remove_if(found.begin(), found.end(), [&](const VariantEntry &e) { return e.text != shown; }), found.end());
	}
	return found;
}

Callable create_callable(const Variant &p_value, const StringName &p_method, GDExtensionPtrBuiltInMethod p_create) {
	Callable engine_made;
	const void *args[] = { &p_value, &p_method };
	p_create(nullptr, args, &engine_made, 2);
	return wraps_variant_method(type_of(p_value), p_method) ? Callable(memnew(VariantMethod(p_value, p_method, engine_made))) : engine_made;
}

StringName callable_method(const Callable &p_callable) {
	if (!p_callable.is_custom()) {
		return StringName();
	}
	const auto found = lookup_variant_methods(p_callable);
	return found.empty() ? StringName() : found.front().method;
}

} // namespace petrichor::library
