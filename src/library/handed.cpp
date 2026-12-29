#include "library/handed.h"

#include "library/item.h"

#include <godot_cpp/classes/class_db_singleton.hpp>
#include <godot_cpp/classes/script.hpp>

#include <algorithm>

using namespace godot;

namespace petrichor::library {

namespace {

bool lists(const TypedArray<Dictionary> &p_members, const StringName &p_name) {
	for (const Dictionary member : p_members) {
		if (StringName(member["name"]) == p_name) {
			return true;
		}
	}
	return false;
}

bool has_class(const Dictionary &p_place) {
	return int64_t(p_place["type"]) == Variant::OBJECT;
}

bool is_name(const Variant &p_value) {
	return type_of(p_value) == Variant::STRING_NAME || type_of(p_value) == Variant::STRING;
}

} // namespace

bool sets_class(const Object *p_object, const StringName &p_property) {
	if (!p_object) {
		return false;
	}
	const Ref<Script> script = p_object->get_script();
	if (script.is_valid() && lists(script->get_script_property_list(), p_property)) {
		return false;
	}
	for (const Dictionary property : ClassDBSingleton::get_singleton()->class_get_property_list(p_object->get_class())) {
		if (StringName(property["name"]) == p_property) {
			return has_class(property);
		}
	}
	return false;
}

Array Handed::items(const Array &p_original) const {
	if (kept.empty()) {
		return p_original;
	}
	Array made;
	for (const Variant *a : at) {
		made.push_back(*a);
	}
	return made;
}

void Handed::add(const Variant &p_value) {
	const bool lost = is_gone(p_value);
	gone = gone || lost;
	at.push_back(lost ? &kept.emplace_back(gone_item(*payload(p_value))) : &p_value);
}

void Handed::add(const Array &p_items) {
	const bool frozen = p_items.is_read_only();
	for (int64_t i = 0; i < p_items.size(); i++) {
		const auto &item = *static_cast<const Variant *>(gdextension_interface::array_operator_index_const(&p_items, i));
		if (frozen && is_packed(type_of(item))) {
			at.push_back(&kept.emplace_back(frozen_copy(item)));
		} else {
			add(item);
		}
	}
}

bool Handed::may_forward(size_t p_first) const {
	return at.size() - p_first >= 2 && type_of(*at.back()) == Variant::ARRAY && is_name(*at[p_first]);
}

bool Handed::prepare(Object *p_object, const StringName &p_method, size_t p_first) {
	const size_t count = at.size() - p_first;
	const bool list = may_forward(p_first);
	if (!p_object || (!gone && !list)) {
		return true;
	}
	const bool nested = count == 2 && list && p_method == StringName("callv");
	const bool calls = p_method == StringName("call") || p_method == StringName("call_deferred") ||
			p_method == StringName("call_thread_safe") || p_method == StringName("call_deferred_thread_group");
	if (!gone && !nested && !calls) {
		return true;
	}
	if (const Ref<Script> script = p_object->get_script(); script.is_valid() && lists(script->get_script_method_list(), p_method)) {
		return true;
	}
	if (count && is_name(*at[p_first])) {
		const StringName member = *at[p_first];
		if (nested) {
			const Array items = *at.back();
			Handed inner(items);
			if (!inner.prepare(p_object, member)) {
				return false;
			}
			if (!inner.kept.empty()) {
				at.back() = &kept.emplace_back(inner.items(items));
			}
			return true;
		}
		if (calls) {
			return prepare(p_object, member, p_first + 1);
		}
		const String method = p_method;
		if (method == "set" || method == "set_deferred" || method == "set_thread_safe" || method == "set_deferred_thread_group") {
			return !sets_class(p_object, member);
		}
		if (method == "emit_signal") {
			Handed rest;
			std::for_each(at.begin() + p_first + 1, at.end(), [&](const Variant *a) { rest.add(*a); });
			return !reaches_class(Signal(p_object, member), rest);
		}
	}
	for (const Dictionary method : ClassDBSingleton::get_singleton()->class_get_method_list(p_object->get_class())) {
		if (StringName(method["name"]) != p_method) {
			continue;
		}
		const Array places = method["args"];
		for (size_t i = 0; i < count && int64_t(i) < places.size(); i++) {
			if (is_gone(*at[p_first + i]) && has_class(places[int64_t(i)])) {
				return false;
			}
		}
		break;
	}
	return true;
}

// The last argument to callv can be bound. Replace it only for this call
// (6b1d992 core/variant/callable_bind.cpp:103-150,243-257).
bool Handed::prepare(Callable &r_callable) {
	const int64_t bound = r_callable.get_bound_arguments_count();
	const int64_t taken = r_callable.get_unbound_arguments_count();
	if (!bound && !taken) {
		if (!gone && (r_callable.is_custom() || !may_forward())) {
			return true;
		}
		return prepare(r_callable.get_object(), r_callable.get_method());
	}
	const int64_t count = int64_t(at.size()) - taken;
	if (count < 0) {
		return true; // The engine reports too few arguments.
	}
	Handed all;
	for (int64_t i = 0; i < count; i++) {
		all.add(*at[size_t(i)]);
	}
	Array more = r_callable.get_bound_arguments();
	all.add(more);
	if (!all.gone && !all.may_forward()) {
		return true;
	}
	Object *object = r_callable.get_object();
	const StringName method = r_callable.get_method();
	const Variant *last = all.at.back();
	if (!all.prepare(object, method)) {
		return false;
	}
	if (last != all.at.back()) {
		if (!bound) {
			at[size_t(count - 1)] = &kept.emplace_back(*all.at.back());
		} else {
			more[bound - 1] = *all.at.back();
			r_callable = Callable(object, method).bindv(more);
			if (taken) {
				r_callable = r_callable.unbind(taken);
			}
		}
	}
	return true;
}

bool reaches_class(const Signal &p_signal, const Handed &p_args) {
	Object *source = p_args.gone ? p_signal.get_object() : nullptr;
	if (!source) {
		return false;
	}
	const Variant sender = source;
	for (const Dictionary connection : source->get_signal_connection_list(p_signal.get_name())) {
		Callable target = connection["callable"];
		Handed args;
		const int64_t before = int64_t(p_args.at.size()) - (target.is_custom() ? target.get_unbound_arguments_count() : 0);
		for (int64_t i = 0; i <= int64_t(p_args.at.size()); i++) {
			if (i == before && int64_t(connection["flags"]) & Object::CONNECT_APPEND_SOURCE_OBJECT) {
				args.add(sender);
			}
			if (i < int64_t(p_args.at.size())) {
				args.add(*p_args.at[size_t(i)]);
			}
		}
		if (!args.prepare(target)) {
			return true;
		}
	}
	return false;
}

} // namespace petrichor::library
