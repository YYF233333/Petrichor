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

Array Handed::items() const {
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
	for (int64_t i = 0; i < p_items.size(); i++) {
		add(*static_cast<const Variant *>(gdextension_interface::array_operator_index_const(&p_items, i)));
	}
}

bool reaches_class(Object *p_object, const StringName &p_method, const Handed &p_args) {
	const auto &args = p_args.at;
	const bool nested = args.size() == 2 && type_of(*args[1]) == Variant::ARRAY && p_method == StringName("callv");
	if (!p_object || (!p_args.gone && !nested)) {
		return false;
	}
	if (const Ref<Script> script = p_object->get_script(); script.is_valid() && lists(script->get_script_method_list(), p_method)) {
		return false;
	}
	if (!args.empty() && is_name(*args[0])) {
		const String method = p_method;
		const StringName member = *args[0];
		if (nested) {
			const Array items = *args[1];
			return reaches_class(p_object, member, Handed(items));
		}
		if (method == "set" || method == "set_deferred" || method == "set_thread_safe" || method == "set_deferred_thread_group") {
			return sets_class(p_object, member);
		}
		const bool calls = method == "call" || method == "call_deferred" || method == "call_thread_safe" || method == "call_deferred_thread_group";
		if (calls || method == "emit_signal") {
			Handed rest;
			std::for_each(args.begin() + 1, args.end(), [&](const Variant *a) { rest.add(*a); });
			return calls ? reaches_class(p_object, member, rest) : reaches_class(Signal(p_object, member), rest);
		}
	}
	for (const Dictionary method : ClassDBSingleton::get_singleton()->class_get_method_list(p_object->get_class())) {
		if (StringName(method["name"]) != p_method) {
			continue;
		}
		const Array places = method["args"];
		for (size_t i = 0; i < args.size() && int64_t(i) < places.size(); i++) {
			if (is_gone(*args[i]) && has_class(places[int64_t(i)])) {
				return true;
			}
		}
		return false;
	}
	return false;
}

// `unbind` takes away the last arguments of the call, and what is bound comes after the rest.
bool reaches_class(const Callable &p_callable, const Handed &p_args) {
	const int64_t bound = p_callable.is_custom() ? p_callable.get_bound_arguments_count() : 0;
	if (!p_args.gone && bound <= 0) {
		return false;
	}
	Handed all;
	const int64_t taken = p_callable.is_custom() ? p_callable.get_unbound_arguments_count() : 0;
	for (int64_t i = 0; i < int64_t(p_args.at.size()) - taken; i++) {
		all.add(*p_args.at[size_t(i)]);
	}
	const Array more = bound > 0 ? p_callable.get_bound_arguments() : Array();
	all.add(more);
	return reaches_class(p_callable.get_object(), p_callable.get_method(), all);
}

bool reaches_class(const Signal &p_signal, const Handed &p_args) {
	Object *source = p_args.gone ? p_signal.get_object() : nullptr;
	if (!source) {
		return false;
	}
	const Variant sender = source;
	for (const Dictionary connection : source->get_signal_connection_list(p_signal.get_name())) {
		const Callable target = connection["callable"];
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
		if (reaches_class(target, args)) {
			return true;
		}
	}
	return false;
}

} // namespace petrichor::library
