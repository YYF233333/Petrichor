#include "adapter/export_info.h"

#include "adapter/engine.h"

#include <godot_cpp/classes/class_db_singleton.hpp>

using namespace godot;

namespace petrichor {

Array array_of(const library::Tag &p_item) {
	Array array;
	if (p_item.type != Variant::NIL) {
		array.set_typed(uint32_t(p_item.type), p_item.class_name, p_item.script);
	}
	return array;
}

Dictionary dictionary_of(const library::Tag &p_key, const library::Tag &p_value) {
	Dictionary table;
	if (p_key.type != Variant::NIL || p_value.type != Variant::NIL) {
		table.set_typed(uint32_t(p_key.type), p_key.class_name, p_key.script, uint32_t(p_value.type), p_value.class_name, p_value.script);
	}
	return table;
}

PropertyInfo storage_info() {
	return PropertyInfo(Variant::STRING, STORED_CONTAINERS, PROPERTY_HINT_NONE, "", PROPERTY_USAGE_STORAGE | PROPERTY_USAGE_INTERNAL);
}

void read_storage(const Variant &p_value, HashSet<StringName> &r_names) {
	r_names.clear();
	if (p_value.get_type() == Variant::STRING) {
		for (const String &name : String(p_value).split(",", false)) {
			r_names.insert(name);
		}
	}
}

namespace {

bool fits(const library::Tag &p_tag, const Variant &p_value) {
	if (p_tag.type == Variant::OBJECT) {
		Variant item = p_value;
		return !library::is_gone(item) && library::receive(p_tag, item);
	}
	return p_tag.type == Variant::NIL || p_value.get_type() == p_tag.type;
}

// A container that has all of its tags stays the same one, as a copied resource shares it.
bool restore(const ContainerShape &p_shape, size_t p_at, Variant &r_value, bool &r_new) {
	const auto &[key, item, array] = p_shape[p_at];
	const bool nested = p_at + 1 < p_shape.size();
	bool changed = false;
	auto take = [&](Variant &v) { return fits(item, v) && (!nested || restore(p_shape, p_at + 1, v, changed)); };
	if (array && r_value.get_type() == Variant::ARRAY) {
		const Array source = r_value;
		Array made = array_of(item);
		const bool same = source.is_same_typed(made);
		if (same && !nested) {
			return true;
		}
		for (Variant v : source) {
			if (!take(v)) {
				return false;
			}
			made.push_back(v);
		}
		if (!same || changed) {
			r_value = made;
			r_new = true;
		}
		return true;
	}
	if (!array && r_value.get_type() == Variant::DICTIONARY) {
		const Dictionary source = r_value;
		Dictionary made = dictionary_of(key, item);
		const bool same = source.is_same_typed(made);
		if (same && !nested) {
			return true;
		}
		const library::Entries entries(source);
		for (int64_t i = 0; i < entries.size; ++i) {
			Variant value = entries.value(i);
			if (!fits(key, entries.key(i)) || !take(value)) {
				return false;
			}
			made.set(entries.key(i), value);
		}
		if (!same || changed) {
			r_value = made;
			r_new = true;
		}
		return true;
	}
	return false;
}

} // namespace

void restore_container(const ContainerShape &p_shape, Variant &r_value) {
	if (!p_shape.empty()) {
		bool changed = false;
		restore(p_shape, 0, r_value, changed);
	}
}

HashSet<StringName> native_properties(const StringName &p_class) {
	HashSet<StringName> names;
	for (const Variant &each : Array(ClassDBSingleton::get_singleton()->class_get_property_list(p_class))) {
		const Dictionary info = each;
		const int64_t usage = info.get("usage", 0);
		const bool list = int64_t(info.get("type", 0)) == Variant::NIL && usage & PROPERTY_USAGE_ARRAY;
		if (!list && !(usage & HEADING)) {
			names.insert(info["name"]);
		}
	}
	return names;
}

bool native_member(const StringName &p_class, const HashSet<StringName> &p_properties, const StringName &p_name) {
	// ClassDB's has_method asks for bound methods alone (6b1d992, core/object/class_db.cpp:1530-1537,1667-1698).
	ClassDBSingleton &db = *ClassDBSingleton::get_singleton();
	return p_properties.has(p_name) || db.class_has_method(p_class, p_name) || is_virtual(p_class, p_name) ||
			db.class_has_signal(p_class, p_name) || db.class_has_enum(p_class, p_name) || db.class_has_integer_constant(p_class, p_name);
}

} // namespace petrichor
