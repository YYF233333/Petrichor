#pragma once

#include "library/item.h"
#include "ops/ops.h"

#include <godot_cpp/core/property_info.hpp>
#include <godot_cpp/templates/hash_set.hpp>
#include <godot_cpp/variant/packed_string_array.hpp>

#include <vector>

namespace petrichor {

// Godot omits container tags in binary files and interns equal values of a
// scene without their tags (6b1d992 resource_format_binary.cpp:1826-1844,
// packed_scene.cpp:866-874). Use text so the list cannot itself share a
// stored array. Exported paths consist of identifiers and slashes.
inline constexpr const char *STORED_CONTAINERS = ":pet_containers";

struct ContainerTags {
	library::Tag key;
	library::Tag item;
	bool array;
};

using ContainerShape = std::vector<ContainerTags>;
godot::Array array_of(const library::Tag &p_item);
godot::Dictionary dictionary_of(const library::Tag &p_key, const library::Tag &p_value);
void restore_container(const ContainerShape &p_shape, godot::Variant &r_value);
godot::PropertyInfo storage_info();
void read_storage(const godot::Variant &p_value, godot::HashSet<godot::StringName> &r_names);

constexpr uint32_t HEADING = godot::PROPERTY_USAGE_CATEGORY | godot::PROPERTY_USAGE_GROUP | godot::PROPERTY_USAGE_SUBGROUP;

inline bool export_heading(uint32_t p_usage) {
	return (p_usage & HEADING) && !(p_usage & godot::PROPERTY_USAGE_SCRIPT_VARIABLE);
}

// The compiled row uses string indices, the editor row owns its strings.
template <typename Row, typename Text>
godot::PropertyInfo export_info(const Row &p_row, Text p_text, const godot::StringName &p_name, godot::Variant::Type p_kind, const godot::StringName &p_class, bool p_optional) {
	using namespace godot;
	const auto kind = p_row.kind ? Variant::Type(*p_row.kind) : p_kind;
	PropertyInfo info(kind, p_name, PROPERTY_HINT_NONE, "", p_row.usage);
	if (kind == Variant::NIL && !export_heading(p_row.usage)) {
		info.usage |= PROPERTY_USAGE_NIL_IS_VARIANT;
	}
	// Otherwise a resource omits null and the default comes back (6b1d992, scene/resources/resource_format_text.cpp:1936).
	if (p_optional && kind == Variant::OBJECT) {
		info.usage |= PROPERTY_USAGE_STORE_IF_NULL;
	}
	info.class_name = p_class.is_empty() ? StringName(p_text(p_row.class_name)) : p_class;
	info.hint = p_row.hint;
	if (!p_row.parts.empty()) {
		PackedStringArray parts;
		for (const auto &[start, cases] : p_row.parts) {
			PackedStringArray labels;
			for (const auto &[key, number] : cases) {
				labels.push_back(p_text(key).capitalize().xml_escape() + ":" + String::num_int64(number));
			}
			parts.push_back(p_text(start) + String(",").join(labels));
		}
		info.hint_string = String(";").join(parts);
	}
	if (!p_row.numbers.empty()) {
		PackedStringArray numbers;
		for (uint64_t bits : p_row.numbers) {
			numbers.push_back(Variant(ops::float_of(bits)).operator String());
		}
		info.hint_string += String(",").join(numbers);
	}
	if (p_row.text) {
		const String text = p_text(*p_row.text);
		if (!text.is_empty() && !p_row.numbers.empty()) {
			info.hint_string += ",";
		}
		info.hint_string += text;
	}
	return info;
}

godot::HashSet<godot::StringName> native_properties(const godot::StringName &p_class);
bool native_member(const godot::StringName &p_class, const godot::HashSet<godot::StringName> &p_properties, const godot::StringName &p_name);

} // namespace petrichor
