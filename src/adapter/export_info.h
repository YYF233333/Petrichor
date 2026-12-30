#pragma once

#include "library/item.h"

#include <godot_cpp/core/property_info.hpp>
#include <godot_cpp/templates/hash_set.hpp>

#include <optional>
#include <string>
#include <vector>

namespace petrichor {

constexpr uint32_t HEADING = godot::PROPERTY_USAGE_CATEGORY | godot::PROPERTY_USAGE_GROUP | godot::PROPERTY_USAGE_SUBGROUP;

struct ExportType {
	library::Tag tag;
	bool optional = false;
	std::string enumeration;
	std::vector<std::pair<std::string, int64_t>> cases;
	std::vector<ExportType> items;

	godot::Variant::Type kind() const {
		return optional && tag.type != godot::Variant::OBJECT ? godot::Variant::NIL : godot::Variant::Type(tag.type);
	}
	godot::PropertyInfo describe(const godot::StringName &p_name, uint32_t p_usage, uint32_t p_hint, const std::optional<std::string> &p_text) const;
};

godot::HashSet<godot::StringName> native_properties(const godot::StringName &p_class);
bool native_member(const godot::StringName &p_class, const godot::HashSet<godot::StringName> &p_properties, const godot::StringName &p_name);

} // namespace petrichor
