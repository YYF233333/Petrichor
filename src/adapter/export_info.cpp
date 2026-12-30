#include "adapter/export_info.h"

#include "adapter/engine.h"
#include "adapter/text.h"

#include <godot_cpp/classes/class_db_singleton.hpp>

using namespace godot;

namespace petrichor {

// Aliases too, in declaration order (Godot 6b1d992, modules/gdscript/gdscript_parser.cpp:4834-4855,4874-4956,4991-5002).
static String enum_choices(const ExportType &p_type) {
	PackedStringArray labels;
	for (const auto &[key, number] : p_type.cases) {
		labels.push_back(godot_string(key).capitalize().xml_escape() + ":" + String::num_int64(number));
	}
	return String(",").join(labels);
}

PropertyInfo ExportType::describe(const StringName &p_name, uint32_t p_usage, uint32_t p_hint, const std::optional<std::string> &p_text) const {
	if (kind() == Variant::NIL && !(p_usage & HEADING)) {
		p_usage |= PROPERTY_USAGE_NIL_IS_VARIANT;
	}
	// Else a resource file leaves out a null, and the default would come back (6b1d992, scene/resources/resource_format_text.cpp:1936).
	if (optional && tag.type == Variant::OBJECT) {
		p_usage |= PROPERTY_USAGE_STORE_IF_NULL;
	}
	PropertyInfo info(kind(), p_name, PROPERTY_HINT_NONE, "", p_usage);
	info.class_name = tag.class_name;
	info.hint = p_hint;
	if (p_text) {
		info.hint_string = godot_string(*p_text);
	} else if (!enumeration.empty()) {
		info.class_name = godot_string(enumeration).trim_prefix("script.");
		info.hint_string = enum_choices(*this);
	} else {
		PackedStringArray hints;
		for (const ExportType &item : items) {
			const String suffix = item.enumeration.empty() ? String(":") : "/" + String::num_int64(PROPERTY_HINT_ENUM) + ":" + enum_choices(item);
			hints.push_back(String::num_int64(item.tag.type) + suffix);
		}
		info.hint_string = String(";").join(hints);
	}
	return info;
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
