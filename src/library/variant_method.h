#pragma once

#include <godot_cpp/variant/callable.hpp>
#include <godot_cpp/variant/string.hpp>
#include <godot_cpp/variant/string_name.hpp>
#include <godot_cpp/variant/variant.hpp>

#include <cstdint>
#include <optional>
#include <vector>

namespace petrichor::library {

struct VariantEntry {
	godot::Variant target;
	godot::StringName method;
	godot::String text;
	uint32_t hashed = 0;
	int arg_count = 0;
	bool valid = false;
};

bool handed_active();
bool wraps_variant_method(godot::Variant::Type p_type, const godot::StringName &p_method);
godot::Callable make_variant_method(const godot::Variant &p_target, const VariantEntry &p_from);
std::optional<VariantEntry> own_variant_method(const godot::Callable &p_callable);
std::vector<VariantEntry> lookup_variant_methods(const godot::Callable &p_callable);

} // namespace petrichor::library
