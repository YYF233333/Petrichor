#pragma once

#include <godot_cpp/variant/array.hpp>
#include <godot_cpp/variant/callable.hpp>
#include <godot_cpp/variant/signal.hpp>
#include <godot_cpp/variant/variant.hpp>

#include <list>
#include <vector>

// Values on their way to the engine. A Variant that held an object from before `free()` still has
// the pointer, and a method of the engine with a parameter of a class follows it without asking for
// the object (6b1d992 core/variant/variant.cpp:2052, core/variant/variant_caster.h:57).

namespace petrichor::library {

class Handed {
	std::list<godot::Variant> kept;
	bool may_forward(size_t p_first = 0) const;

public:
	std::vector<const godot::Variant *> at;
	bool gone = false; // Whether one of them is an object that is gone.

	Handed() = default;
	// The items of the array, which has to stay as it is.
	explicit Handed(const godot::Array &p_items) { add(p_items); }
	Handed(const Handed &) = delete;
	Handed &operator=(const Handed &) = delete;

	void add(const godot::Array &p_items);
	// The value has to outlast this, unless it is gone: then its ObjectID goes on alone.
	void add(const godot::Variant &p_value);
	godot::Array items(const godot::Array &p_original) const;
	// Prepare nested calls as well. False if the engine would follow a freed object.
	bool prepare(godot::Object *p_object, const godot::StringName &p_method, size_t p_first = 0);
	bool prepare(godot::Callable &r_callable);
};

// Whether the engine would take one that is gone for a parameter or a property that has a class
// (spec §6.3.2 point 1). A script tests what it gets by itself.
bool sets_class(const godot::Object *p_object, const godot::StringName &p_property);
bool reaches_class(const godot::Signal &p_signal, const Handed &p_args);

void set_by_name(godot::Object *p_object, const godot::StringName &p_property, const godot::Variant &p_value);

} // namespace petrichor::library
