#pragma once

#include "ops/bindings.h"

#include <godot_cpp/variant/array.hpp>
#include <godot_cpp/variant/callable.hpp>
#include <godot_cpp/variant/signal.hpp>
#include <godot_cpp/variant/variant.hpp>

#include <cstdint>
#include <list>
#include <vector>

// Values on their way to the engine. A Variant that held an object from before `free()` still has
// the pointer, and a method of the engine with a parameter of a class follows it without asking for
// the object (6b1d992 core/variant/variant.cpp:2052, core/variant/variant_caster.h:57).

namespace petrichor::library {

using ops::Forward;
void init_handed();
void clear_handed();
Forward forwarding(const godot::StringName &p_method);

class Handed {
	struct Walk;
	std::list<godot::Variant> kept;
	void take(const godot::Variant &p_value);
	// Another value in place of one that the engine must not get for itself.
	void settle(size_t p_index, bool p_frozen);
	void replace(size_t p_index, const godot::Variant &p_value);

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
	bool prepare(godot::Object *p_object, const godot::StringName &p_method);
	// Without the check what is gone goes out as null, as where the engine calls for itself.
	bool prepare(godot::Callable &r_callable, bool p_check = true);
	bool prepare(const godot::Signal &p_signal);
	bool prepare(godot::Object *p_object, Forward p_forward);
	// For a Callable that the engine keeps: without the pointers of what is gone among its bound
	// arguments. True if that took a new Callable.
	static bool rebind(godot::Callable &r_callable);
};

// Whether the engine would take one that is gone for a parameter or a property that has a class
// (spec §6.3.2 point 1). A script tests what it gets by itself.
bool sets_class(const godot::Object *p_object, const godot::StringName &p_property);

void set_by_name(godot::Object *p_object, const godot::StringName &p_property, const godot::Variant &p_value);

} // namespace petrichor::library
