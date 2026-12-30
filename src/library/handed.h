#pragma once

#include "ops/bindings.h"

#include <gdextension_interface.h>
#include <godot_cpp/variant/array.hpp>
#include <godot_cpp/variant/callable.hpp>
#include <godot_cpp/variant/signal.hpp>
#include <godot_cpp/variant/variant.hpp>

#include <cstdint>
#include <list>
#include <string>
#include <vector>

// Values on their way to the engine. A Variant that held an object from before `free()` still has
// the old pointer, which native methods follow without asking ObjectDB (6b1d992
// core/variant/variant.cpp:2038,2052, core/variant/variant_caster.h:57).

namespace petrichor::library {

using ops::Forward;
void init_handed();
void clear_handed();
Forward forwarding(const godot::StringName &p_method);

// What comes of a call that runs before the program goes on, after nested calls have been prepared as well.
enum class Start {
	SEND, // The engine can have it.
	DONE, // It led to `set`, which has run, as only the script tells whether the engine gets the value.
	FREED, // The engine would follow a freed object.
	REFUSED, // It would free an object in use, or a RefCounted.
};

godot::Callable create_callable(const godot::Variant &p_value, const godot::StringName &p_method, GDExtensionPtrBuiltInMethod p_create);
godot::StringName callable_method(const godot::Callable &p_callable);
// Strips an old pointer from a top-level value crossing to the host (return value or read property).
void clean_handed(godot::Variant &r_value);

class Handed {
	struct Walk;
	std::list<godot::Variant> kept;
	void take(const godot::Variant &p_value, bool p_clean, bool p_frozen);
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
	// The value has to outlast this, unless it carries an old pointer: then its ObjectID goes on alone.
	void add(const godot::Variant &p_value);
	godot::Array items(const godot::Array &p_original) const;
	Start start(godot::Object *p_object, const godot::StringName &p_method);
	Start start(godot::Callable &r_callable);
	// For what runs later or by a signal. Nested calls are prepared as well. False if the engine
	// would follow a freed object.
	// Without the check what is gone goes out as null, as where the engine calls for itself.
	bool prepare(godot::Callable &r_callable, bool p_check = true);
	bool prepare(const godot::Signal &p_signal);
	bool prepare(godot::Object *p_object, Forward p_forward, bool p_deferred = false);
	bool prepare_variant(godot::Variant &r_target, const godot::StringName &p_method);
	// For a Callable that the engine keeps: without the old pointers among its bound arguments or
	// bound lists unless they go to a script method. True if that took a new Callable.
	static bool rebind(godot::Callable &r_callable);
};

// Whether the engine would take one that is gone for a parameter or a property that has a class
// (spec §6.3.2 point 1). A script tests what it gets by itself.
bool sets_class(const godot::Object *p_object, const godot::StringName &p_property);

// Whether `free` has to fail: the object is a RefCounted, or a call on it goes on (spec §6.2 point 3).
bool free_refused(uint64_t p_object);

// False if a freed object would go to a property that has a class, once the script has left it to the
// engine. A refused write is an error where the program has it only if `p_direct` (spec §6.3.2 point 1).
bool set_by_name(godot::Object *p_object, const godot::StringName &p_property, const godot::Variant &p_value, bool p_direct);
void report_freed(const std::string &p_where);

} // namespace petrichor::library
