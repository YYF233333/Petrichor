#include "adapter/crossing.h"

#include "adapter/pet_script.h"
#include "adapter/runtime.h"
#include "library/hold.h"
#include "library/item.h"
#include "ops/ops.h"
#include "ops/prims.gen.h"

#include <godot_cpp/core/object.hpp>

#include <algorithm>
#include <array>
#include <string>

#if defined(__BYTE_ORDER__) && __BYTE_ORDER__ != __ORDER_LITTLE_ENDIAN__
#error a bool that ptrcall takes or gives is the first byte of its slot
#endif

using namespace godot;

namespace petrichor {

namespace {

using exec::Slot;
using exec::TypeRecord;
using exec::ValueKind;

Object *object_of(Slot p_id) {
	return p_id ? ObjectDB::get_instance(p_id) : nullptr;
}

Object *object_in(const Variant &p_value) {
	return library::type_of(p_value) == Variant::OBJECT ? object_of(*library::payload(p_value)) : nullptr;
}

bool give_int(const TypeRecord &, const Slot *p_slots, Variant &r_value) {
	r_value = int64_t(p_slots[0]);
	return true;
}

bool give_bool(const TypeRecord &, const Slot *p_slots, Variant &r_value) {
	r_value = p_slots[0] != 0;
	return true;
}

bool give_float(const TypeRecord &, const Slot *p_slots, Variant &r_value) {
	r_value = ops::float_of(p_slots[0]);
	return true;
}

bool give_object(const TypeRecord &, const Slot *p_slots, Variant &r_value) {
	// None is the empty value, and no object that is gone goes out (spec §6.1.1).
	Object *object = object_of(p_slots[0]);
	r_value = object ? Variant(object) : Variant();
	return object || !p_slots[0];
}

// The object goes out only while the binding holds (spec §6.1.1).
bool give_binding(const TypeRecord &, const Slot *p_slots, Variant &r_value) {
	const bool holds = !p_slots[0] || PetInstance::live(p_slots[1]);
	r_value = holds && p_slots[0] ? Variant(object_of(p_slots[0])) : Variant();
	return holds;
}

// An int, or a float that is one: JSON.parse reads every number as a float.
bool receive_int(const TypeRecord &, const Variant &p_value, Slot *r_slots) {
	if (p_value.get_type() == Variant::INT) {
		r_slots[0] = Slot(int64_t(p_value));
		return true;
	}
	if (p_value.get_type() != Variant::FLOAT) {
		return false;
	}
	const double value = p_value;
	if (!pet_float_fits_int(value)) {
		return false;
	}
	r_slots[0] = pet_int_of_float(value);
	return pet_eq_int_float(r_slots[0], value);
}

bool receive_bool(const TypeRecord &, const Variant &p_value, Slot *r_slots) {
	r_slots[0] = p_value.get_type() == Variant::BOOL && bool(p_value);
	return p_value.get_type() == Variant::BOOL;
}

bool receive_float(const TypeRecord &, const Variant &p_value, Slot *r_slots) {
	if (p_value.get_type() == Variant::INT) {
		r_slots[0] = ops::bits_of(pet_float_of_int(uint64_t(int64_t(p_value))));
		return true;
	}
	if (p_value.get_type() != Variant::FLOAT) {
		return false;
	}
	r_slots[0] = ops::bits_of(double(p_value));
	return true;
}

bool receive_object(const TypeRecord &p_type, const Variant &p_value, Slot *r_slots) {
	const Object *o = object_in(p_value);
	if (!o || !o->is_class(godot_string(p_type.name))) {
		return false;
	}
	r_slots[0] = uint64_t(o->get_instance_id());
	r_slots[1] = 0; // Read by no one (exec/widths.txt).
	return !p_type.holds || library::hold_object(r_slots[0]);
}

// A reference of a script's class or interface takes the binding the object has
// now, which must be of that one (spec §6.1.1): not of another that has its
// name in another project.
bool receive_binding(const TypeRecord &p_type, const Variant &p_value, Slot *r_slots) {
	const Object *o = object_in(p_value);
	const auto instance = o ? PetInstance::of(o->get_instance_id()) : nullptr;
	if (!instance || !instance->script->cls->derives(p_type)) {
		return false;
	}
	r_slots[0] = instance->id;
	r_slots[1] = instance->binding;
	return !p_type.holds || library::hold_object(r_slots[0]);
}

// A value with a form of the engine's own.
bool give_native(const TypeRecord &p_type, const Slot *p_slots, Variant &r_value) {
	r_value = library::to_item(p_type, p_slots);
	return true;
}

bool receive_native(const TypeRecord &p_type, const Variant &p_value, Slot *r_slots) {
	if (library::is_gone(p_value)) {
		return false;
	}
	Variant value = p_value;
	if (!library::receive(library::tag_of(p_type), value) || !library::take_item(p_type, value, r_slots)) {
		return false;
	}
	if ((p_type.kind != ValueKind::ARRAY && p_type.kind != ValueKind::DICTIONARY) || library::is_sound(p_type, r_slots)) {
		return true;
	}
	p_type.drop(p_type, r_slots);
	return false;
}

// T? of a type whose values are never the empty Variant, which is None (spec §6.1.1).
bool give_option(const TypeRecord &p_type, const Slot *p_slots, Variant &r_value) {
	const auto &parts = p_type.case_of(p_slots).parts;
	r_value = Variant();
	return parts.empty() || find_crossing(*parts[0].type)->give(*parts[0].type, p_slots, r_value);
}

bool receive_option(const TypeRecord &p_type, const Variant &p_value, Slot *r_slots) {
	const TypeRecord &inner = *p_type.args[0];
	// Null objects are also empty for C?, but a freed reference still has an id.
	const bool none = p_value.get_type() == Variant::NIL ||
			(library::maybe_object(p_type) && p_value.get_type() == Variant::OBJECT && !*library::payload(p_value));
	library::OptionOut{ p_type, r_slots }.set(!none);
	return none || find_crossing(inner)->receive(inner, p_value, r_slots);
}

const Crossing SCALARS[] = {
	{ ValueKind::INT, Variant::INT, "int", exec::width::INT, Crossing::IN_PLACE, give_int, receive_int },
	{ ValueKind::ENUM, Variant::INT, nullptr, exec::width::ENUM, Crossing::IN_PLACE, give_int, receive_native },
	{ ValueKind::BOOL, Variant::BOOL, "bool", exec::width::BOOL, Crossing::IN_PLACE, give_bool, receive_bool },
	{ ValueKind::FLOAT, Variant::FLOAT, "float", exec::width::FLOAT, Crossing::IN_PLACE, give_float, receive_float },
	{ ValueKind::OBJECT, Variant::OBJECT, nullptr, exec::width::OBJECT, Crossing::OBJECT, give_object, receive_object },
	{ ValueKind::BINDING, Variant::OBJECT, nullptr, exec::width::BINDING, Crossing::OBJECT, give_binding, receive_binding },
	{ ValueKind::ARRAY, Variant::ARRAY, nullptr, 1, Crossing::IN_PLACE, give_native, receive_native },
	{ ValueKind::DICTIONARY, Variant::DICTIONARY, nullptr, 1, Crossing::IN_PLACE, give_native, receive_native },
};

// By the type's number.
const std::array<Crossing, Variant::VARIANT_MAX> &engine_crossings() {
	static const std::array<Crossing, Variant::VARIANT_MAX> all = [] {
		std::array<Crossing, Variant::VARIANT_MAX> made{};
		for (const exec::width::EngineType &e : exec::width::ENGINE_TYPES) {
			const Variant::Type type = Variant::Type(e.number);
			made[e.number] = { ValueKind::ENGINE, type, e.name, e.slots, library::is_packed(type) ? Crossing::PACKED : Crossing::IN_PLACE, give_native, receive_native };
		}
		return made;
	}();
	return all;
}

const Crossing OPTIONAL_OBJECT = { ValueKind::SUM, Variant::OBJECT, nullptr, exec::width::OBJECT, Crossing::OBJECT, give_option, receive_option };
const Crossing OPTION = { ValueKind::SUM, Variant::NIL, nullptr, 0, Crossing::IN_PLACE, give_option, receive_option };

} // namespace

const Crossing *find_crossing(const TypeRecord &p_type) {
	if (p_type.kind == ValueKind::ENGINE) {
		return &engine_crossings()[p_type.engine];
	}
	if (library::maybe_object(p_type)) {
		return &OPTIONAL_OBJECT;
	}
	if (library::is_option(p_type)) {
		const TypeRecord &inner = *p_type.args[0];
		const bool can_be_nil = library::is_option(inner) || (inner.kind == ValueKind::ENGINE && inner.engine == Variant::NIL);
		return !can_be_nil && find_crossing(inner) ? &OPTION : nullptr;
	}
	std::string why;
	for (const Crossing &c : SCALARS) {
		if (c.kind == p_type.kind) {
			return library::is_native(p_type) && library::is_ready(p_type, why) ? &c : nullptr;
		}
	}
	return nullptr;
}

const Crossing *find_crossing(Variant::Type p_type) {
	for (const Crossing &c : SCALARS) {
		if (c.type == p_type && c.kind != ValueKind::ENUM && c.kind != ValueKind::ARRAY && c.kind != ValueKind::DICTIONARY) {
			return &c;
		}
	}
	return engine_crossings()[p_type].text ? &engine_crossings()[p_type] : nullptr;
}

} // namespace petrichor
