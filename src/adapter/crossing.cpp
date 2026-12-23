#include "adapter/crossing.h"

#include "adapter/pet_script.h"
#include "adapter/runtime.h"
#include "ops/ops.h"
#include "ops/prims.gen.h"

#include <godot_cpp/core/object.hpp>
#include <godot_cpp/variant/vector2.hpp>
#include <godot_cpp/variant/vector2i.hpp>

#include <cstring>

#if defined(__BYTE_ORDER__) && __BYTE_ORDER__ != __ORDER_LITTLE_ENDIAN__
#error a bool that ptrcall takes or gives is the first byte of its slot
#endif

using namespace godot;

namespace petrichor {

namespace {

using exec::Slot;
using exec::TypeRecord;
using exec::ValueKind;

static_assert(sizeof(Vector2) == exec::width::VECTOR2 * sizeof(Slot), "a Vector2 of two 32-bit floats");

Object *object_of(Slot p_id) {
	return p_id ? ObjectDB::get_instance(p_id) : nullptr;
}

Object *object_in(const Variant &p_value) {
	return p_value.get_type() == Variant::OBJECT ? static_cast<Object *>(p_value) : nullptr;
}

// The class of a reference: of T?, which has its slots, T.
const TypeRecord &class_of(const TypeRecord &p_type) {
	return p_type.cases.empty() ? p_type : *p_type.cases[1].parts[0].type;
}

bool give_int(const Slot *p_slots, Variant &r_value) {
	r_value = int64_t(p_slots[0]);
	return true;
}

bool give_bool(const Slot *p_slots, Variant &r_value) {
	r_value = p_slots[0] != 0;
	return true;
}

bool give_float(const Slot *p_slots, Variant &r_value) {
	r_value = ops::float_of(p_slots[0]);
	return true;
}

bool give_object(const Slot *p_slots, Variant &r_value) {
	r_value = object_of(p_slots[0]);
	return true;
}

// The object goes out only while the binding holds (spec §6.1.1).
bool give_binding(const Slot *p_slots, Variant &r_value) {
	const bool holds = !p_slots[0] || PetInstance::bound(p_slots[1]);
	r_value = holds ? Variant(object_of(p_slots[0])) : Variant();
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

// Of the declared class, which engine calls take as given.
bool receive_object(const TypeRecord &p_type, const Variant &p_value, Slot *r_slots) {
	const Object *o = object_in(p_value);
	if (!o || !o->is_class(godot_string(class_of(p_type).name))) {
		return false;
	}
	r_slots[0] = uint64_t(o->get_instance_id());
	r_slots[1] = 0; // Read by no one (exec/widths.txt).
	return true;
}

// A reference of a script's class takes the binding the object has now, which
// must be of that class (spec §6.1.1).
bool receive_binding(const TypeRecord &p_type, const Variant &p_value, Slot *r_slots) {
	const Object *o = object_in(p_value);
	const PetInstance *instance = o ? PetInstance::of(o->get_instance_id()) : nullptr;
	if (!instance || instance->script->cls != class_of(p_type).name) {
		return false;
	}
	r_slots[0] = instance->id;
	r_slots[1] = instance->binding;
	return true;
}

bool give_vector2(const Slot *p_slots, Variant &r_value) {
	Vector2 value;
	std::memcpy(&value, p_slots, sizeof(value));
	r_value = value;
	return true;
}

bool receive_vector2(const TypeRecord &, const Variant &p_value, Slot *r_slots) {
	if (p_value.get_type() != Variant::VECTOR2 && p_value.get_type() != Variant::VECTOR2I) {
		return false;
	}
	const Vector2 value = p_value.get_type() == Variant::VECTOR2 ? Vector2(p_value) : Vector2(Vector2i(p_value));
	std::memcpy(r_slots, &value, sizeof(value));
	return true;
}

// The row of an API type is the first of its Variant::Type.
const Crossing CROSSINGS[] = {
	{ ValueKind::INT, Variant::INT, "int", exec::width::INT, true, give_int, receive_int },
	{ ValueKind::BOOL, Variant::BOOL, "bool", exec::width::BOOL, true, give_bool, receive_bool },
	{ ValueKind::FLOAT, Variant::FLOAT, "float", exec::width::FLOAT, true, give_float, receive_float },
	{ ValueKind::OBJECT, Variant::OBJECT, nullptr, exec::width::OBJECT, false, give_object, receive_object },
	{ ValueKind::BINDING, Variant::OBJECT, nullptr, exec::width::BINDING, false, give_binding, receive_binding },
	{ ValueKind::ENGINE, Variant::VECTOR2, "Vector2", exec::width::VECTOR2, true, give_vector2, receive_vector2 },
};

} // namespace

const Crossing *find_crossing(const TypeRecord &p_type) {
	for (const Crossing &c : CROSSINGS) {
		if (c.kind == p_type.kind && (c.kind != ValueKind::ENGINE || c.type == p_type.engine)) {
			return &c;
		}
	}
	return nullptr;
}

const Crossing *find_crossing(Variant::Type p_type) {
	for (const Crossing &c : CROSSINGS) {
		if (c.type == p_type) {
			return &c;
		}
	}
	return nullptr;
}

} // namespace petrichor
