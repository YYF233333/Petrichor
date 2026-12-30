#include "library/hold.h"

#include "library/native.h"
#include "library/value.h"

#include <godot_cpp/classes/ref_counted.hpp>
#include <godot_cpp/core/object.hpp>

#include <algorithm>
#include <cstddef>
#include <new>

using namespace godot;

// How a value of each type is held once more, and let go (value.copy,
// value.drop; spec §4.2.1, §4.2.2, §4.3.1).

namespace petrichor::library {

namespace {

using exec::ValueKind;

RefCounted *counted(uint64_t p_id) {
	return is_counted(p_id) ? Object::cast_to<RefCounted>(ObjectDB::get_instance(p_id)) : nullptr;
}

// A value of the engine's class T, by its own copy constructor and destructor.
template <class T>
bool copy_engine(const Type &, const Slot *p_from, Slot *r_to) {
	new (r_to) T(lent<T>(p_from));
	return true;
}

template <class T>
void drop_engine(const Type &, Slot *p_at) {
	lent<T>(p_at).~T();
}

} // namespace

bool hold_object(uint64_t p_id) {
	if (!is_counted(p_id)) {
		return true;
	}
	RefCounted *object = counted(p_id);
	return object && object->reference();
}

namespace {

thread_local const Dying *dying = nullptr;

} // namespace

Dying::Dying(uint64_t p_object) :
		object(p_object), outer(dying) {
	dying = this;
}

Dying::~Dying() {
	dying = outer;
}

void release_object(uint64_t p_id) {
	for (const Dying *d = dying; d; d = d->outer) {
		if (d->object == p_id) {
			return;
		}
	}
	if (RefCounted *object = counted(p_id); object && object->unreference()) {
		memdelete(object);
	}
}

namespace {

// A reference to an object, of a type whose objects may be RefCounted. What
// is not RefCounted has no hold to take or to let go (spec §4.2.2 point 1).
bool copy_object(const Type &p_type, const Slot *p_from, Slot *r_to) {
	std::copy_n(p_from, p_type.width, r_to);
	return hold_object(p_from[0]);
}

void drop_object(const Type &, Slot *p_at) {
	release_object(p_at[0]);
}

// The parts are held in their order and let go in the reverse (spec §4.3.1
// point 4).
bool copy_parts(const Type &p_type, const Slot *p_from, Slot *r_to) {
	std::copy_n(p_from, p_type.width, r_to);
	const auto &parts = p_type.case_of(p_from).parts;
	for (size_t i = 0; i < parts.size(); i++) {
		const auto &part = parts[i];
		if (part.type->copy && !part.type->copy(*part.type, p_from + part.offset, r_to + part.offset)) {
			while (i-- > 0) {
				if (parts[i].type->drop) {
					parts[i].type->drop(*parts[i].type, r_to + parts[i].offset);
				}
			}
			return false;
		}
	}
	return true;
}

void drop_parts(const Type &p_type, Slot *p_at) {
	const auto &parts = p_type.case_of(p_at).parts;
	for (size_t i = parts.size(); i-- > 0;) {
		if (parts[i].type->drop) {
			parts[i].type->drop(*parts[i].type, p_at + parts[i].offset);
		}
	}
}

// A packed array is a pointer to what a Variant shares with its copies
// (packed_at): such a Variant is made, and its count goes with the slot.
bool copy_packed(const Type &p_type, const Slot *p_from, Slot *r_to) {
	alignas(Variant) std::byte bytes[sizeof(Variant)];
	const Variant &held = *new (bytes) Variant(packed_view(Variant::Type(p_type.engine), p_from));
	*r_to = *payload(held);
	return true;
}

void drop_packed(const Type &p_type, Slot *p_at) {
	drop_packed_slot(Variant::Type(p_type.engine), p_at);
}

template <class T>
constexpr Holding ENGINE_HOLDING = { copy_engine<T>, drop_engine<T> };

} // namespace

Holding holding_of(const Type &p_type) {
	switch (p_type.kind) {
		case ValueKind::SIGNAL:
			return ENGINE_HOLDING<TypedSignal>;
		case ValueKind::ARRAY:
			return ENGINE_HOLDING<Array>;
		case ValueKind::DICTIONARY:
			return ENGINE_HOLDING<Dictionary>;
		case ValueKind::OBJECT:
		case ValueKind::BINDING:
			return { copy_object, drop_object };
		case ValueKind::TUPLE:
		case ValueKind::SUM:
			return p_type.body ? Holding{ exec::copy_node, exec::drop_node } : Holding{ copy_parts, drop_parts };
		case ValueKind::ENGINE:
			break;
		default:
			return {};
	}
	switch (Variant::Type(p_type.engine)) {
		case Variant::NIL:
			// The engine refuses a hold on an object that nobody holds any more
			// (core/variant/variant.cpp:1102-1119; 6b1d992), and this one does.
			return ENGINE_HOLDING<Variant>;
		case Variant::STRING:
			return ENGINE_HOLDING<String>;
		case Variant::STRING_NAME:
			return ENGINE_HOLDING<StringName>;
		case Variant::NODE_PATH:
			return ENGINE_HOLDING<NodePath>;
		case Variant::CALLABLE:
			return ENGINE_HOLDING<Callable>;
		case Variant::SIGNAL:
			return ENGINE_HOLDING<Signal>;
		case Variant::ARRAY:
			return ENGINE_HOLDING<Array>;
		case Variant::DICTIONARY:
			return ENGINE_HOLDING<Dictionary>;
		default:
			return is_packed(Variant::Type(p_type.engine)) ? Holding{ copy_packed, drop_packed } : Holding{};
	}
}

void Owned::release(const Type &p_type, Slot *p_at) {
	if (p_type.drop) {
		p_type.drop(p_type, p_at);
	}
}

} // namespace petrichor::library
