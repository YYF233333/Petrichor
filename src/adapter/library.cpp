#include "adapter/pet_script.h"
#include "adapter/runtime.h"
#include "adapter/text.h"
#include "library/bind.h"
#include "library/handed.h"
#include "library/item.h"

#include <godot_cpp/classes/class_db_singleton.hpp>
#include <godot_cpp/classes/packed_scene.hpp>
#include <godot_cpp/classes/scene_state.hpp>
#include <godot_cpp/templates/hash_set.hpp>

using namespace godot;

namespace petrichor::library {

namespace {

// The script's class that it is, in whichever file. Null for an interface, which has no
// script, and once nobody holds the program.
std::shared_ptr<const exec::Class> script_class(const Type &p_type) {
	return exec::class_of(Runtime::get().records(), p_type);
}

} // namespace

// The object takes the binding that it has now (spec §6.1.1).
bool lend_reference(const Type &p_class, uint64_t p_object, Slot *r_slots) {
	const auto instance = PetInstance::of(p_object);
	if (!instance || !instance->script->cls->derives(p_class)) {
		return false;
	}
	r_slots[0] = instance->id;
	r_slots[1] = instance->binding;
	return true;
}

bool binding_holds(uint64_t p_binding) {
	return PetInstance::live(p_binding);
}

bool pet_matches_tag(uint64_t p_object, const StringName &p_class, const Variant &p_script) {
	if (type_of(p_script) != Variant::OBJECT || !*payload(p_script)) {
		return false;
	}
	const auto instance = PetInstance::of(p_object);
	if (!instance || instance->script->get_instance_id() != *payload(p_script)) {
		return false;
	}
	static const StringName root("Object");
	return p_class.is_empty() || p_class == root || p_class == instance->script->base;
}

// An array of a script's objects is typed with their engine class and the
// script, as GDScript types one. Objects of an interface have no class in
// common but Object (spec §6.1.2 point 2).
Tag class_tag(const Type &p_class) {
	Tag tag;
	tag.type = Variant::OBJECT;
	if (p_class.iface) {
		tag.class_name = "Object";
		return tag;
	}
	if (p_class.kind == exec::ValueKind::BINDING) {
		const std::shared_ptr<const exec::Class> of = script_class(p_class);
		if (const Ref<PetScript> script = of ? PetScript::of_class(*of) : Ref<PetScript>(); script.is_valid()) {
			tag.class_name = script->base;
			tag.script = script;
			return tag;
		}
	}
	tag.class_name = godot_string(p_class.name);
	return tag;
}

bool knows_class(const Type &p_class) {
	const Type *inner = maybe_object(p_class);
	const Type &cls = inner ? *inner : p_class;
	return cls.kind != exec::ValueKind::BINDING || cls.iface || script_class(cls) != nullptr;
}

// A scene that inherits another has no type for its root, and sets its own properties after those of
// the other (scene/resources/packed_scene.cpp:300-309, 1136-1147; 6b1d992).
bool has_root(uint64_t p_scene, const Type &p_class) {
	Ref<PackedScene> scene(Object::cast_to<PackedScene>(ObjectDB::get_instance(p_scene)));
	std::optional<Variant> attached;
	StringName native;
	for (HashSet<uint64_t> seen; native.is_empty();) {
		const Ref<SceneState> state = scene.is_valid() ? scene->get_state() : Ref<SceneState>();
		if (state.is_null() || state->get_node_count() == 0 || seen.has(scene->get_instance_id())) {
			return false;
		}
		seen.insert(scene->get_instance_id());
		for (int32_t i = 0; !attached && i < state->get_node_property_count(0); i++) {
			if (state->get_node_property_name(0, i) == StringName("script")) {
				attached = state->get_node_property_value(0, i);
			}
		}
		native = state->get_node_type(0);
		scene = state->get_node_instance(0);
	}
	StringName base = godot_string(p_class.name);
	if (p_class.kind == exec::ValueKind::BINDING) {
		const PetScript *script = attached ? Object::cast_to<PetScript>(static_cast<Object *>(*attached)) : nullptr;
		if (!script || !script->_can_instantiate() || !script->cls->derives(p_class)) {
			return false;
		}
		base = script->base;
	}
	ClassDBSingleton &db = *ClassDBSingleton::get_singleton();
	return db.is_parent_class(native, base) && db.can_instantiate(native);
}

Slot fault_slot(FaultKind p_kind) {
	return Runtime::fault(FAULT_NAMES[size_t(p_kind)]);
}

Slot fault_slot(FaultKind p_kind, SiteRef p_item) {
	const Slot fault = fault_slot(p_kind);
	if (p_kind == FaultKind::BindingTerminated && p_item.value) {
		const exec::Place *place = exec::Place::from(p_item.value);
		return exec::this_thread().raise(fault, { place->image->hold(), place, {} });
	}
	return fault;
}

void report_freed(const std::string &p_where) {
	Runtime::get().report("ObjectFreed", p_where);
}

} // namespace petrichor::library
