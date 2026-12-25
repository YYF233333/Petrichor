#include "adapter/pet_script.h"
#include "adapter/runtime.h"
#include "adapter/text.h"
#include "library/bind.h"
#include "library/item.h"

// What src/library asks of the run time: of scripts and their bindings, and of
// a ProgramError.

using namespace godot;

namespace petrichor::library {

namespace {

// The class itself, of T? too.
const Type &class_of(const Type &p_type) {
	return p_type.cases.empty() ? p_type : *p_type.cases[1].parts[0].type;
}

// The script's class that it is, in whichever file. Null for an interface, which has no
// script, and once nobody holds the program.
std::shared_ptr<const exec::Class> script_class(const Type &p_type) {
	return exec::class_of(Runtime::get().records(), class_of(p_type));
}

} // namespace

// The object takes the binding that it has now (spec §6.1.1).
bool lend_reference(const Type &p_class, uint64_t p_object, Slot *r_slots) {
	const PetInstance *instance = PetInstance::of(p_object);
	if (!instance || !instance->script->cls->derives(class_of(p_class))) {
		return false;
	}
	r_slots[0] = instance->id;
	r_slots[1] = instance->binding;
	return true;
}

bool binding_holds(uint64_t p_binding) {
	return PetInstance::bound(p_binding) != nullptr;
}

// An array of a script's objects is typed with their engine class and the
// script, as GDScript types one.
Tag class_tag(const Type &p_class) {
	Tag tag;
	tag.type = Variant::OBJECT;
	const Type &cls = class_of(p_class);
	if (cls.kind == exec::ValueKind::BINDING) {
		const std::shared_ptr<const exec::Class> of = script_class(cls);
		if (const Ref<PetScript> script = of ? PetScript::of_class(*of) : Ref<PetScript>(); script.is_valid()) {
			tag.class_name = script->base;
			tag.script = script;
			return tag;
		}
	}
	tag.class_name = godot_string(cls.name);
	return tag;
}

bool knows_class(const Type &p_class) {
	return class_of(p_class).kind != exec::ValueKind::BINDING || script_class(p_class) != nullptr;
}

Slot fault_slot(FaultKind p_kind) {
	return Runtime::fault(FAULT_NAMES[size_t(p_kind)]);
}

} // namespace petrichor::library
