#include "adapter/pet_script.h"

#include "adapter/admit.h"
#include "adapter/build.h"
#include "adapter/exec_test.h"
#include "adapter/pet_language.h"
#include "adapter/runtime.h"
#include "library/hold.h"

#include <godot_cpp/classes/class_db_singleton.hpp>
#include <godot_cpp/classes/engine.hpp>
#include <godot_cpp/classes/file_access.hpp>
#include <godot_cpp/core/class_db.hpp>
#include <godot_cpp/core/error_macros.hpp>
#include <godot_cpp/godot.hpp>
#include <godot_cpp/variant/utility_functions.hpp>

#include <atomic>
#include <cstring>
#include <deque>
#include <iterator>
#include <mutex>
#include <unordered_map>
#include <utility>

using namespace godot;

namespace petrichor {

namespace {

using exec::Slot;

PetInstance *self(GDExtensionScriptInstanceDataPtr p_instance) {
	return static_cast<PetInstance *>(p_instance);
}

const StringName &as_name(GDExtensionConstStringNamePtr p_name) {
	return *reinterpret_cast<const StringName *>(p_name);
}

bool starts_with(const std::string &p_text, const std::string &p_prefix) {
	return p_text.rfind(p_prefix, 0) == 0;
}

void call(PetInstance *p_instance, uint32_t p_entry, const Variant **p_args, int p_count, Variant &r_return, GDExtensionCallError &r_error) {
	r_return = Runtime::get().call(*p_instance->script->image, p_entry, *p_instance, p_args, p_count, r_error);
}

GDExtensionScriptInstanceInfo3 instance_info() {
	GDExtensionScriptInstanceInfo3 info = {};
	// A member as a property. Written as a swap is: the new value is in the
	// cell before the old one goes (docs/engine-facts.md, E16); the kinds a
	// property takes carry no holding to release yet.
	info.set_func = [](GDExtensionScriptInstanceDataPtr p_instance, GDExtensionConstStringNamePtr p_name, GDExtensionConstVariantPtr p_value) -> GDExtensionBool {
		PetInstance *instance = self(p_instance);
		const Member *m = instance->script->member(as_name(p_name));
		if (!m) {
			return false;
		}
		const exec::Image &image = *instance->script->image;
		const Variant &given = *reinterpret_cast<const Variant *>(p_value);
		std::vector<Slot> value;
		if (!Runtime::to_slots(image, m->content, given, value)) {
			// Answered here, so that the engine looks no further; the writer goes on (spec §6.3.2).
			const String what = vformat("member %s: %s takes no %s %s", m->name, godot_string(image.type_text(m->content)), Variant::get_type_name(given.get_type()), given.stringify());
			Runtime::get().report(image, Runtime::fault("WriteRefused"), what.utf8().get_data());
			return true;
		}
		Slot *cell = instance->members.get() + m->offset;
		std::memcpy(cell, value.data(), sizeof(Slot) * m->width);
		cell[m->width] = 1;
		return true;
	};
	info.get_func = [](GDExtensionScriptInstanceDataPtr p_instance, GDExtensionConstStringNamePtr p_name, GDExtensionVariantPtr r_value) -> GDExtensionBool {
		PetInstance *instance = self(p_instance);
		const Member *m = instance->script->member(as_name(p_name));
		if (!m) {
			return false;
		}
		const Slot *cell = instance->members.get() + m->offset;
		if (!cell[m->width]) {
			Runtime::get().report(*instance->script->image, Runtime::fault("SlotEmpty"), "member " + std::string(String(m->name).utf8().get_data()));
		}
		Variant &value = *reinterpret_cast<Variant *>(r_value);
		value = Variant();
		if (cell[m->width] && !Runtime::to_variant(*instance->script->image, m->content, cell, value)) {
			Runtime::get().report(*instance->script->image, Runtime::fault(Runtime::gone(*instance->script->image, m->content)), "member " + std::string(String(m->name).utf8().get_data()));
		}
		return true;
	};
	// Editor builds ask for these after every other lookup by name has
	// failed, and read an uninitialized bool without them
	// (core/object/object.cpp:289-293, 364-368; ed1daf0).
	info.set_fallback_func = [](GDExtensionScriptInstanceDataPtr, GDExtensionConstStringNamePtr, GDExtensionConstVariantPtr) -> GDExtensionBool { return false; };
	info.get_fallback_func = [](GDExtensionScriptInstanceDataPtr, GDExtensionConstStringNamePtr, GDExtensionVariantPtr) -> GDExtensionBool { return false; };
	info.get_property_list_func = [](GDExtensionScriptInstanceDataPtr, uint32_t *r_count) -> const GDExtensionPropertyInfo * {
		*r_count = 0;
		return nullptr;
	};
	info.free_property_list_func = [](GDExtensionScriptInstanceDataPtr, const GDExtensionPropertyInfo *, uint32_t) {};
	info.get_owner_func = [](GDExtensionScriptInstanceDataPtr p_instance) -> GDExtensionObjectPtr { return self(p_instance)->owner->_owner; };
	info.get_method_list_func = [](GDExtensionScriptInstanceDataPtr, uint32_t *r_count) -> const GDExtensionMethodInfo * {
		*r_count = 0;
		return nullptr;
	};
	info.free_method_list_func = [](GDExtensionScriptInstanceDataPtr, const GDExtensionMethodInfo *, uint32_t) {};
	info.get_property_type_func = [](GDExtensionScriptInstanceDataPtr, GDExtensionConstStringNamePtr, GDExtensionBool *r_is_valid) -> GDExtensionVariantType {
		*r_is_valid = false;
		return GDEXTENSION_VARIANT_TYPE_NIL;
	};
	info.validate_property_func = [](GDExtensionScriptInstanceDataPtr, GDExtensionPropertyInfo *) -> GDExtensionBool { return false; };
	info.has_method_func = [](GDExtensionScriptInstanceDataPtr p_instance, GDExtensionConstStringNamePtr p_name) -> GDExtensionBool {
		return self(p_instance)->script->find(as_name(p_name)) >= 0;
	};
	info.get_method_argument_count_func = [](GDExtensionScriptInstanceDataPtr p_instance, GDExtensionConstStringNamePtr p_name, GDExtensionBool *r_is_valid) -> GDExtensionInt {
		const Variant count = self(p_instance)->script->_get_script_method_argument_count(as_name(p_name));
		*r_is_valid = count.get_type() == Variant::INT;
		return int64_t(count);
	};
	info.call_func = [](GDExtensionScriptInstanceDataPtr p_instance, GDExtensionConstStringNamePtr p_method, const GDExtensionConstVariantPtr *p_args, GDExtensionInt p_count, GDExtensionVariantPtr r_return, GDExtensionCallError *r_error) {
		const int32_t entry = self(p_instance)->script->find(as_name(p_method));
		if (entry < 0) {
			r_error->error = GDEXTENSION_CALL_ERROR_INVALID_METHOD;
			return;
		}
		call(self(p_instance), uint32_t(entry), reinterpret_cast<const Variant **>(const_cast<GDExtensionConstVariantPtr *>(p_args)), int(p_count), *reinterpret_cast<Variant *>(r_return), *r_error);
	};
	info.notification_func = [](GDExtensionScriptInstanceDataPtr p_instance, int32_t p_what, GDExtensionBool) {
		PetExecTest::mark_stack();
		static const StringName notification("_notification");
		const int32_t entry = self(p_instance)->script->find(notification);
		if (entry < 0) {
			return;
		}
		const Variant what = int64_t(p_what);
		const Variant *args[] = { &what };
		Variant result;
		GDExtensionCallError error;
		call(self(p_instance), uint32_t(entry), args, 1, result, error);
	};
	info.to_string_func = [](GDExtensionScriptInstanceDataPtr, GDExtensionBool *r_is_valid, GDExtensionStringPtr) { *r_is_valid = false; };
	// Without it the engine answers false, and a RefCounted owner is never
	// freed (docs/engine-facts.md, script_instance_create3).
	info.refcount_decremented_func = [](GDExtensionScriptInstanceDataPtr) -> GDExtensionBool { return true; };
	info.get_script_func = [](GDExtensionScriptInstanceDataPtr p_instance) -> GDExtensionObjectPtr { return self(p_instance)->script->_owner; };
	info.is_placeholder_func = [](GDExtensionScriptInstanceDataPtr) -> GDExtensionBool { return false; };
	info.get_language_func = [](GDExtensionScriptInstanceDataPtr) -> GDExtensionScriptLanguagePtr { return PetLanguage::get_singleton()->_owner; };
	// The binding ends: root(b) closes, whose tasks stop, then what the
	// members hold goes. Engine methods the tasks call on the
	// object reach it still: Object::_predelete deletes the script instance
	// before ~Object takes its id out of ObjectDB (core/object/object.cpp:150,
	// 2430; 6b1d992).
	info.free_func = [](GDExtensionScriptInstanceDataPtr p_instance) {
		PetInstance *instance = self(p_instance);
		PetInstance::unbind(instance->binding);
		Runtime::get().close_root(instance->binding);
		const exec::Image &image = *instance->script->image;
		for (const Member &m : instance->script->members) {
			Slot *cell = instance->members.get() + m.offset;
			if (const exec::TypeRecord &type = image.record(m.content); cell[m.width] && type.drop) {
				cell[m.width] = 0; // What the release runs finds it empty.
				type.drop(type, cell);
			}
		}
		memdelete(instance);
	};
	return info;
}

const GDExtensionScriptInstanceInfo3 INSTANCE_INFO = instance_info();

struct MemberSite {
	const exec::Image *image;
	uint32_t offset;
	uint32_t width;
};

std::mutex member_mutex;
std::deque<MemberSite> member_sites;

// The cells of the binding that a reference carries, in its second slot. Two
// scripts may declare classes of one name, so the binding must be of this
// image's script, whose members the site lays out.
Slot *cell_of(const MemberSite &p_site, const Slot *p_reference) {
	PetInstance *instance = PetInstance::bound(p_reference[1]);
	return instance && instance->script->image.get() == p_site.image ? instance->members.get() + p_site.offset : nullptr;
}

// The table of bindings, in chunks that never move, so that a handle is
// checked without a lock.
struct BindingEntry {
	std::atomic<uint32_t> generation{ 1 }; // 0 once it has come round, with no instance: the handle 0 finds none.
	PetInstance *instance = nullptr;
};
constexpr uint32_t CHUNK_BITS = 12;
constexpr uint32_t CHUNK_SIZE = 1u << CHUNK_BITS;
constexpr uint32_t CHUNK_COUNT = 1u << 14;
std::unique_ptr<BindingEntry[]> binding_chunks[CHUNK_COUNT];
std::mutex binding_mutex;
std::vector<uint32_t> free_bindings;
uint32_t bindings_made = 0;

BindingEntry *binding_entry(uint32_t p_index) {
	BindingEntry *chunk = (p_index >> CHUNK_BITS) < CHUNK_COUNT ? binding_chunks[p_index >> CHUNK_BITS].get() : nullptr;
	return chunk ? chunk + (p_index & (CHUNK_SIZE - 1)) : nullptr;
}

} // namespace

PetInstance *PetInstance::of(uint64_t p_object) {
	const GDExtensionObjectPtr o = p_object ? gdextension_interface::object_get_instance_from_id(p_object) : nullptr;
	PetInstance *instance = o ? static_cast<PetInstance *>(gdextension_interface::object_get_script_instance(o, PetLanguage::get_singleton()->_owner)) : nullptr;
	return instance && bound(instance->binding) == instance ? instance : nullptr;
}

PetInstance *PetInstance::bound(uint64_t p_binding) {
	const BindingEntry *e = binding_entry(uint32_t(p_binding));
	return e && e->generation.load(std::memory_order_acquire) == uint32_t(p_binding >> 32) ? e->instance : nullptr;
}

uint64_t PetInstance::bind(PetInstance *p_instance) {
	std::lock_guard<std::mutex> lock(binding_mutex);
	uint32_t index = 0;
	if (!free_bindings.empty()) {
		index = free_bindings.back();
		free_bindings.pop_back();
	} else if (bindings_made < CHUNK_SIZE * CHUNK_COUNT) {
		index = bindings_made++;
		if (!binding_chunks[index >> CHUNK_BITS]) {
			binding_chunks[index >> CHUNK_BITS].reset(new BindingEntry[CHUNK_SIZE]);
		}
	} else {
		return 0;
	}
	BindingEntry &e = *binding_entry(index);
	e.instance = p_instance;
	return uint64_t(e.generation.load(std::memory_order_relaxed)) << 32 | index;
}

void PetInstance::unbind(uint64_t p_binding) {
	std::lock_guard<std::mutex> lock(binding_mutex);
	BindingEntry &e = *binding_entry(uint32_t(p_binding));
	e.instance = nullptr;
	// An entry whose generation would come round again is not used again.
	if (e.generation.fetch_add(1, std::memory_order_release) + 1 != 0) {
		free_bindings.push_back(uint32_t(p_binding));
	}
}

std::string script_class(const exec::Image &p_image, std::string &r_error) {
	std::string found;
	for (const k::TypeDecl &d : p_image.program().type_decls) {
		const k::TypeDecl::Cls *c = d.if_is<k::TypeDecl::Cls>();
		if (c && starts_with(p_image.str(c->name), "script.")) {
			if (!found.empty()) {
				r_error = "it declares the classes " + found + " and " + p_image.str(c->name) + ", and a script is one";
				return std::string();
			}
			found = p_image.str(c->name);
		}
	}
	if (found.empty()) {
		r_error = "it declares no class script.<Name>";
	}
	return found;
}

uint32_t member_offset(const exec::Image &p_image, uint32_t p_storage) {
	uint32_t offset = 0;
	for (uint32_t i = 0; i < p_storage; i++) {
		const k::Storage &st = p_image.program().storages[i];
		if (starts_with(p_image.str(st.name), "member.")) {
			offset += p_image.width(st.content) + 1;
		}
	}
	return offset;
}

bool bind_member(const exec::Image &p_image, uint32_t p_storage, exec::StorageFns &r_fns, std::string &r_error) {
	const k::Storage &st = p_image.program().storages[p_storage];
	const std::string cls = script_class(p_image, r_error);
	if (cls.empty()) {
		return false;
	}
	const std::string name = p_image.str(st.name);
	k::TyId inner = exec::NO_TYPE;
	if (!starts_with(name, "member." + cls + ".") || name.find('.', 8 + cls.size()) != std::string::npos || st.access != k::Access::READ_WRITE || st.locators.size() != 1 || p_image.type_text(st.locators[0]) != cls || p_image.kind(st.locators[0], inner) != exec::ValueKind::BINDING || p_image.width(st.content) == exec::NO_FORM) {
		r_error = "a member is member." + cls + ".<name>(" + cls + "): T, writable, of a T with slots, and " + cls + " is bound";
		return false;
	}
	std::lock_guard<std::mutex> lock(member_mutex);
	member_sites.push_back({ &p_image, member_offset(p_image, p_storage), p_image.width(st.content) });
	r_fns.load = [](exec::Thread &, void *p_site, const Slot *p_key, Slot *r_out) {
		const MemberSite &site = *static_cast<const MemberSite *>(p_site);
		const Slot *cell = cell_of(site, p_key);
		cell ? std::memcpy(r_out, cell, sizeof(Slot) * (site.width + 1)) : std::memset(r_out, 0, sizeof(Slot) * (site.width + 1));
	};
	r_fns.read = r_fns.load;
	r_fns.swap = [](exec::Thread &, void *p_site, const Slot *p_key, const Slot *p_new, Slot *r_out) {
		const MemberSite &site = *static_cast<const MemberSite *>(p_site);
		Slot *cell = cell_of(site, p_key);
		if (!cell) {
			std::memset(r_out, 0, sizeof(Slot) * (site.width + 1));
			return;
		}
		std::memcpy(r_out, cell, sizeof(Slot) * (site.width + 1));
		if (p_new) {
			std::memcpy(cell, p_new, sizeof(Slot) * site.width);
			cell[site.width] = 1;
		} else {
			std::memset(cell, 0, sizeof(Slot) * (site.width + 1));
		}
	};
	r_fns.context = &member_sites.back();
	return true;
}

void PetScript::_bind_methods() {
	ClassDB::bind_vararg_method(METHOD_FLAGS_DEFAULT, "new", &PetScript::_new, MethodInfo(Variant::OBJECT, "new"));
}

bool PetScript::read(std::string &r_error) {
	cls = script_class(*image, r_error);
	if (cls.empty()) {
		return false;
	}
	const k::Program &p = image->program();
	for (const k::TypeDecl &d : p.type_decls) {
		const k::TypeDecl::Cls *c = d.if_is<k::TypeDecl::Cls>();
		if (c && image->str(c->name) == cls) {
			base = c->base ? StringName(godot_string(image->str(*c->base))) : StringName("RefCounted");
		}
	}
	if (!ClassDBSingleton::get_singleton()->class_exists(base)) {
		r_error = cls + " extends " + String(base).utf8().get_data() + ", which this Godot has no class of";
		return false;
	}
	// The host enters C.extends.m and C.class.new with sync(i), the owner and
	// the arguments (Runtime::call).
	const auto enterable = [&](uint32_t p_entry) {
		const exec::EntryInfo &info = image->entry(p_entry);
		const auto &params = p.entries[p_entry].blocks[0].params;
		bool sync = false;
		for (k::ExecCtx c : info.contract->ctxs) {
			sync = sync || c == k::ExecCtx::SYNC;
		}
		k::TyId inner;
		// The owner is an Unowned[C] where the class's values carry a holding (spec §8.2.2).
		const std::string owner = params.size() < 2 ? std::string() : image->type_text(params[1].second);
		if (!sync || (owner != cls && owner != "Unowned[" + cls + "]") || image->kind(params[0].second, inner) != exec::ValueKind::CTX) {
			r_error = info.name + " is no entry for the host: (Ctx, " + cls + " or an Unowned of it, ...) with the context sync";
			return false;
		}
		return true;
	};
	const std::string bridge = cls + ".extends.";
	for (uint32_t i = 0; i < p.entries.size(); i++) {
		const std::string &name = image->entry(i).name;
		const size_t dot = starts_with(name, bridge) ? name.find('.', bridge.size()) : std::string::npos;
		// C.extends.p.set of a property p with a setter: a write by the engine
		// would go past it into the slot.
		if (const std::string part = dot == std::string::npos ? "" : name.substr(dot + 1); part == "get" || part == "set") {
			r_error = "the engine can reach " + name.substr(bridge.size(), dot - bridge.size()) + " of " + cls + ", and this run time does not run its " + part + "ter yet";
			return false;
		}
		if (starts_with(name, bridge) && dot == std::string::npos) {
			if (!enterable(i)) {
				return false;
			}
			methods.insert(StringName(godot_string(name.substr(bridge.size()))), i);
		}
	}
	create = image->find_entry(cls + ".class.attach");
	if (const int32_t made = image->find_entry(cls + ".class.new"); create < 0 && made >= 0 && p.entries[uint32_t(made)].blocks[0].params.size() == 2) {
		create = made;
	}
	if (create >= 0 && !enterable(uint32_t(create))) {
		return false;
	}
	for (uint32_t i = 0; i < p.storages.size(); i++) {
		const std::string name = image->str(p.storages[i].name);
		if (starts_with(name, "member." + cls + ".")) {
			members.push_back({ StringName(godot_string(name.substr(8 + cls.size()))), p.storages[i].content, member_offset(*image, i), image->width(p.storages[i].content) });
		}
	}
	member_slots = member_offset(*image, uint32_t(p.storages.size()));
	return true;
}

Variant PetScript::_new(const Variant **p_args, GDExtensionInt p_count, GDExtensionCallError &r_error) {
	r_error.error = GDEXTENSION_CALL_OK;
	if (p_count != 0) {
		r_error.error = GDEXTENSION_CALL_ERROR_TOO_MANY_ARGUMENTS;
		r_error.expected = 0;
		return Variant();
	}
	Variant object = ClassDB::instantiate(base);
	Object *o = object;
	ERR_FAIL_NULL_V(o, Variant());
	o->set_script(this);
	return object;
}

int32_t PetScript::find(const StringName &p_method) const {
	const uint32_t *entry = methods.getptr(p_method);
	return entry ? int32_t(*entry) : -1;
}

const Member *PetScript::member(const StringName &p_name) const {
	for (const Member &m : members) {
		if (m.name == p_name) {
			return &m;
		}
	}
	return nullptr;
}

namespace {

std::mutex scripts_mutex;
// Of each image, one that a script had before it was loaded anew too, as its
// code may still run.
std::unordered_map<const exec::Image *, PetScript *> scripts;
// Set while `make` attaches the script to its new object.
thread_local bool making = false;

} // namespace

PetScript::~PetScript() {
	std::lock_guard<std::mutex> lock(scripts_mutex);
	for (auto it = scripts.begin(); it != scripts.end();) {
		it = it->second == this ? scripts.erase(it) : std::next(it);
	}
}

static Ref<PetScript> script_of(const exec::Image *p_image) {
	std::lock_guard<std::mutex> lock(scripts_mutex);
	const auto found = scripts.find(p_image);
	return found == scripts.end() ? Ref<PetScript>() : Ref<PetScript>(found->second);
}

String PetScript::source_path(const exec::Image *p_image) {
	const Ref<PetScript> script = script_of(p_image);
	const String path = script.is_valid() ? script->get_path() : String();
	// An artifact that is loaded by itself has its source's name.
	return path.ends_with(".petk") ? path.trim_suffix("k") : path;
}

const PetInstance *PetScript::make(const exec::Image *p_image) {
	const Ref<PetScript> script = script_of(p_image);
	// The Variant holds a RefCounted object as long as this function runs.
	const Variant made = script.is_valid() ? ClassDB::instantiate(script->base) : Variant();
	Object *o = made;
	if (!o) {
		return nullptr;
	}
	making = true;
	o->set_script(script);
	making = false;
	const PetInstance *instance = PetInstance::of(o->get_instance_id());
	if (instance) {
		library::hold_object(instance->id);
	}
	return instance;
}

// In the editor a script does not run, and its objects have placeholders, as with GDScript
// (modules/gdscript/gdscript.cpp:257-263; 6b1d992).
bool PetScript::_can_instantiate() const {
	return image != nullptr && !Engine::get_singleton()->is_editor_hint();
}

// The engine's own. An object has its script only through an instance
// (core/object/object.cpp:1049-1079; 6b1d992): without one the editor would lose
// the script and all that is stored for it, and save the scene or resource so.
void *PetScript::_placeholder_instance_create(Object *p_for_object) const {
	return gdextension_interface::placeholder_script_instance_create(PetLanguage::get_singleton()->_owner, _owner, p_for_object->_owner);
}

// The instance is the object's before C.class.attach runs, so that its members are
// there to write, as modules/gdscript/gdscript.cpp:168 does (6b1d992).
// Object::set_script stores the same pointer afterwards
// (core/object/object.cpp:1068).
void *PetScript::_instance_create(Object *p_for_object) const {
	// The program takes the object to be of the script's base, and Object::
	// set_script asks no such thing (core/object/object.cpp:1065-1068); as
	// GDScript does (modules/gdscript/gdscript.cpp:417-421; 6b1d992), an object
	// of another class gets no instance.
	if (!p_for_object->is_class(base)) {
		ERR_PRINT(vformat("%s extends %s, so it can't be assigned to an object of type %s.", godot_string(cls), base, p_for_object->get_class()));
		return nullptr;
	}
	PetInstance *instance = memnew(PetInstance);
	instance->owner = p_for_object;
	instance->id = p_for_object->get_instance_id();
	instance->script = Ref<PetScript>(this);
	instance->members.reset(new Slot[member_slots]());
	instance->binding = PetInstance::bind(instance);
	if (!instance->binding) {
		ERR_PRINT("No more script bindings can be made: the table of bindings is full.");
		memdelete(instance);
		return nullptr;
	}
	void *bound = gdextension_interface::script_instance_create3(&INSTANCE_INFO, instance);
	gdextension_interface::object_set_script_instance(p_for_object->_owner, bound);
	if (create >= 0 && !std::exchange(making, false)) {
		GDExtensionCallError error;
		Runtime::get().call(*image, uint32_t(create), *instance, nullptr, 0, error);
	}
	return bound;
}

bool PetScript::_instance_has(Object *p_object) const {
	return p_object && p_object->get_script() == Variant(this);
}

Variant PetScript::_get_script_method_argument_count(const StringName &p_method) const {
	const int32_t entry = find(p_method);
	return entry < 0 ? Variant() : Variant(int64_t(image->program().entries[uint32_t(entry)].blocks[0].params.size() - 2));
}

Dictionary PetScript::_get_method_info(const StringName &p_method) const {
	Dictionary info;
	if (find(p_method) >= 0) {
		info["name"] = p_method;
	}
	return info;
}

ScriptLanguage *PetScript::_get_language() const {
	return PetLanguage::get_singleton();
}

TypedArray<Dictionary> PetScript::_get_script_method_list() const {
	TypedArray<Dictionary> list;
	for (const KeyValue<StringName, uint32_t> &m : methods) {
		Dictionary method;
		method["name"] = m.key;
		list.push_back(method);
	}
	return list;
}

PackedStringArray PetLoader::_get_recognized_extensions() const {
	return PackedStringArray({ "pet", "petk" });
}

bool PetLoader::_handles_type(const StringName &p_type) const {
	return p_type == StringName("Script") || p_type == PetScript::get_class_static();
}

String PetLoader::_get_resource_type(const String &p_path) const {
	const String extension = p_path.get_extension().to_lower();
	return extension == "pet" || extension == "petk" ? String(PetScript::get_class_static()) : String();
}

bool PetScript::take_artifact(const uint8_t *p_data, size_t p_size, const String &p_origin, const std::vector<uint8_t> &p_lines) {
	exec::LoadError error;
	image = exec::load(p_data, p_size, Runtime::get(), true, error, p_lines);
	std::string why = error.detail;
	if (!image || !read(why)) {
		image = nullptr;
		UtilityFunctions::push_error(vformat("%s does not load: %s", p_origin, godot_string(why)));
		return false;
	}
	std::lock_guard<std::mutex> lock(scripts_mutex);
	scripts[image.get()] = this;
	return true;
}

Ref<PetScript> PetScript::of_artifact(const uint8_t *p_data, size_t p_size, const String &p_origin, const std::vector<uint8_t> &p_lines) {
	Ref<PetScript> script;
	script.instantiate();
	return script->take_artifact(p_data, p_size, p_origin, p_lines) ? script : Ref<PetScript>();
}

#ifdef TOOLS_ENABLED
void PetScript::set_source(const String &p_source, const String &p_path) {
	has_source = true;
	source = p_source;
	header = read_header(p_path, p_source);
	if (!image) {
		base = native_base(header);
	}
}

// With an error too: the editor asks this only to go on with a script, such as that of an
// autoload, and shows its errors elsewhere. It makes no instance without an image.
bool PetScript::_is_valid() const {
	return image || has_source;
}
bool PetScript::_inherits_script(const Ref<Script> &p_script) const {
	return p_script.ptr() == this || inherits_script(get_path(), p_script);
}
StringName PetScript::_get_global_name() const {
	return header.class_name;
}
bool PetScript::_has_source_code() const {
	return has_source;
}
String PetScript::_get_source_code() const {
	return source;
}
void PetScript::_set_source_code(const String &p_code) {
	set_source(p_code, get_path());
}
String PetScript::_get_class_icon_path() const {
	return header.icon_path;
}
bool PetScript::_is_tool() const {
	return header.is_tool;
}
bool PetScript::_is_abstract() const {
	return header.is_abstract;
}
#else
bool PetScript::_is_valid() const {
	return image != nullptr;
}
bool PetScript::_inherits_script(const Ref<Script> &p_script) const {
	return p_script.ptr() == this;
}
StringName PetScript::_get_global_name() const {
	return StringName();
}
bool PetScript::_has_source_code() const {
	return false;
}
String PetScript::_get_source_code() const {
	return String();
}
void PetScript::_set_source_code(const String &) {}
String PetScript::_get_class_icon_path() const {
	return String();
}
bool PetScript::_is_tool() const {
	return false;
}
bool PetScript::_is_abstract() const {
	return false;
}
#endif

Ref<PetScript> PetScript::of_core_e(const PackedByteArray &p_text, const String &p_origin) {
	std::vector<uint8_t> artifact;
	std::string why;
	if (!admit_core_e(p_text.ptr(), size_t(p_text.size()), artifact, why)) {
		UtilityFunctions::push_error(vformat("%s does not load: %s", p_origin, godot_string(why)));
		return Ref<PetScript>();
	}
	return of_artifact(artifact.data(), artifact.size(), p_origin);
}

// A .petk is an artifact. A .pet is the artifact that the editor makes of it
// in its own process as it loads it, or that a game finds where the editor
// wrote it (build.h).
Variant PetLoader::_load(const String &p_path, const String &p_original_path, bool p_use_sub_threads, int32_t p_cache_mode) const {
	String path = p_path;
	if (p_path.get_extension().to_lower() == "pet") {
#ifdef TOOLS_ENABLED
		if (Engine::get_singleton()->is_editor_hint()) {
			const String source = FileAccess::get_file_as_string(p_path);
			if (FileAccess::get_open_error() != OK) {
				return FileAccess::get_open_error();
			}
			// It loads with errors too, since whoever opens it wants to repair them. The
			// script editor shows them, and before the project runs PetBuild does.
			Ref<PetScript> script;
			script.instantiate();
			// Lean's checker needs no program here: in the editor a script does not run.
			for (const Built &built : lean_builds() ? std::vector<Built>() : build_scripts(p_path)) {
				if (built.errors.empty()) {
					script->take_artifact(built.artifact.data(), built.artifact.size(), p_original_path);
				}
			}
			script->set_source(source, p_original_path);
			return script;
		}
#endif
		path = artifact_path(p_path);
	}
	// A script that cannot run is a script without instances, as in GDScript
	// (modules/gdscript/gdscript_resource_format.cpp:42-60; 6b1d992). Without any, the scene
	// that names it would not load, with all that is in it.
	Ref<PetScript> cannot_run;
	cannot_run.instantiate();
	const PackedByteArray bytes = FileAccess::get_file_as_bytes(path);
	if (bytes.is_empty()) {
		UtilityFunctions::push_error(vformat("%s does not run: there is no %s, which the editor writes when it runs the project", p_original_path, path));
		return cannot_run;
	}
	const int64_t mark = sizeof(NO_PROGRAM) - 1;
	if (bytes.slice(0, mark).get_string_from_ascii() == String(NO_PROGRAM)) {
		UtilityFunctions::push_error(vformat("%s does not run: %s", p_original_path, bytes.slice(mark).get_string_from_utf8()));
		return cannot_run;
	}
	// The table of lines beside it (exec/lines.h).
	std::vector<uint8_t> lines;
	if (FileAccess::file_exists(path + ".lines")) {
		const PackedByteArray table = FileAccess::get_file_as_bytes(path + ".lines");
		lines.assign(table.ptr(), table.ptr() + table.size());
	}
	const Ref<PetScript> script = PetScript::of_artifact(bytes.ptr(), size_t(bytes.size()), p_original_path, lines);
	return script.is_valid() ? script : cannot_run;
}

#ifdef TOOLS_ENABLED
Error PetSaver::_save(const Ref<Resource> &p_resource, const String &p_path, uint32_t) {
	const Ref<PetScript> script = p_resource;
	ERR_FAIL_COND_V(script.is_null() || !script->has_source, ERR_INVALID_PARAMETER);
	const Ref<FileAccess> file = FileAccess::open(p_path, FileAccess::WRITE);
	if (file.is_null()) {
		return FileAccess::get_open_error();
	}
	return file->store_string(script->source) ? OK : ERR_CANT_CREATE;
}

bool PetSaver::_recognize(const Ref<Resource> &p_resource) const {
	const PetScript *script = Object::cast_to<PetScript>(p_resource.ptr());
	return script && script->has_source;
}

PackedStringArray PetSaver::_get_recognized_extensions(const Ref<Resource> &p_resource) const {
	return _recognize(p_resource) ? PackedStringArray({ "pet" }) : PackedStringArray();
}
#endif

} // namespace petrichor
