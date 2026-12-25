#include "adapter/pet_script.h"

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

#include <algorithm>
#include <atomic>
#include <cstring>
#include <deque>
#include <iterator>
#include <map>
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

// Answered here, so that the engine looks no further; the writer goes on (spec §6.3.2).
void refuse_write(const exec::Image &p_image, const std::string &p_member, k::TyId p_type, const Variant &p_given) {
	const String what = vformat("member %s: %s takes no %s %s", godot_string(p_member), godot_string(p_image.type_text(p_type)), Variant::get_type_name(p_given.get_type()), p_given.stringify());
	Runtime::get().report(p_image, Runtime::fault("WriteRefused"), what.utf8().get_data());
}

GDExtensionScriptInstanceInfo3 instance_info() {
	GDExtensionScriptInstanceInfo3 info = {};
	// What an entry reports is answered too: the engine looks no further (spec §6.3.2).
	info.set_func = [](GDExtensionScriptInstanceDataPtr p_instance, GDExtensionConstStringNamePtr p_name, GDExtensionConstVariantPtr p_value) -> GDExtensionBool {
		PetInstance *instance = self(p_instance);
		const Variant &given = *reinterpret_cast<const Variant *>(p_value);
		if (const Property *property = instance->script->property(as_name(p_name))) {
			// The entry can take the script off the object.
			const std::shared_ptr<const exec::Image> image = instance->script->image;
			const uint32_t entry = property->set;
			const Variant *args[] = { &given };
			Variant result;
			GDExtensionCallError error;
			call(instance, entry, args, 1, result, error);
			if (error.error != GDEXTENSION_CALL_OK) {
				refuse_write(*image, utf8_of(String(as_name(p_name))), image->entry(entry).contract->inputs[2], given);
			}
			return true;
		}
		// Of a fixture. Written as a swap is: the new value is in the cell before
		// the old one goes (docs/engine-facts.md, E16); the kinds that a test
		// writes so carry no holding to release.
		const Member *m = instance->script->member(as_name(p_name));
		if (!m) {
			return false;
		}
		const exec::Image &image = *instance->script->image;
		std::vector<Slot> value;
		if (!Runtime::to_slots(image, m->content, given, value)) {
			refuse_write(image, m->name, m->content, given);
			return true;
		}
		Slot *cell = instance->members.get() + m->offset;
		std::memcpy(cell, value.data(), sizeof(Slot) * m->width);
		cell[m->width] = 1;
		return true;
	};
	info.get_func = [](GDExtensionScriptInstanceDataPtr p_instance, GDExtensionConstStringNamePtr p_name, GDExtensionVariantPtr r_value) -> GDExtensionBool {
		PetInstance *instance = self(p_instance);
		Variant &value = *reinterpret_cast<Variant *>(r_value);
		if (const Property *property = instance->script->property(as_name(p_name))) {
			GDExtensionCallError error;
			call(instance, property->get, nullptr, 0, value, error);
			return true;
		}
		const Member *m = instance->script->member(as_name(p_name));
		if (!m) {
			return false;
		}
		const Slot *cell = instance->members.get() + m->offset;
		if (!cell[m->width]) {
			Runtime::get().report(*instance->script->image, Runtime::fault("SlotEmpty"), "member " + m->name);
		}
		value = Variant();
		if (cell[m->width] && !Runtime::to_variant(*instance->script->image, m->content, cell, value)) {
			Runtime::get().report(*instance->script->image, Runtime::fault(Runtime::gone(*instance->script->image, m->content)), "member " + m->name);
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
	// Each class's own `_notification`, the base's first, or last where the engine
	// goes the other way (spec §6.3.2 第 3 点).
	info.notification_func = [](GDExtensionScriptInstanceDataPtr p_instance, int32_t p_what, GDExtensionBool p_reversed) {
		PetExecTest::mark_stack();
		// A copy: what runs can take the script off the object.
		std::vector<uint32_t> entries = self(p_instance)->script->notifications;
		if (entries.empty()) {
			return;
		}
		if (p_reversed) {
			std::reverse(entries.begin(), entries.end());
		}
		const uint64_t binding = self(p_instance)->binding;
		const Variant what = int64_t(p_what);
		const Variant *args[] = { &what };
		for (const uint32_t entry : entries) {
			PetInstance *instance = PetInstance::bound(binding);
			if (!instance) {
				return;
			}
			Variant result;
			GDExtensionCallError error;
			call(instance, entry, args, 1, result, error);
		}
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
		// The members of the class itself first, then those of its bases, each in
		// the order of the program.
		const exec::Image &image = *instance->script->image;
		for (const ScriptClass *cls = instance->script->cls; cls; cls = cls->base) {
			for (const Member &m : cls->members) {
				Slot *cell = instance->members.get() + m.offset;
				if (const exec::TypeRecord &type = image.record(m.content); cell[m.width] && type.drop) {
					cell[m.width] = 0; // What the release runs finds it empty.
					type.drop(type, cell);
				}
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

bool bind_member(const exec::Image &p_image, uint32_t p_storage, exec::StorageFns &r_fns, std::string &r_error) {
	const k::Storage &st = p_image.program().storages[p_storage];
	const std::string name = p_image.str(st.name), prefix = "member.";
	const size_t dot = name.rfind('.');
	const std::string cls = dot > prefix.size() ? name.substr(prefix.size(), dot - prefix.size()) : "";
	const ProgramClasses *classes = ProgramClasses::of(p_image, r_error);
	if (!classes) {
		return false;
	}
	const ScriptClass *of = classes->find(cls);
	if (!of) {
		r_error = "the members of " + cls + ", a class of another file, are not implemented yet";
		return false;
	}
	k::TyId inner = exec::NO_TYPE;
	const auto member = std::find_if(of->members.begin(), of->members.end(), [&](const Member &m) { return m.name == name.substr(dot + 1); });
	if (member == of->members.end() || st.access != k::Access::READ_WRITE || st.locators.size() != 1 || p_image.type_text(st.locators[0]) != cls || p_image.kind(st.locators[0], inner) != exec::ValueKind::BINDING || member->width == exec::NO_FORM) {
		r_error = "a member is member." + cls + ".<name>(" + cls + "): T, writable, of a T with slots, and " + cls + " is bound";
		return false;
	}
	std::lock_guard<std::mutex> lock(member_mutex);
	member_sites.push_back({ &p_image, member->offset, member->width });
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

bool PetScript::read(const ScriptClass &p_class, std::string &r_error) {
	cls = &p_class;
	base = StringName(godot_string(cls->engine));
	if (!ClassDBSingleton::get_singleton()->class_exists(base)) {
		r_error = cls->name + " extends " + cls->engine + ", which this Godot has no class of";
		return false;
	}
	parent = cls->base ? of_class(*image, *cls->base) : Ref<PetScript>();
	if (cls->base && parent.is_null()) {
		r_error = cls->name + " extends " + cls->base->name + ", which is no script";
		return false;
	}
	const k::Program &p = image->program();
	// The host enters C.extends.m and C.class.attach with sync(i), the owner and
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
		if (!sync || (owner != cls->name && owner != "Unowned[" + cls->name + "]") || image->kind(params[0].second, inner) != exec::ValueKind::CTX) {
			r_error = info.name + " is no entry for the host: (Ctx, " + cls->name + " or an Unowned of it, ...) with the context sync";
			return false;
		}
		return true;
	};
	if (parent.is_valid()) {
		methods = parent->methods;
		properties = parent->properties;
		notifications = parent->notifications;
	}
	const std::string bridge = cls->name + ".extends.";
	const int32_t own = image->find_entry(bridge + "_notification");
	if (own >= 0) {
		notifications.push_back(uint32_t(own));
	}
	struct Accessors {
		int32_t get = -1;
		int32_t set = -1;
	};
	std::map<std::string, Accessors> accessors;
	for (uint32_t i = 0; i < p.entries.size(); i++) {
		const std::string &name = image->entry(i).name;
		const size_t dot = starts_with(name, bridge) ? name.find('.', bridge.size()) : std::string::npos;
		if (const std::string part = dot == std::string::npos ? "" : name.substr(dot + 1); part == "get" || part == "set") {
			if (!enterable(i)) {
				return false;
			}
			Accessors &both = accessors[name.substr(bridge.size(), dot - bridge.size())];
			(part == "get" ? both.get : both.set) = int32_t(i);
			continue;
		}
		if (starts_with(name, bridge) && dot == std::string::npos) {
			if (!enterable(i)) {
				return false;
			}
			if (int32_t(i) == own) {
				continue; // It is not called by name (spec §6.3.1).
			}
			methods.insert(StringName(godot_string(name.substr(bridge.size()))), i);
		}
	}
	for (const auto &[name, both] : accessors) {
		// With one alone, the other direction would go past it into the slot.
		if (both.get < 0 || both.set < 0) {
			r_error = "the engine can reach " + name + " of " + cls->name + ", and this run time does not run its " + (both.get < 0 ? "setter" : "getter") + " yet";
			return false;
		}
		const k::Contract &get = *image->entry(uint32_t(both.get)).contract;
		const k::Contract &set = *image->entry(uint32_t(both.set)).contract;
		if (get.inputs.size() != 2 || get.outputs.size() != 1 || set.inputs.size() != 3 || !set.outputs.empty() || get.outputs[0] != set.inputs[2]) {
			r_error = "the property " + name + " of " + cls->name + " is no pair of get(Ctx, C) -> (T) and set(Ctx, C, T) -> ()";
			return false;
		}
		properties.insert(StringName(godot_string(name)), { uint32_t(both.get), uint32_t(both.set) });
	}
	attach = image->find_entry(cls->name + ".class.attach");
	return attach < 0 || enterable(uint32_t(attach));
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

const Property *PetScript::property(const StringName &p_name) const {
	return properties.getptr(p_name);
}

const Member *PetScript::member(const StringName &p_name) const {
	const Member *const *found = fixture_members.getptr(p_name);
	return found ? *found : nullptr;
}

namespace {

std::mutex scripts_mutex;
// Of each class of an image, one that a script had before it was loaded anew
// too, as its code may still run.
std::map<std::pair<const exec::Image *, std::string>, PetScript *> scripts;
// The program that was loaded last with the code of each class.
std::unordered_map<std::string, std::weak_ptr<const exec::Image>> homes;
// Set while `make` attaches the script to its new object.
thread_local bool making = false;

} // namespace

PetScript::~PetScript() {
	std::lock_guard<std::mutex> lock(scripts_mutex);
	for (auto it = scripts.begin(); it != scripts.end();) {
		it = it->second == this ? scripts.erase(it) : std::next(it);
	}
}

// The script of the class that is there, or null.
static Ref<PetScript> script_of(const exec::Image &p_image, const std::string &p_class) {
	std::lock_guard<std::mutex> lock(scripts_mutex);
	const auto found = scripts.find({ &p_image, p_class });
	return found == scripts.end() ? Ref<PetScript>() : Ref<PetScript>(found->second);
}

Ref<PetScript> PetScript::of_class(const exec::Image &p_image, const ScriptClass &p_class) {
	Ref<PetScript> script = script_of(p_image, p_class.name);
	if (script.is_valid()) {
		return script;
	}
	script.instantiate();
	script->image = p_image.shared_from_this();
	if (std::string why; !script->read(p_class, why)) {
		UtilityFunctions::push_error(godot_string(why));
		return Ref<PetScript>();
	}
	std::lock_guard<std::mutex> lock(scripts_mutex);
	scripts[{ &p_image, p_class.name }] = script.ptr();
	return script;
}

void PetScript::remember(const exec::Image &p_image, const ProgramClasses &p_classes) {
	std::lock_guard<std::mutex> lock(scripts_mutex);
	for (const auto &[name, cls] : p_classes.all()) {
		homes[name] = p_image.weak_from_this();
	}
}

bool PetScript::is_known(const std::string &p_class) {
	std::lock_guard<std::mutex> lock(scripts_mutex);
	const auto home = homes.find(p_class);
	return home != homes.end() && !home->second.expired();
}

Ref<PetScript> PetScript::named(const std::string &p_class) {
	std::shared_ptr<const exec::Image> home;
	{
		std::lock_guard<std::mutex> lock(scripts_mutex);
		const auto found = homes.find(p_class);
		home = found == homes.end() ? nullptr : found->second.lock();
	}
	std::string why;
	const ProgramClasses *classes = home ? ProgramClasses::of(*home, why) : nullptr;
	const ScriptClass *cls = classes ? classes->find(p_class) : nullptr;
	return cls ? of_class(*home, *cls) : Ref<PetScript>();
}

String PetScript::source_path(const exec::Image *p_image) {
	std::string why;
	const ProgramClasses *classes = ProgramClasses::of(*p_image, why);
	const Ref<PetScript> script = classes ? script_of(*p_image, classes->file().name) : Ref<PetScript>();
	const String path = script.is_valid() ? script->get_path() : String();
	// An artifact that is loaded by itself has its source's name.
	return path.ends_with(".petk") ? path.trim_suffix("k") : path;
}

const PetInstance *PetScript::make(const exec::Image &p_image, const ScriptClass &p_class) {
	const Ref<PetScript> script = of_class(p_image, p_class);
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
		ERR_PRINT(vformat("%s extends %s, so it can't be assigned to an object of type %s.", godot_string(cls->name), base, p_for_object->get_class()));
		return nullptr;
	}
	PetInstance *instance = memnew(PetInstance);
	instance->owner = p_for_object;
	instance->id = p_for_object->get_instance_id();
	instance->script = Ref<PetScript>(this);
	instance->members.reset(new Slot[cls->slots]());
	instance->binding = PetInstance::bind(instance);
	if (!instance->binding) {
		ERR_PRINT("No more script bindings can be made: the table of bindings is full.");
		memdelete(instance);
		return nullptr;
	}
	void *bound = gdextension_interface::script_instance_create3(&INSTANCE_INFO, instance);
	gdextension_interface::object_set_script_instance(p_for_object->_owner, bound);
	if (attach >= 0 && !std::exchange(making, false)) {
		GDExtensionCallError error;
		Runtime::get().call(*image, uint32_t(attach), *instance, nullptr, 0, error);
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

Ref<PetScript> PetScript::of_artifact(const uint8_t *p_data, size_t p_size, const String &p_origin, const std::vector<uint8_t> &p_lines, bool p_fixture) {
	Ref<PetScript> script;
	script.instantiate();
	exec::LoadError error;
	script->image = exec::load(p_data, p_size, Runtime::get(), true, error, p_lines);
	std::string why = error.detail;
	const ProgramClasses *classes = script->image ? ProgramClasses::of(*script->image, why) : nullptr;
	if (!classes || !script->read(classes->file(), why)) {
		UtilityFunctions::push_error(vformat("%s does not load: %s", p_origin, godot_string(why)));
		return Ref<PetScript>();
	}
	for (const ScriptClass *at = p_fixture ? script->cls : nullptr; at; at = at->base) {
		for (const Member &m : at->members) {
			const StringName name(godot_string(m.name));
			if (!script->fixture_members.has(name)) {
				script->fixture_members.insert(name, &m);
			}
		}
	}
	std::lock_guard<std::mutex> lock(scripts_mutex);
	scripts[{ script->image.get(), script->cls->name }] = script.ptr();
	return script;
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
	return p_script.ptr() == this || (parent.is_valid() && parent->_inherits_script(p_script)) || inherits_script(get_path(), p_script);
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
	return p_script.ptr() == this || (parent.is_valid() && parent->_inherits_script(p_script));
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

// The editor opens the source of a .pet. A game loads its artifact (build.h).
Variant PetLoader::_load(const String &p_path, const String &p_original_path, bool p_use_sub_threads, int32_t p_cache_mode) const {
	String path = p_path;
	if (p_path.get_extension().to_lower() == "pet") {
#ifdef TOOLS_ENABLED
		if (Engine::get_singleton()->is_editor_hint()) {
			const String source = FileAccess::get_file_as_string(p_path);
			if (FileAccess::get_open_error() != OK) {
				return FileAccess::get_open_error();
			}
			Ref<PetScript> script;
			script.instantiate();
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
	if (!FileAccess::file_exists(p_path)) {
		// What an earlier build wrote for it can still be there.
		UtilityFunctions::push_error(vformat("%s does not run: the file is not there", p_original_path));
		return cannot_run;
	}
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
