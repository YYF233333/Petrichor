#include "adapter/pet_script.h"

#include "adapter/build.h"
#include "adapter/crossing.h"
#include "adapter/exec_test.h"
#include "adapter/pet_language.h"
#include "adapter/runtime.h"
#include "exec/print.h"
#include "library/hold.h"

#include <godot_cpp/classes/class_db_singleton.hpp>
#include <godot_cpp/classes/engine.hpp>
#include <godot_cpp/classes/file_access.hpp>
#include <godot_cpp/core/class_db.hpp>
#include <godot_cpp/core/error_macros.hpp>
#include <godot_cpp/godot.hpp>
#include <godot_cpp/variant/callable_custom.hpp>
#include <godot_cpp/variant/utility_functions.hpp>

#include <algorithm>
#include <atomic>
#include <cstring>
#include <deque>
#include <iterator>
#include <map>
#include <mutex>
#include <tuple>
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

// The place of the declaration that an entry for the host stands for, which the front end
// gives to the steps of the entry (lean/Front/Build/Emit.lean). NO_SITE where it has none.
uint32_t declared_at(const exec::Image &p_image, uint32_t p_entry) {
	for (const k::Block &block : p_image.program().entries[p_entry].blocks) {
		const k::Edge::Ask *ask = block.edge.if_is<k::Edge::Ask>();
		const k::Loc::Code *at = ask ? ask->loc.if_is<k::Loc::Code>() : nullptr;
		if (!at || at->role) {
			continue;
		}
		const auto site = std::find(p_image.sites.begin(), p_image.sites.end(), exec::print_loc(p_image.artifact(), ask->loc));
		if (site != p_image.sites.end()) {
			return uint32_t(site - p_image.sites.begin());
		}
	}
	return exec::NO_SITE;
}

// Answered here, so that the engine looks no further; the writer goes on (spec §6.3.2).
void refuse_write(const exec::Image &p_image, const std::string &p_member, k::TyId p_type, const Variant &p_given, uint32_t p_site) {
	// The kinds before OBJECT hold no object. The text of one is what its `_to_string` gives
	// (core/variant/variant.cpp:1740-1747, core/object/object.cpp:1029-1046; 6b1d992), and an
	// error calls no code of the program to show a value (spec §4.1.3 第 1 点).
	const Variant::Type held = p_given.get_type();
	const String shown = held < Variant::OBJECT ? String(" ") + p_given.stringify() : String();
	const String what = vformat("member %s: %s takes no %s%s", godot_string(p_member), godot_string(p_image.type_text(p_type)), Variant::get_type_name(held), shown);
	Runtime::get().refuse(p_image, "WriteRefused", p_site, utf8_of(what));
}

// A method that was read by its name (spec §6.3.2 第 1 点): it enters what the name was
// published for, on the script instance that it was read from. The handle finds none once
// that instance has ended, so another script on the object is never called instead. It
// keeps neither the object nor the instance.
class MethodCallable : public CallableCustom {
	uint64_t object;
	uint64_t binding;
	uint32_t entry;
	StringName name;

	std::tuple<uint64_t, uint32_t> key() const { return { binding, entry }; }

public:
	MethodCallable(const PetInstance &p_instance, const StringName &p_name, uint32_t p_entry) :
			object(p_instance.id), binding(p_instance.binding), entry(p_entry), name(p_name) {}

	static bool equal(const CallableCustom *p_a, const CallableCustom *p_b) {
		return static_cast<const MethodCallable *>(p_a)->key() == static_cast<const MethodCallable *>(p_b)->key();
	}
	static bool less(const CallableCustom *p_a, const CallableCustom *p_b) {
		return static_cast<const MethodCallable *>(p_a)->key() < static_cast<const MethodCallable *>(p_b)->key();
	}

	uint32_t hash() const override { return uint32_t(binding ^ (binding >> 32)) * 31 + entry; }
	String get_as_text() const override { return vformat("<Petrichor method %s>", name); }
	CompareEqualFunc get_compare_equal_func() const override { return &MethodCallable::equal; }
	CompareLessFunc get_compare_less_func() const override { return &MethodCallable::less; }
	bool is_valid() const override { return PetInstance::bound(binding) != nullptr; }
	ObjectID get_object() const override { return ObjectID(object); }
	int get_argument_count(bool &r_is_valid) const override {
		const PetInstance *instance = PetInstance::bound(binding);
		r_is_valid = instance != nullptr;
		return instance ? int(instance->script->image->program().entries[entry].blocks[0].params.size() - 2) : 0;
	}
	void call(const Variant **p_args, int p_count, Variant &r_return, GDExtensionCallError &r_error) const override {
		PetInstance *instance = PetInstance::bound(binding);
		if (!instance) {
			r_error = { GDEXTENSION_CALL_ERROR_INSTANCE_IS_NULL, 0, 0 };
			r_return = Variant();
			return;
		}
		::petrichor::call(instance, entry, p_args, p_count, r_return, r_error);
	}
};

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
				refuse_write(*image, utf8_of(String(as_name(p_name))), image->entry(entry).contract->inputs[2], given, declared_at(*image, entry));
			}
			return true;
		}
		if (const Method *method = instance->script->method(as_name(p_name))) {
			const std::shared_ptr<const exec::Image> image = instance->script->image;
			Runtime::get().refuse(*image, "WriteRefused", declared_at(*image, method->entry), "member " + utf8_of(String(as_name(p_name))) + ": a method takes no value");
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
			refuse_write(image, m->name, m->content, given, exec::NO_SITE);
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
		if (const Method *method = instance->script->method(as_name(p_name))) {
			value = Callable(memnew(MethodCallable(*instance, as_name(p_name), method->entry)));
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
	// (core/object/object.cpp:244-249, 321-326, 6b1d992).
	info.set_fallback_func = [](GDExtensionScriptInstanceDataPtr, GDExtensionConstStringNamePtr, GDExtensionConstVariantPtr) -> GDExtensionBool { return false; };
	info.get_fallback_func = [](GDExtensionScriptInstanceDataPtr, GDExtensionConstStringNamePtr, GDExtensionVariantPtr) -> GDExtensionBool { return false; };
	// The lists point to what the script keeps, which the engine copies before it gives
	// them back.
	info.get_property_list_func = [](GDExtensionScriptInstanceDataPtr p_instance, uint32_t *r_count) -> const GDExtensionPropertyInfo * {
		const auto &properties = self(p_instance)->script->properties;
		GDExtensionPropertyInfo *list = new GDExtensionPropertyInfo[properties.size()];
		*r_count = 0;
		for (const KeyValue<StringName, Property> &p : properties) {
			list[(*r_count)++] = p.value.info._to_gdextension();
		}
		return list;
	};
	info.free_property_list_func = [](GDExtensionScriptInstanceDataPtr, const GDExtensionPropertyInfo *p_list, uint32_t) { delete[] p_list; };
	info.get_owner_func = [](GDExtensionScriptInstanceDataPtr p_instance) -> GDExtensionObjectPtr { return self(p_instance)->owner->_owner; };
	info.get_method_list_func = [](GDExtensionScriptInstanceDataPtr p_instance, uint32_t *r_count) -> const GDExtensionMethodInfo * {
		const auto &methods = self(p_instance)->script->methods;
		GDExtensionMethodInfo *list = new GDExtensionMethodInfo[methods.size()]();
		*r_count = 0;
		for (const KeyValue<StringName, Method> &m : methods) {
			GDExtensionMethodInfo &method = list[(*r_count)++];
			method.name = m.key._native_ptr();
			method.return_value = m.value.result._to_gdextension();
			method.flags = METHOD_FLAGS_DEFAULT;
			method.argument_count = uint32_t(m.value.params.size());
			method.arguments = new GDExtensionPropertyInfo[m.value.params.size()];
			std::transform(m.value.params.begin(), m.value.params.end(), method.arguments, [](const PropertyInfo &p_param) { return p_param._to_gdextension(); });
		}
		return list;
	};
	info.free_method_list_func = [](GDExtensionScriptInstanceDataPtr, const GDExtensionMethodInfo *p_list, uint32_t p_count) {
		for (uint32_t i = 0; i < p_count; i++) {
			delete[] p_list[i].arguments;
		}
		delete[] p_list;
	};
	info.get_property_type_func = [](GDExtensionScriptInstanceDataPtr p_instance, GDExtensionConstStringNamePtr p_name, GDExtensionBool *r_is_valid) -> GDExtensionVariantType {
		const Property *property = self(p_instance)->script->property(as_name(p_name));
		*r_is_valid = property != nullptr;
		return property ? GDExtensionVariantType(property->info.type) : GDEXTENSION_VARIANT_TYPE_NIL;
	};
	info.validate_property_func = [](GDExtensionScriptInstanceDataPtr, GDExtensionPropertyInfo *) -> GDExtensionBool { return false; };
	info.has_method_func = [](GDExtensionScriptInstanceDataPtr p_instance, GDExtensionConstStringNamePtr p_name) -> GDExtensionBool {
		return self(p_instance)->script->method(as_name(p_name)) != nullptr;
	};
	info.get_method_argument_count_func = [](GDExtensionScriptInstanceDataPtr p_instance, GDExtensionConstStringNamePtr p_name, GDExtensionBool *r_is_valid) -> GDExtensionInt {
		const Variant count = self(p_instance)->script->_get_script_method_argument_count(as_name(p_name));
		*r_is_valid = count.get_type() == Variant::INT;
		return int64_t(count);
	};
	info.call_func = [](GDExtensionScriptInstanceDataPtr p_instance, GDExtensionConstStringNamePtr p_method, const GDExtensionConstVariantPtr *p_args, GDExtensionInt p_count, GDExtensionVariantPtr r_return, GDExtensionCallError *r_error) {
		const Method *method = self(p_instance)->script->method(as_name(p_method));
		if (!method) {
			*r_error = { GDEXTENSION_CALL_ERROR_INVALID_METHOD, 0, 0 };
			return;
		}
		call(self(p_instance), method->entry, reinterpret_cast<const Variant **>(const_cast<GDExtensionConstVariantPtr *>(p_args)), int(p_count), *reinterpret_cast<Variant *>(r_return), *r_error);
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

namespace {

// How the engine describes a value of the type (spec §6.3.2 第 2 点): as any Variant where it
// has no type for it, such as int?. An object of a script's class is one of the engine's
// class that the script extends.
PropertyInfo described(const exec::Image &p_image, const exec::TypeRecord &p_type, uint32_t p_usage, const StringName &p_name = StringName()) {
	using exec::ValueKind;
	const Crossing *crossing = find_crossing(p_type);
	PropertyInfo info(crossing ? crossing->type : Variant::NIL, p_name, PROPERTY_HINT_NONE, "", p_usage);
	if (info.type == Variant::NIL) {
		info.usage |= PROPERTY_USAGE_NIL_IS_VARIANT;
	}
	if (info.type == Variant::OBJECT) {
		const exec::TypeRecord &cls = p_type.cases.empty() ? p_type : *p_type.cases[1].parts[0].type;
		std::string engine = cls.name;
		if (cls.kind == ValueKind::BINDING) {
			std::string why;
			const ProgramClasses *classes = ProgramClasses::of(p_image, why);
			const ScriptClass *own = classes ? classes->find(cls.name) : nullptr;
			engine = own ? own->engine : "Object";
		}
		info.class_name = godot_string(engine);
	}
	// Array and dictionary hints use the engine's delimiters. Object items here
	// give their native base (modules/gdscript/gdscript_parser.cpp:5400-5421, 5442-5459, 6b1d992).
	if (crossing && (p_type.kind == ValueKind::ARRAY || p_type.kind == ValueKind::DICTIONARY)) {
		String items;
		bool any = true; // Each item can be any Variant, which goes without a hint.
		for (const exec::TypeRecord *arg : p_type.args) {
			const PropertyInfo item = described(p_image, *arg, PROPERTY_USAGE_NONE);
			const Variant::Type type = arg->kind == ValueKind::ENUM ? Variant::INT : item.type;
			any = any && type == Variant::NIL;
			items += String(items.is_empty() ? "" : ";") + (type == Variant::OBJECT ? String(item.class_name) : (type == Variant::NIL ? String("Variant") : Variant::get_type_name(type)));
		}
		if (!any) {
			info.hint = p_type.kind == ValueKind::ARRAY ? PROPERTY_HINT_ARRAY_TYPE : PROPERTY_HINT_DICTIONARY_TYPE;
			info.hint_string = items;
		}
	}
	return info;
}

} // namespace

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
	const Within within(*image);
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
			// The engine calls these four itself, and finds none of them by its name (spec
			// §6.3.1). An override of any other of its virtual methods it finds.
			if (int32_t(i) == own) {
				continue;
			}
			const std::string m = name.substr(bridge.size());
			if (m == "_init" || m == "_get" || m == "_set") {
				r_error = cls->name + " has " + m + ", which this run time does not call yet";
				return false;
			}
			Method method;
			method.entry = i;
			if (const std::vector<k::TyId> &outputs = image->entry(i).contract->outputs; !outputs.empty()) {
				method.result = described(*image, image->record(outputs[0]), PROPERTY_USAGE_DEFAULT);
			}
			const auto &params = p.entries[i].blocks[0].params;
			for (size_t at = 2; at < params.size(); at++) {
				method.params.push_back(described(*image, image->record(params[at].second), PROPERTY_USAGE_DEFAULT));
			}
			methods.insert(StringName(godot_string(m)), method);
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
		// It is neither stored nor in the inspector, as `@export` alone makes one so (spec §6.5).
		const StringName as(godot_string(name));
		properties.insert(as, { uint32_t(both.get), uint32_t(both.set), described(*image, image->record(get.outputs[0]), PROPERTY_USAGE_SCRIPT_VARIABLE, as) });
	}
	attach = image->find_entry(cls->name + ".class.attach");
	return attach < 0 || enterable(uint32_t(attach));
}

Variant PetScript::_new(const Variant **p_args, GDExtensionInt p_count, GDExtensionCallError &r_error) {
	r_error = { GDEXTENSION_CALL_OK, 0, 0 };
	if (p_count != 0) {
		r_error.error = GDEXTENSION_CALL_ERROR_TOO_MANY_ARGUMENTS;
		return Variant();
	}
	// Before there is an object, which would be left without its script. The front end does
	// not see every name that the engine's class has (src/compiler/engine/host_facts.cpp,
	// is_hidden), so the class that the script extends can clash too.
	if (!fits(base)) {
		return Variant();
	}
	Variant object = ClassDB::instantiate(base);
	Object *o = object;
	ERR_FAIL_NULL_V(o, Variant());
	o->set_script(this);
	return object;
}

const Method *PetScript::method(const StringName &p_name) const {
	return methods.getptr(p_name);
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

// The class of the name whose code the program has that names it, or null.
static const ScriptClass *class_within(const std::string &p_class) {
	std::string why;
	const ProgramClasses *classes = Within::image() ? ProgramClasses::of(*Within::image(), why) : nullptr;
	return classes ? classes->find(p_class) : nullptr;
}

bool PetScript::is_known(const std::string &p_class) {
	return class_within(p_class) != nullptr;
}

Ref<PetScript> PetScript::named(const std::string &p_class) {
	const ScriptClass *cls = class_within(p_class);
	return cls ? of_class(*Within::image(), *cls) : Ref<PetScript>();
}

String PetScript::source_path(const exec::Image *p_image) {
	std::string why;
	const ProgramClasses *classes = ProgramClasses::of(*p_image, why);
	const Ref<PetScript> script = classes ? script_of(*p_image, classes->file().name) : Ref<PetScript>();
	const String path = script.is_valid() ? script->get_path() : String();
	// An artifact that is loaded by itself has its source's name and one letter more, in
	// whatever case the source writes its own (artifact_path).
	return path.get_extension().to_lower() == "petk" ? path.left(path.length() - 1) : path;
}

const PetInstance *PetScript::make(const exec::Image &p_image, const ScriptClass &p_class) {
	const Ref<PetScript> script = of_class(p_image, p_class);
	// The Variant holds a RefCounted object as long as this function runs. Nobody would have
	// another one that gets no script, so whether it can is asked first.
	const Variant made = script.is_valid() && script->fits(script->base) ? ClassDB::instantiate(script->base) : Variant();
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

bool PetScript::fits(const StringName &p_class) const {
	{
		std::lock_guard<std::mutex> lock(scripts_mutex);
		if (fitting.has(p_class)) {
			return true;
		}
	}
	ClassDBSingleton &db = *ClassDBSingleton::get_singleton();
	HashSet<StringName> native;
	for (const Variant &each : Array(db.class_get_property_list(p_class))) {
		const Dictionary info = each;
		// Headings and lists of the inspector are in it too, and are no members.
		const int64_t usage = info.get("usage", 0);
		const bool list = int64_t(info.get("type", 0)) == Variant::NIL && usage & PROPERTY_USAGE_ARRAY;
		if (!list && !(usage & (PROPERTY_USAGE_CATEGORY | PROPERTY_USAGE_GROUP | PROPERTY_USAGE_SUBGROUP))) {
			native.insert(info["name"]);
		}
	}
	bool fit = true;
	const auto check = [&](const StringName &p_name, uint32_t p_entry) {
		if (native.has(p_name) || db.class_has_method(p_class, p_name) || db.class_has_signal(p_class, p_name) || db.class_has_enum(p_class, p_name) || db.class_has_integer_constant(p_class, p_name)) {
			Runtime::get().refuse(*image, "MemberClash", declared_at(*image, p_entry), utf8_of(vformat("member %s: %s has one of its own by this name", p_name, p_class)));
			fit = false;
		}
	};
	for (const KeyValue<StringName, Property> &p : properties) {
		check(p.key, p.value.get);
	}
	// An override of a virtual method of the engine does not clash: ClassDB keeps those
	// apart from the methods that it has bound, and has_method asks for the latter alone
	// (core/object/class_db.cpp:1530-1537, 1667-1698; 6b1d992).
	for (const KeyValue<StringName, Method> &m : methods) {
		check(m.key, m.value.entry);
	}
	if (fit) {
		std::lock_guard<std::mutex> lock(scripts_mutex);
		fitting.insert(p_class);
	}
	return fit;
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
	if (!fits(p_for_object->get_class())) {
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
	const Method *found = method(p_method);
	return found ? Variant(int64_t(found->params.size())) : Variant();
}

namespace {

Dictionary method_info(const StringName &p_name, const Method &p_method) {
	MethodInfo info(p_method.result, p_name);
	for (const PropertyInfo &param : p_method.params) {
		info.arguments.push_back(param);
	}
	return info;
}

} // namespace

Dictionary PetScript::_get_method_info(const StringName &p_method) const {
	const Method *found = method(p_method);
	return found ? method_info(p_method, *found) : Dictionary();
}

ScriptLanguage *PetScript::_get_language() const {
	return PetLanguage::get_singleton();
}

TypedArray<Dictionary> PetScript::_get_script_method_list() const {
	TypedArray<Dictionary> list;
	for (const KeyValue<StringName, Method> &m : methods) {
		list.push_back(method_info(m.key, m.value));
	}
	return list;
}

TypedArray<Dictionary> PetScript::_get_script_property_list() const {
	TypedArray<Dictionary> list;
	for (const KeyValue<StringName, Property> &p : properties) {
		list.push_back(Dictionary(p.value.info));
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
