#include "adapter/pet_script.h"

#include "adapter/build.h"
#include "adapter/crossing.h"
#include "adapter/engine.h"
#include "adapter/export_info.h"
#ifdef TOOLS_ENABLED
#include "adapter/editor/editor_project.h"
#include "adapter/editor/inspector.h"
#endif
#include "adapter/exec_test.h"
#include "adapter/load.h"
#include "adapter/pet_language.h"
#include "adapter/runtime.h"
#include "adapter/signal.h"
#include "adapter/text.h"
#include "library/handed.h"
#include "library/hold.h"
#include "library/item.h"
#include "library/rows.gen.h"

#include <godot_cpp/classes/class_db_singleton.hpp>
#ifdef TOOLS_ENABLED
#include <godot_cpp/classes/config_file.hpp>
#include <godot_cpp/classes/gd_extension_manager.hpp>
#endif
#include <godot_cpp/classes/engine.hpp>
#include <godot_cpp/classes/file_access.hpp>
#include <godot_cpp/classes/node.hpp>
#include <godot_cpp/classes/packed_scene.hpp>
#include <godot_cpp/classes/project_settings.hpp>
#include <godot_cpp/core/class_db.hpp>
#include <godot_cpp/core/error_macros.hpp>
#include <godot_cpp/godot.hpp>
#include <godot_cpp/variant/callable_custom.hpp>
#include <godot_cpp/variant/utility_functions.hpp>

#include <algorithm>
#include <cstring>
#include <deque>
#include <functional>
#include <iterator>
#include <map>
#include <mutex>
#include <optional>
#include <tuple>
#include <unordered_map>
#include <utility>

using namespace godot;

namespace petrichor {

namespace {

using exec::Slot;

// The lookup table must never release orphaned instances after the extension closes.
using Instance = std::shared_ptr<PetInstance>;

PetInstance *self(GDExtensionScriptInstanceDataPtr p_instance) {
	return static_cast<Instance *>(p_instance)->get();
}

const StringName &as_name(GDExtensionConstStringNamePtr p_name) {
	return *reinterpret_cast<const StringName *>(p_name);
}

// The objects that programs have begun to make on this thread and that nobody has yet, the newest
// last. A RefCounted one goes with its holds, and is none of them.
thread_local std::vector<uint64_t> begun;

thread_local library::Copying *copying = nullptr;
thread_local uint64_t incomplete_copy = 0;
// The script instance that a `set(...)` of the language goes to, and the place of that.
struct Write {
	const PetInstance *to;
	const exec::Place *place;
	bool freed = false;
};
thread_local Write *writing = nullptr;

// Frees an object that nobody gets, unless code that ran meanwhile has.
void free_object(uint64_t p_object) {
	if (Object *left = library::is_counted(p_object) ? nullptr : ObjectDB::get_instance(p_object)) {
		memdelete(left);
	}
}

} // namespace

// Object::set asks the script instance first (6b1d992, core/object/object.cpp:198-205), so the
// next write that comes in is this one if it is to that instance, and another's if it is not.
bool library::set_by_name(Object *p_object, const StringName &p_property, const Variant &p_value, bool p_direct) {
	Write here{ PetInstance::of(p_object->get_instance_id()).get(), p_direct ? exec::this_thread().asking() : nullptr };
	if (library::is_gone(p_value) && (!here.to || here.to->script->hooks.set.empty()) && sets_class(p_object, p_property)) {
		return false;
	}
	writing = &here;
	p_object->set(p_property, p_value);
	writing = nullptr;
	return !here.freed;
}

Constructions::Constructions() :
		before(begun.size()), copying(std::exchange(petrichor::copying, nullptr)) {}

void Constructions::begin(uint64_t p_object) {
	begun.push_back(p_object);
}

void Constructions::finish(bool p_failed) const {
	petrichor::copying = copying;
	while (begun.size() > before) {
		const uint64_t left = begun.back();
		begun.pop_back();
		if (p_failed) {
			free_object(left);
		}
	}
}

namespace {

using Failure = std::optional<Runtime::Failure>;

// Without an instance the entry is one that takes none.
Failure call(PetInstance *p_instance, exec::EntryRef p_entry, const Variant **p_args, int p_count, Variant &r_return, GDExtensionCallError &r_error, const Property *p_leaf = nullptr) {
	const Constructions objects;
	Failure failure;
	r_return = Runtime::get().call(p_entry, p_instance, p_args, p_count, r_error, failure, p_leaf);
	objects.finish(failure.has_value());
	return failure;
}

// The place of the declaration that an entry for the host stands for, which the front end
// gives to the steps of the entry (lean/Front/Build/Emit.lean). Null where it has none.
const exec::Place *declared_at(exec::EntryRef p_entry) {
	for (const k::Block &block : p_entry.image->program().entries[p_entry.entry].blocks) {
		const k::Edge::Ask *ask = block.edge.if_is<k::Edge::Ask>();
		const k::Loc::Code *at = ask ? ask->loc.if_is<k::Loc::Code>() : nullptr;
		if (const exec::Place *place = at && !at->role ? p_entry.image->place_of(ask->loc) : nullptr) {
			return place;
		}
	}
	return nullptr;
}

// Answered here, so that the engine looks no further; the writer goes on (spec §6.3.2).
void refuse_write(const std::string &p_member, const exec::TypeRecord &p_type, const Variant &p_given, const exec::Place *p_place) {
	// The kinds before OBJECT hold no object. The text of one is what its `_to_string` gives
	// (core/variant/variant.cpp:1740-1747, core/object/object.cpp:1029-1046; 6b1d992), and an
	// error calls no code of the program to show a value (spec §4.1.3 第 1 点).
	const Variant::Type held = p_given.get_type();
	String shown;
	if (held < Variant::OBJECT) {
		shown = " " + p_given.stringify();
	} else if (library::is_gone(p_given)) {
		shown = " that is freed";
	}
	const String what = vformat("member %s: %s takes no %s%s", godot_string(p_member), godot_string(library::display_type(p_type)), Variant::get_type_name(held), shown);
	Runtime::get().refuse("WriteRefused", p_place, utf8_of(what));
}

// What a class is called inside of its file: `Inner` or `Outer.Inner`. Empty for that of the file.
std::string inner_name(const exec::Class &p_class) {
	std::string why;
	const exec::Class *file = p_class.image->file_class(why);
	const std::string within = file ? file->name + "." : "";
	return file && p_class.name.compare(0, within.size(), within) == 0 ? p_class.name.substr(within.size()) : "";
}

// The script as an error names it: its file, and with that a class inside of it.
std::string told(const PetScript &p_script) {
	if (!p_script.cls) {
		return utf8_of(p_script.get_path());
	}
	const std::string &path = p_script.cls->image->path(), inner = inner_name(*p_script.cls);
	return path.empty() ? p_script.cls->name : (inner.empty() ? path : inner + " in " + path);
}

// Reports that members which must have a value have none (spec §5.1.2 第 2 点).
void refuse_lacking(const PetInstance &p_instance) {
	const exec::Place *place = nullptr;
	std::string names;
	for (const exec::Member *m : p_instance.lacking()) {
		names += (names.empty() ? "" : ", ") + m->name;
		for (const exec::Class *cls : p_instance.script->cls->lineage) {
			const bool own = !place && std::any_of(cls->members.begin(), cls->members.end(), [&](const exec::Member &p_own) { return &p_own == m; });
			place = own && m->loc ? cls->image->place_of(*m->loc) : place;
		}
	}
	// Whoever hears of it can take the script off the object.
	const std::shared_ptr<const exec::Image> image = p_instance.script->image;
	Runtime::get().refuse("RequiredMissing", place, told(**p_instance.script) + " has no value for " + names);
}

// A script instance with such a member: that of the object, or of a node below it. Null where
// each has its values.
std::shared_ptr<const PetInstance> incomplete(uint64_t p_object) {
	const auto instance = PetInstance::of(p_object);
	if (instance && !instance->lacking().empty()) {
		return instance;
	}
	const Node *node = p_object ? Object::cast_to<Node>(ObjectDB::get_instance(p_object)) : nullptr;
	for (int32_t i = 0; node && i < node->get_child_count(true); i++) {
		if (const auto found = incomplete(node->get_child(i, true)->get_instance_id())) {
			return found;
		}
	}
	return nullptr;
}

// Whether the script's code for a node that comes into the tree may run now. The first time,
// each member that must have a value has to have one (spec §5.1.2 第 2 点): not before, as a
// scene writes its values after the script is there. The notification reaches the script
// before `_enter_tree` does (docs/engine-facts.md), and where that one was refused, so is this.
bool may_enter(PetInstance &r_instance, bool p_notified) {
	if (r_instance.entering == PetInstance::REFUSED) {
		r_instance.entering = PetInstance::SEEN;
		return p_notified;
	}
	const Node *node = r_instance.entering == PetInstance::UNSEEN ? Object::cast_to<Node>(r_instance.owner) : nullptr;
	if (!node || !node->is_inside_tree()) {
		return true;
	}
	const bool complete = r_instance.lacking().empty();
	r_instance.entering = complete || !p_notified ? PetInstance::SEEN : PetInstance::REFUSED;
	if (!complete) {
		refuse_lacking(r_instance);
	}
	return complete;
}

// Gives the `@onready` members their values, before the code of the script that the host runs as
// the node is ready: once in a binding, also where it fails, and then that code does not run (spec
// §5.1.1 第 2 点). False then. It can take the script off the node.
bool get_ready(PetInstance *p_instance) {
	const exec::EntryRef entry = p_instance->script->cls->ready;
	const Node *node = entry && !p_instance->readied ? Object::cast_to<Node>(p_instance->owner) : nullptr;
	if (!node || !node->is_node_ready()) {
		return true;
	}
	p_instance->readied = true;
	Variant nothing;
	GDExtensionCallError error;
	return !call(p_instance, entry, nullptr, 0, nothing, error);
}

// A method that was read by its name (spec §6.3.2 第 1 点): it enters what the name was
// published for, on the script instance that it was read from. The handle finds none once
// that instance has ended, so another script on the object is never called instead. It
// keeps neither the object nor the instance, whose script keeps the entry's program.
class MethodCallable : public CallableCustom {
	uint64_t object;
	uint64_t binding;
	exec::EntryRef entry;
	StringName name;

	std::tuple<uint64_t, uintptr_t, uint32_t> key() const { return { binding, uintptr_t(entry.image), entry.entry }; }

public:
	MethodCallable(const PetInstance &p_instance, const StringName &p_name, exec::EntryRef p_entry) :
			object(p_instance.id), binding(p_instance.binding), entry(p_entry), name(p_name) {}

	static bool equal(const CallableCustom *p_a, const CallableCustom *p_b) {
		return static_cast<const MethodCallable *>(p_a)->key() == static_cast<const MethodCallable *>(p_b)->key();
	}
	static bool less(const CallableCustom *p_a, const CallableCustom *p_b) {
		return static_cast<const MethodCallable *>(p_a)->key() < static_cast<const MethodCallable *>(p_b)->key();
	}

	uint32_t hash() const override { return (uint32_t(binding ^ (binding >> 32)) * 31 + uint32_t(std::hash<const exec::Image *>()(entry.image))) * 31 + entry.entry; }
	String get_as_text() const override { return vformat("<Petrichor method %s>", name); }
	CompareEqualFunc get_compare_equal_func() const override { return &MethodCallable::equal; }
	CompareLessFunc get_compare_less_func() const override { return &MethodCallable::less; }
	bool is_valid() const override { return PetInstance::live(binding); }
	ObjectID get_object() const override { return ObjectID(object); }
	int get_argument_count(bool &r_is_valid) const override {
		const auto instance = PetInstance::bound(binding);
		r_is_valid = instance != nullptr;
		return instance ? int(Runtime::taken(entry).most) : 0;
	}
	void call(const Variant **p_args, int p_count, Variant &r_return, GDExtensionCallError &r_error) const override {
		const auto instance = PetInstance::bound(binding);
		if (!instance) {
			r_error = { GDEXTENSION_CALL_ERROR_INSTANCE_IS_NULL, 0, 0 };
			r_return = Variant();
			return;
		}
		::petrichor::call(instance.get(), entry, p_args, p_count, r_return, r_error);
	}
};

// Even the last decline needs a live binding. Object::get/set would otherwise
// continue on a possibly freed object (6b1d992, core/object/object.cpp:198-345).
bool ask(PetInstance *p_instance, const StringName &p_name, const Variant *p_new, Variant *r_value, Write *p_write = nullptr) {
	const Lending lending(exec::this_thread(), p_instance->id);
	const Ref<PetScript> script = p_instance->script;
	const auto &entries = p_new ? script->hooks.set : script->hooks.get;
	const uint64_t binding = p_instance->binding;
	const Variant name = p_name;
	Variant value = p_new ? *p_new : Variant();
	const bool was_gone = library::is_gone(value);
	const Variant *args[] = { &name, &value };
	for (auto it = entries.rbegin(); it != entries.rend(); ++it) {
		Variant answer;
		GDExtensionCallError error;
		if (call(p_instance, *it, args, r_value ? 1 : 2, answer, error)) {
			return true;
		}
		if (r_value && answer.get_type() != Variant::NIL) {
			*r_value = std::move(answer);
			return true;
		}
		if (!r_value && bool(answer)) {
			return true;
		}
		bool gone = false;
		if (!r_value && std::next(it) == entries.rend()) {
			// What was gone before is the affair of whoever writes, unless that is the program.
			gone = (p_write || !was_gone) && library::is_gone(value);
			value.clear(); // Even the last copy's release can end the binding.
		}
		if (!PetInstance::live(binding)) {
			Runtime::get().refuse("BindingTerminated", declared_at(*it), it->info().name);
			return true;
		}
		if (gone && library::sets_class(p_instance->owner, name)) {
			if (p_write) {
				p_write->freed = true;
			} else {
				Runtime::get().refuse("ObjectFreed", declared_at(*it), it->info().name);
			}
			return true;
		}
	}
	return false;
}

const exec::TypeRecord &content(const exec::TypeRecord &p_type) {
	return library::is_option(p_type) ? *p_type.args.front() : p_type;
}

ContainerShape shape(const exec::TypeRecord &p_type) {
	const auto *type = &content(p_type);
	ContainerShape tags;
	while (type->kind == exec::ValueKind::ARRAY || type->kind == exec::ValueKind::DICTIONARY) {
		const bool array = type->kind == exec::ValueKind::ARRAY;
		const auto *item = type->args.back();
		tags.push_back({ array ? library::Tag() : library::tag_of(*type->args.front()), library::tag_of(*item), array });
		type = item;
	}
	return tags;
}

GDExtensionScriptInstanceInfo3 instance_info() {
	GDExtensionScriptInstanceInfo3 info = {};
	// What an entry reports is answered too: the engine looks no further (spec §6.3.2).
	info.set_func = [](GDExtensionScriptInstanceDataPtr p_instance, GDExtensionConstStringNamePtr p_name, GDExtensionConstVariantPtr p_value) -> GDExtensionBool {
		PetInstance *instance = self(p_instance);
		Write *write = std::exchange(writing, nullptr);
		if (write && write->to != instance) {
			write = nullptr;
		}
		const exec::Place *site = write ? write->place : nullptr;
		const Variant &given = *reinterpret_cast<const Variant *>(p_value);
		const PetScript &type = **instance->script;
		const StringName &name = as_name(p_name);
		if (const Property *property = type.property(name)) {
			// The entry can take the script off the object.
			const Ref<PetScript> script = instance->script;
			const exec::EntryRef entry = property->set;
			Variant saved;
			const Variant *args[] = { &given };
			if (property->restore_tags && !write && instance->restoring.erase(name)) {
				saved = given;
				restore_container(shape(property->type()), saved);
				args[0] = &saved;
			}
			Variant result;
			GDExtensionCallError error;
			call(instance, entry, args, 1, result, error, property->layout && property->layout->split() ? property : nullptr);
			if (error.error != GDEXTENSION_CALL_OK) {
				refuse_write(utf8_of(String(name)), property->type(), given, site ? site : property->declaration());
			}
			return true;
		}
		if (name == StringName(STORED_CONTAINERS)) {
			if (type.storage && !write) {
				read_storage(given, instance->restoring);
			}
			return true;
		}
		if (const Method *method = type.method(name)) {
			const std::shared_ptr<const exec::Image> image = type.image;
			Runtime::get().refuse("WriteRefused", site ? site : declared_at(method->entry), "member " + utf8_of(String(name)) + ": a method takes no value");
			return true;
		}
		if (const auto *signal = type.signals.getptr(name)) {
			const std::shared_ptr<const exec::Image> image = type.image;
			Runtime::get().refuse("WriteRefused", site ? site : signal->place, "member " + utf8_of(String(name)) + ": a signal takes no value");
			return true;
		}
		// Of a fixture. Written as a swap is: the new value is in the cell before
		// the old one goes (docs/engine-facts.md, E16); the kinds that a test
		// writes so carry no holding to release.
		const exec::Member *m = type.member(name);
		if (!m) {
			return !type.hooks.set.empty() && ask(instance, name, &given, nullptr, write);
		}
		std::vector<Slot> value;
		if (!Runtime::to_slots(m->layout.content(), given, value)) {
			refuse_write(m->name, m->layout.content(), given, site);
			return true;
		}
		Slot *cell = instance->members.get() + m->offset;
		m->layout.store(cell, value.data());
		return true;
	};
	info.get_func = [](GDExtensionScriptInstanceDataPtr p_instance, GDExtensionConstStringNamePtr p_name, GDExtensionVariantPtr r_value) -> GDExtensionBool {
		PetInstance *instance = self(p_instance);
		Variant &value = *reinterpret_cast<Variant *>(r_value);
		const PetScript &type = **instance->script;
		const StringName &name = as_name(p_name);
		if (const Property *property = type.property(name)) {
			const Ref<PetScript> script = instance->script;
			if (property->read_pending(*instance, value)) {
				return true;
			}
			GDExtensionCallError error;
			call(instance, property->get, nullptr, 0, value, error, property);
			return true;
		}
		if (type.storage && name == type.storage->name) {
			PackedStringArray names;
			for (const auto &row : type.properties) {
				if (row.value.restore_tags && !row.value.empty(*instance)) {
					names.push_back(String(row.key));
				}
			}
			value = String(",").join(names);
			return true;
		}
		if (const Method *method = type.method(name)) {
			value = Callable(memnew(MethodCallable(*instance, name, method->entry)));
			return true;
		}
		if (type.signals.has(name)) {
			value = Signal(instance->owner, name);
			return true;
		}
		const exec::Member *m = type.member(name);
		if (!m) {
			return !type.hooks.get.empty() && ask(instance, name, nullptr, &value);
		}
		const Slot *cell = instance->members.get() + m->offset;
		value = Variant();
		if (!m->layout.present(cell)) {
			Runtime::get().report("SlotEmpty", "member " + m->name);
		} else if (!Runtime::to_variant(m->layout.content(), cell, value)) {
			Runtime::get().report(Runtime::gone(m->layout.content()), "member " + m->name);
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
	info.get_class_category_func = [](GDExtensionScriptInstanceDataPtr, GDExtensionPropertyInfo *) -> GDExtensionBool { return false; };
	info.get_property_list_func = [](GDExtensionScriptInstanceDataPtr p_instance, uint32_t *r_count) -> const GDExtensionPropertyInfo * {
		const PetInstance &instance = *self(p_instance);
		const std::vector<PropertyInfo> &shown = instance.script->shown;
		const auto &storage = instance.script->storage;
		*r_count = uint32_t(shown.size()) + storage.has_value();
		GDExtensionPropertyInfo *list = new GDExtensionPropertyInfo[*r_count];
		bool needs_tags = false;
		std::transform(shown.begin(), shown.end(), list + storage.has_value(), [&](const PropertyInfo &p_info) {
			auto row = p_info._to_gdextension();
			const Property *property = (row.usage & PROPERTY_USAGE_STORAGE) ? instance.script->property(p_info.name) : nullptr;
			if (property && property->empty(instance)) {
				row.usage &= ~PROPERTY_USAGE_STORAGE;
			} else if (property && property->restore_tags) {
				needs_tags = true;
			}
			return row;
		});
		if (storage) {
			list[0] = storage->_to_gdextension();
			if (!needs_tags) {
				list[0].usage &= ~PROPERTY_USAGE_STORAGE;
			}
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
			method.flags = METHOD_FLAGS_DEFAULT | (m.value.variadic ? METHOD_FLAG_VARARG : 0);
			method.argument_count = uint32_t(m.value.params.size());
			method.arguments = new GDExtensionPropertyInfo[m.value.params.size()];
			std::transform(m.value.params.begin(), m.value.params.end(), method.arguments, [](const PropertyInfo &p_param) { return p_param._to_gdextension(); });
			// Those of a script instance stand one behind the other (docs/engine-facts.md).
			method.default_argument_count = uint32_t(m.value.defaults.size());
			Variant *values = new Variant[method.default_argument_count];
			std::transform(m.value.defaults.begin(), m.value.defaults.end(), values, [](const MethodDefault &p_default) { return p_default.value(); });
			method.default_arguments = reinterpret_cast<GDExtensionVariantPtr *>(values);
		}
		return list;
	};
	info.free_method_list_func = [](GDExtensionScriptInstanceDataPtr, const GDExtensionMethodInfo *p_list, uint32_t p_count) {
		for (uint32_t i = 0; i < p_count; i++) {
			delete[] p_list[i].arguments;
			delete[] reinterpret_cast<Variant *>(p_list[i].default_arguments);
		}
		delete[] p_list;
	};
	info.get_property_type_func = [](GDExtensionScriptInstanceDataPtr p_instance, GDExtensionConstStringNamePtr p_name, GDExtensionBool *r_is_valid) -> GDExtensionVariantType {
		const Property *property = self(p_instance)->script->property(as_name(p_name));
		*r_is_valid = property != nullptr;
		const Crossing *crossing = property ? find_crossing(property->type()) : nullptr;
		return crossing ? GDExtensionVariantType(crossing->type) : GDEXTENSION_VARIANT_TYPE_NIL;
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
		PetInstance *instance = self(p_instance);
		const Method *method = instance->script->method(as_name(p_method));
		*r_error = { method ? GDEXTENSION_CALL_OK : GDEXTENSION_CALL_ERROR_INVALID_METHOD, 0, 0 };
		// The engine asks for `_enter_tree` of a script without one too.
		if (instance->entering != PetInstance::SEEN && as_name(p_method) == StringName("_enter_tree") && !may_enter(*instance, false)) {
			return;
		}
		if (!method) {
			return;
		}
		// What runs can take the script off the object.
		const exec::EntryRef entry = method->entry;
		const std::optional<std::pair<int64_t, int64_t>> range = method->range;
		const std::shared_ptr<const exec::Image> image = range ? instance->script->image : nullptr;
		if (instance->script->cls->ready && !instance->readied && as_name(p_method) == StringName("_ready")) {
			const uint64_t binding = instance->binding;
			if (!get_ready(instance) || !PetInstance::live(binding)) {
				return;
			}
		}
		Variant &result = *reinterpret_cast<Variant *>(r_return);
		call(instance, entry, reinterpret_cast<const Variant **>(const_cast<GDExtensionConstVariantPtr *>(p_args)), int(p_count), result, *r_error);
		// spec §6.2 第 2 点.
		if (range && result.get_type() == Variant::INT && (int64_t(result) < range->first || int64_t(result) > range->second)) {
			Runtime::get().refuse("NarrowInt", declared_at(entry), utf8_of(vformat("method %s gives %d, and the engine takes %d to %d", as_name(p_method), result, range->first, range->second)));
			result = Variant();
		}
	};
	// Each class's own `_notification`, the base's first, or last where the engine
	// goes the other way (spec §6.3.2 第 3 点).
	info.notification_func = [](GDExtensionScriptInstanceDataPtr p_instance, int32_t p_what, GDExtensionBool p_reversed) {
		PetExecTest::mark_stack();
		// A copy: what runs can take the script off the object.
		std::vector<exec::EntryRef> entries = self(p_instance)->script->hooks.notification;
		const uint64_t binding = self(p_instance)->binding;
		// The scene has set what it stores. Its record can also name what it takes from an inner scene
		// (6b1d992 scene/resources/packed_scene.cpp:590-614), and the next write of that is no loading.
		if (p_what == Node::NOTIFICATION_PARENTED || p_what == Node::NOTIFICATION_SCENE_INSTANTIATED || p_what == Node::NOTIFICATION_ENTER_TREE) {
			self(p_instance)->restoring.clear();
		}
		if (p_what == Node::NOTIFICATION_ENTER_TREE && !may_enter(*self(p_instance), true)) {
			return;
		}
		if (p_what == Node::NOTIFICATION_READY && !get_ready(self(p_instance))) {
			return;
		}
		if (entries.empty()) {
			return;
		}
		if (p_reversed) {
			std::reverse(entries.begin(), entries.end());
		}
		const Variant what = int64_t(p_what);
		const Variant *args[] = { &what };
		for (const exec::EntryRef &entry : entries) {
			const auto instance = PetInstance::bound(binding);
			if (!instance) {
				return;
			}
			Variant result;
			GDExtensionCallError error;
			call(instance.get(), entry, args, 1, result, error);
		}
	};
	// A method that ends with an error answers too, with the empty String that the engine hands in
	// (spec §6.3.2; core/object/script_language_extension.h:971-979, 6b1d992).
	info.to_string_func = [](GDExtensionScriptInstanceDataPtr p_instance, GDExtensionBool *r_is_valid, GDExtensionStringPtr r_text) {
		PetInstance *instance = self(p_instance);
		const Method *method = instance->script->method(StringName("_to_string"));
		*r_is_valid = method != nullptr;
		if (!method) {
			return;
		}
		Variant result;
		GDExtensionCallError error;
		call(instance, method->entry, nullptr, 0, result, error);
		if (result.get_type() == Variant::STRING) {
			*reinterpret_cast<String *>(r_text) = result.operator String();
		}
	};
	// Without it the engine answers false, and a RefCounted owner is never
	// freed (docs/engine-facts.md, script_instance_create3).
	info.refcount_decremented_func = [](GDExtensionScriptInstanceDataPtr) -> GDExtensionBool { return true; };
	info.get_script_func = [](GDExtensionScriptInstanceDataPtr p_instance) -> GDExtensionObjectPtr { return self(p_instance)->script->_owner; };
	info.is_placeholder_func = [](GDExtensionScriptInstanceDataPtr) -> GDExtensionBool { return false; };
	info.get_language_func = [](GDExtensionScriptInstanceDataPtr) -> GDExtensionScriptLanguagePtr { return PetLanguage::get_singleton()->_owner; };
	// Object::set_script and _predelete still point to this script instance
	// until this callback returns (6b1d992, core/object/object.cpp:1060-1062,
	// 150-151). Releasing a member here could run set_script a second time.
	info.free_func = [](GDExtensionScriptInstanceDataPtr p_instance) {
		auto *holder = static_cast<Instance *>(p_instance);
		auto waiting = Runtime::get().close_root((*holder)->binding);
		delete holder;
		Runtime::get().enqueue_tasks(std::move(waiting));
	};
	return info;
}

const GDExtensionScriptInstanceInfo3 INSTANCE_INFO = instance_info();

std::mutex binding_mutex;
uint64_t next_binding = 1;
std::unordered_map<uint64_t, std::weak_ptr<PetInstance>> bindings;
std::unordered_map<uint64_t, uint64_t> by_object;

} // namespace

std::shared_ptr<PetInstance> PetInstance::of(uint64_t p_object) {
	std::lock_guard<std::mutex> lock(binding_mutex);
	const auto found = by_object.find(p_object);
	return found == by_object.end() ? nullptr : bindings.at(found->second).lock();
}

std::shared_ptr<PetInstance> PetInstance::bound(uint64_t p_binding) {
	std::lock_guard<std::mutex> lock(binding_mutex);
	const auto found = bindings.find(p_binding);
	return found == bindings.end() ? nullptr : found->second.lock();
}

bool PetInstance::live(uint64_t p_binding) {
	std::lock_guard<std::mutex> lock(binding_mutex);
	return bindings.count(p_binding);
}

bool PetInstance::live(const exec::BindingRef &p_receiver) {
	return p_receiver.binding ? live(p_receiver.binding) : ObjectDB::get_instance(p_receiver.object_id) != nullptr;
}

bool PetInstance::bind(const std::shared_ptr<PetInstance> &p_instance) {
	std::lock_guard<std::mutex> lock(binding_mutex);
	if (!next_binding) {
		return false;
	}
	p_instance->binding = next_binding++;
	bindings.emplace(p_instance->binding, p_instance);
	by_object.emplace(p_instance->id, p_instance->binding);
	return true;
}

void PetInstance::unbind(uint64_t p_binding) {
	std::lock_guard<std::mutex> lock(binding_mutex);
	auto removed = bindings.extract(p_binding);
	by_object.erase(removed.mapped().lock()->id);
}

void PetInstance::each_held(const std::function<void(const exec::TypeRecord &, const Slot *)> &p_visit) {
	for (const auto &[_, batch] : batches) {
		batch->any_held([&](const exec::TypeRecord &p_type, const Slot *p_at) {
			p_visit(p_type, p_at);
			return false;
		});
	}
	for (const exec::Class *c = script->cls; c; c = c->base) {
		for (const exec::Member &m : c->members) {
			const Slot *cell = members.get() + m.offset;
			if (m.layout.content().drop && m.layout.present(cell)) {
				p_visit(m.layout.content(), cell);
			}
		}
	}
	const std::lock_guard<std::mutex> lock(signal_mutex);
	each_connection(connections, [&](const ScriptConnection &p_connection) {
		if (const auto function = connected_function(p_connection)) {
			p_visit(function->type, function->at);
		}
	});
}

bool PetInstance::let_go(const std::function<bool(const exec::TypeRecord &, const Slot *)> &p_goes) {
	auto going = std::make_unique<Slot[]>(script->cls->slots);
	script->cls->init_members(going.get());
	bool any = false;
	for (const exec::Class *c = script->cls; c; c = c->base) {
		for (const exec::Member &m : c->members) {
			Slot *cell = members.get() + m.offset;
			if (m.layout.content().drop && m.layout.present(cell) && p_goes(m.layout.content(), cell)) {
				m.layout.store(going.get() + m.offset, cell);
				m.layout.store(cell, nullptr);
				any = true;
			}
		}
	}
	std::vector<std::shared_ptr<ScriptConnection>> cut;
	{
		const std::lock_guard<std::mutex> lock(signal_mutex);
		cut = partition_connections(connections, [&](const ScriptConnection &p_connection) {
			const auto function = connected_function(p_connection);
			return function && p_goes(function->type, function->at);
		});
	}
	Batches removed;
	for (auto it = batches.begin(); it != batches.end();) {
		auto here = it++;
		if (here->second->any_held(p_goes)) {
			removed.insert(batches.extract(here));
		}
	}
	if (any || !cut.empty() || !removed.empty()) {
		Runtime::get().enqueue_retired({ script->image, script->cls, std::move(going), std::move(cut), {}, std::move(removed) });
		return true;
	}
	return false;
}

PetInstance::~PetInstance() {
	bool holds = !batches.empty() || !connections.empty() || !incoming.empty();
	for (const exec::Class *c = script->cls; c && !holds; c = c->base) {
		holds = std::any_of(c->members.begin(), c->members.end(), [&](const exec::Member &m) {
			return m.layout.content().drop && m.layout.present(members.get() + m.offset);
		});
	}
	if (holds) {
		Runtime::get().enqueue_retired({ script->image, script->cls, std::move(members), connections.take_all(), std::move(incoming), std::move(batches) });
	}
}

std::vector<const exec::Member *> PetInstance::lacking() const {
	std::vector<const exec::Member *> found;
	for (const exec::Member *m : script->cls->required) {
		if (!m->layout.present(members.get() + m->offset)) {
			found.push_back(m);
		}
	}
	return found;
}

library::Or<library::ObjectRef> library::rows::scene_instantiate(const Type &C, Lent p_scene, const Array &p_args) {
	Object *scene = ObjectDB::get_instance(*p_scene.at);
	const Variant made = scene->callv("instantiate", p_args);
	Node *root = Object::cast_to<Node>(static_cast<Object *>(made));
	if (!root) {
		return FaultKind::NullFromEngine;
	}
	Slot slots[2];
	if (!lend_item(C, made, slots)) {
		memdelete(root);
		return FaultKind::SceneRoot;
	}
	Constructions::begin(slots[0]);
	return ObjectRef(slots);
}

int64_t library::rows::scene_pack(const Type &, Lent p_scene, ObjectRef p_root) {
	PackedScene *scene = Object::cast_to<PackedScene>(ObjectDB::get_instance(*p_scene.at));
	return scene->pack(Object::cast_to<Node>(ObjectDB::get_instance(p_root.id)));
}

bool library::is_complete(uint64_t p_object) {
	return p_object != incomplete_copy && !incomplete(p_object);
}

library::Copying::Copying() :
		outer(std::exchange(copying, this)) {}

library::Copying::~Copying() {
	copying = outer;
}

bool library::Copying::is_complete() const {
	return std::none_of(made.begin(), made.end(), [](uint64_t p_object) { return incomplete(p_object); });
}

void library::Copying::finish(uint64_t p_copy) const {
	if (!is_complete()) {
		incomplete_copy = p_copy;
	}
}

std::optional<library::Or<String>> library::script_text(uint64_t p_object) {
	const auto instance = PetInstance::of(p_object);
	const Method *method = instance ? instance->script->method(StringName("_to_string")) : nullptr;
	if (!method) {
		return std::nullopt;
	}
	Variant text;
	GDExtensionCallError error;
	if (Failure failure = ::petrichor::call(instance.get(), method->entry, nullptr, 0, text, error)) {
		return Or<String>::raised(exec::this_thread().raise(failure->fault, std::move(failure->at)));
	}
	return Or<String>(text.operator String());
}

void library::end_making(uint64_t p_object) {
	if (const auto at = std::find(begun.rbegin(), begun.rend(), p_object); at != begun.rend()) {
		begun.erase(std::next(at).base());
	}
}

void PetScript::_bind_methods() {
	ClassDB::bind_vararg_method(METHOD_FLAGS_DEFAULT, "new", &PetScript::_new, MethodInfo(Variant::OBJECT, "new"));
}

namespace {

// How the engine describes a value of the type (spec §6.3.2 第 2 点): as any Variant where it
// has no type for it, such as int?. An object of a script's class is one of the engine's
// class that the script extends.
PropertyInfo described(const exec::TypeRecord &p_type, uint32_t p_usage, const StringName &p_name = StringName()) {
	using exec::ValueKind;
	const Crossing *crossing = find_crossing(p_type);
	PropertyInfo info(crossing ? crossing->type : Variant::NIL, p_name, PROPERTY_HINT_NONE, "", p_usage);
	if (info.type == Variant::NIL) {
		info.usage |= PROPERTY_USAGE_NIL_IS_VARIANT;
	}
	if (info.type == Variant::OBJECT) {
		const exec::TypeRecord *inner = library::maybe_object(p_type);
		const exec::TypeRecord &cls = inner ? *inner : p_type;
		std::string engine = cls.name;
		if (cls.kind == ValueKind::BINDING) {
			// An interface has none: its objects are of any.
			const std::shared_ptr<const exec::Class> script = exec::class_of(Runtime::get().records(), cls);
			engine = script ? script->engine : "Object";
		}
		info.class_name = godot_string(engine);
	}
	// Array and dictionary hints use the engine's delimiters. Object items here
	// give their native base (modules/gdscript/gdscript_parser.cpp:5400-5421, 5442-5459, 6b1d992).
	if (crossing && (p_type.kind == ValueKind::ARRAY || p_type.kind == ValueKind::DICTIONARY)) {
		String items;
		bool any = true; // Each item can be any Variant, which goes without a hint.
		for (const exec::TypeRecord *arg : p_type.args) {
			const PropertyInfo item = described(*arg, PROPERTY_USAGE_NONE);
			const Variant::Type type = item.type;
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

// What a call of the entry takes from the host and gives back (Runtime::taken).
Method method_of(const exec::Class &p_class, const std::string &p_name, exec::EntryRef p_entry) {
	Method method;
	method.entry = p_entry;
	const exec::EntryInfo &info = p_entry.info();
	if (!info.outputs.empty()) {
		method.result = described(*info.outputs[0], PROPERTY_USAGE_DEFAULT);
	}
	const Taken taken = Runtime::taken(p_entry);
	method.variadic = taken.rest != nullptr;
	for (size_t i = 0; i < taken.most; i++) {
		method.params.push_back(described(taken.type(i), PROPERTY_USAGE_DEFAULT));
		if (i >= taken.least) {
			const auto at = p_class.defaults.find(p_name + "._" + std::to_string(i));
			method.defaults.push_back({ &taken.type(i), at == p_class.defaults.end() ? exec::EntryRef{} : at->second });
		}
	}
	return method;
}

// Whether the entry is one that PetScript::maker can be: the host enters it with sync(i), it gives an
// object of the class, and it takes the arguments that C.class.attach does, whose form the loader
// has checked (exec/domain.cpp, for_host).
bool makes(const exec::Class &p_class, exec::EntryRef p_entry) {
	const exec::EntryInfo &info = p_entry.info(), &attach = p_class.attach.info();
	const std::vector<k::ExecCtx> &ctxs = info.contract->ctxs;
	const std::vector<k::TyId> &inputs = info.contract->inputs, &attached = attach.contract->inputs;
	return std::find(ctxs.begin(), ctxs.end(), k::ExecCtx::SYNC) != ctxs.end() &&
			!info.params.empty() && info.params[0]->is_context() &&
			info.outputs.size() == 1 && info.outputs[0] == p_class.type &&
			std::equal(info.params.begin() + 1, info.params.end(), attach.params.begin() + 2, attach.params.end()) &&
			std::equal(inputs.begin() + 1, inputs.end(), attached.begin() + 2, attached.end());
}

} // namespace

// Each query builds fresh containers and holds scripts only for the lifetime of the list.
Variant MethodDefault::value() const {
	if (!initializer) {
		return Variant();
	}
	const exec::TypeRecord &type = *initializer.info().outputs.front();
	const auto out = Runtime::get().run_initializer(exec::this_thread(), initializer, Ctx::Evaluation::METHOD_LIST);
	if (out.status != exec::Outcome::DONE || out.exit != k::ExitKind::OK) {
		return Variant();
	}
	const library::Owned held(type, out.values.data());
	Variant value;
	if (!Runtime::to_variant(type, out.values.data(), value)) {
		return Variant();
	}
	if (&type != published) {
		const auto &target = library::is_option(*published) ? *published->args[0] : *published;
		if (!library::is_sound_item(target, value, library::ItemUse::PROBE)) {
			return Variant();
		}
	}
	return value;
}

bool PetScript::read(const exec::Class &p_class, std::string &r_error) {
	cls = &p_class;
	image = cls->image->hold();
	if (!prepare_preloads(*image, preloads, r_error)) {
		return false;
	}
	base = StringName(godot_string(cls->engine));
	if (!ClassDBSingleton::get_singleton()->class_exists(base)) {
		r_error = cls->name + " extends " + cls->engine + ", which this Godot has no class of";
		return false;
	}
	if (cls->can_instantiate && cls->attach) {
		// Each class of a file that has objects has it (lean/Front/Build/Emit/Class.lean, ofClass).
		const std::string name = cls->name + ".class.new";
		maker = image->find(name);
		if (maker ? !makes(*cls, maker) : image->program().home.has_value()) {
			r_error = "there is no " + name + " that gives an object and takes the arguments of " + cls->attach.info().name;
			return false;
		}
	}
	if (cls->base) {
		parent = find(*cls->base, r_error);
		if (parent.is_null()) {
			r_error = "the script that it extends does not run: " + r_error;
			return false;
		}
		methods = parent->methods;
		properties = parent->properties;
		exports = parent->exports;
		signals = parent->signals;
		rpc_config = parent->rpc_config.duplicate();
		hooks = parent->hooks;
	}
	// Its own, in the order of the program.
	for (const k::HostRpc *row : cls->rpcs) {
		Dictionary config;
		config["rpc_mode"] = row->mode;
		if (row->call_local) {
			config["call_local"] = *row->call_local;
		}
		if (row->transfer_mode) {
			config["transfer_mode"] = *row->transfer_mode;
		}
		if (row->channel) {
			config["channel"] = *row->channel;
		}
		rpc_config[StringName(godot_string(image->str(row->name)))] = config;
	}
	for (const k::HostSignal *row : cls->signals) {
		const auto &type = image->record(row->type);
		if (type.kind != exec::ValueKind::SIGNAL || !type.args.front()) {
			r_error = image->str(row->name) + " has no signal payload that the run time can read";
			return false;
		}
		const auto params = signal_parameters(*type.args.front());
		ReflectedSignal signal;
		signal.place = image->place_of(row->loc);
		for (size_t i = 0; i < params.size(); i++) {
			const auto &param = *params[i];
			if (!find_crossing(param)) {
				r_error = image->str(row->name) + " gives a " + param.text + " that cannot be passed to the host yet";
				return false;
			}
			signal.params.push_back(described(param, PROPERTY_USAGE_DEFAULT, godot_string(image->str(row->names[i]))));
		}
		signals.insert(godot_string(image->str(row->name)), signal);
	}
	std::vector<std::pair<std::string, Property>> own;
	for (const auto &[name, entry] : cls->host) {
		if (const size_t dot = name.rfind('.'); dot != std::string::npos) {
			const std::string of = name.substr(0, dot), part = name.substr(dot + 1);
			if (part != "get" && part != "set" && part != "computed") {
				continue;
			}
			auto found = std::find_if(own.begin(), own.end(), [&](const auto &p_own) { return p_own.first == of; });
			if (found == own.end()) {
				own.emplace_back(of, Property());
				found = std::prev(own.end());
			}
			(part == "set" ? found->second.set : found->second.get) = entry;
			found->second.computed |= part == "computed";
			continue;
		}
		if (name == "_notification") {
			hooks.notification.push_back(entry);
			continue;
		}
		if (name == "_get" || name == "_set") {
			(name == "_get" ? hooks.get : hooks.set).push_back(entry);
			continue;
		}
		if (name == "_init") {
			r_error = cls->name + " has " + name + ", which this run time does not call yet";
			return false;
		}
		Method method = method_of(*cls, name, entry);
		const StringName member(godot_string(name));
		method.range = virtual_result_range(base, member);
		methods.insert(member, method);
	}
	for (auto &[name, both] : own) {
		// With one alone, the other direction would go past it into the slot.
		if (!both.get || !both.set) {
			r_error = "the engine can reach " + name + " of " + cls->name + ", and this run time does not run its " + (both.get ? "getter" : "setter") + " yet";
			return false;
		}
		const exec::EntryInfo &get = both.get.info(), &set = both.set.info();
		if (get.params.size() != 2 || get.outputs.size() != 1 || set.params.size() != 3 || !set.outputs.empty() || get.outputs[0] != set.params[2]) {
			r_error = "the property " + name + " of " + cls->name + " is no pair of get(Ctx, C) -> (T) and set(Ctx, C, T) -> ()";
			return false;
		}
		const auto m = std::find_if(cls->members.begin(), cls->members.end(), [&name = name](const exec::Member &p_m) { return p_m.name == name; });
		if (m != cls->members.end() && &m->layout.content() == get.outputs[0]) {
			both.layout = std::make_shared<Export>();
			both.layout->member = &*m;
			if (both.layout->split()) {
				exports[&*m] = both.layout;
			}
		} else if (parent.is_valid()) {
			for (auto &p : properties) {
				if (p.value.layout && p.value.layout->member->name == name && p.value.get.info().outputs == get.outputs) {
					both.layout = p.value.layout;
					p.value.computed = both.computed;
					p.value.get = both.get;
					p.value.set = both.set;
				}
			}
		}
	}
	// An exported one has a row that says how the engine shows and stores it, and so has the
	// heading of a group. What only `@reflect` publishes is neither stored nor in the inspector
	// (spec §6.5).
	for (const k::HostProperty *row : cls->properties) {
		const std::string &name = image->str(row->name);
		const auto root = name.substr(0, name.find('/'));
		const auto found = std::find_if(own.begin(), own.end(), [&](const auto &p_own) { return p_own.first == root; });
		const bool heading = export_heading(row->usage);
		if (!heading && (found == own.end() || !found->second.layout)) {
			r_error = cls->name + " shows " + name + ", which the engine cannot reach";
			return false;
		}
		const StringName key(godot_string(name));
		PropertyInfo type;
		bool optional = false;
		if (!heading) {
			Property &property = found->second;
			property.index = property.layout->leaves.size();
			if (!property.layout->add(*image, name, r_error)) {
				return false;
			}
			properties.insert(key, property);
			if (row->usage == PROPERTY_USAGE_SCRIPT_VARIABLE && !row->text) {
				shown.push_back(described(property.type(), row->usage, key));
				continue;
			}
			type = described(property.type(), PROPERTY_USAGE_NONE);
			optional = library::is_option(property.type());
		}
		shown.push_back(export_info(*row, [this](k::Str s) { return godot_string(image->str(s)); }, key, type.type, type.class_name, optional));
	}
	for (const auto &[name, both] : own) {
		if (both.layout && both.layout->split()) {
			const auto &leaves = both.layout->leaves;
			const auto width = leaves.empty() ? 0 : leaves.back().offset + leaves.back().type->width;
			if (width != both.layout->member->layout.content().width) {
				r_error = cls->name + " does not list every leaf of " + name;
				return false;
			}
		} else if (!both.layout || both.layout->leaves.empty()) {
			const StringName key(godot_string(name));
			if (both.layout) {
				both.layout->leaves.push_back({ both.get.info().outputs[0], 0 });
			}
			properties.insert(key, both);
			shown.push_back(described(both.type(), PROPERTY_USAGE_SCRIPT_VARIABLE, key));
		}
	}
	if (parent.is_valid()) {
		shown.insert(shown.end(), parent->shown.begin(), parent->shown.end());
	}
	for (const auto &info : shown) {
		if ((info.usage & PROPERTY_USAGE_STORAGE) && !export_heading(info.usage)) {
			auto &field = properties[info.name];
			const auto &leaf = field.type();
			const auto &value = content(leaf);
			const auto container = [](const auto &t) { return t.kind == exec::ValueKind::ARRAY || t.kind == exec::ValueKind::DICTIONARY; };
			if (container(value) && (library::is_option(leaf) || container(*value.args.back()))) {
				field.restore_tags = true;
				storage = storage_info();
			}
		}
	}
	return true;
}

const Method *PetScript::method(const StringName &p_name) const {
	return methods.getptr(p_name);
}

const Property *PetScript::property(const StringName &p_name) const {
	return properties.getptr(p_name);
}

const exec::Place *Property::declaration() const {
	return declared_at(set);
}

const exec::Member *PetScript::member(const StringName &p_name) const {
	const exec::Member *const *found = fixture_members.getptr(p_name);
	return found ? *found : nullptr;
}

namespace {

std::mutex scripts_mutex;
// The one script of each class, which keeps the class.
std::map<const exec::Class *, PetScript *> scripts;
// Those of the project stay until the game ends, and with them the static variables of all classes
// that are in their files or that these need (spec §2.5, `@static_unload`). The script of an
// artifact that is loaded by itself goes with the last one who has it.
std::vector<Ref<PetScript>> kept;

bool is_of_project(const exec::Class &p_class) {
	return p_class.image->group->domain.get() == &Runtime::get().project();
}

// Whether the script is set now on an object that a program makes (PetScript::make), and which that
// gives its first values. `_instance_create` gets to know it so: the engine calls that meanwhile.
thread_local bool making = false;

// The script of the class that is there, or null.
Ref<PetScript> script_of(const exec::Class &p_class) {
	std::lock_guard<std::mutex> lock(scripts_mutex);
	const auto found = scripts.find(&p_class);
	return found == scripts.end() ? Ref<PetScript>() : Ref<PetScript>(found->second);
}

// The new script, or the one that another thread has made of its class meanwhile.
Ref<PetScript> enlisted(const Ref<PetScript> &p_script) {
	const bool stays = is_of_project(*p_script->cls);
	std::lock_guard<std::mutex> lock(scripts_mutex);
	const auto [at, added] = scripts.try_emplace(p_script->cls, p_script.ptr());
	Ref<PetScript> there = added ? p_script : Ref<PetScript>(at->second);
	if (there.is_null()) { // The one that was there is going: it can be held no more.
		at->second = p_script.ptr();
		there = p_script;
	}
	if (stays && there == p_script) {
		kept.push_back(there);
	}
	return there;
}

} // namespace

PetScript::~PetScript() {
	std::lock_guard<std::mutex> lock(scripts_mutex);
	if (const auto found = scripts.find(cls); found != scripts.end() && found->second == this) {
		scripts.erase(found);
	}
}

// The objects with a script now, by their ids, and the class of each, which keeps its program.
static std::vector<std::pair<uint64_t, std::shared_ptr<const exec::Class>>> live_objects() {
	std::vector<std::pair<uint64_t, std::shared_ptr<const exec::Class>>> live;
	std::lock_guard<std::mutex> lock(binding_mutex);
	for (const auto &binding : bindings) {
		if (const auto instance = binding.second.lock()) {
			live.emplace_back(instance->id, std::shared_ptr<const exec::Class>(instance->script->image, instance->script->cls));
		}
	}
	return live;
}

namespace {

// Lets go of what leads a preloaded object back to itself, once for each of them, as the code that
// runs then can make another circle. The rest of what they hold is still theirs as they go.
bool open_circles(const Preloads &p_held, std::unordered_set<uint64_t> &r_opened) {
	PreloadLinks links;
	bool any = false;
	for (const auto &value : p_held) {
		const uint64_t object = value->object();
		const auto instance = r_opened.count(object) ? nullptr : PetInstance::of(object);
		if (instance && instance->let_go([&](const exec::TypeRecord &p_type, const Slot *p_at) { return links.leads(p_type, p_at, object); })) {
			r_opened.insert(object);
			any = true;
		}
	}
	return any;
}

// The objects that no other one of them leads to, unless it is led back to.
std::vector<uint64_t> foremost(const Preloads &p_held) {
	PreloadLinks links;
	std::map<uint64_t, std::unordered_set<uint64_t>> behind;
	for (const auto &value : p_held) {
		behind.try_emplace(value->object(), links.from(value->object()));
	}
	std::vector<uint64_t> found;
	for (const auto &one : behind) {
		if (std::none_of(behind.begin(), behind.end(), [&](const auto &p_other) { return p_other.second.count(one.first) && !one.second.count(p_other.first); })) {
			found.push_back(one.first);
		}
	}
	return found;
}

} // namespace

void PetScript::finish() {
	// Releasing one script can run a resource's PREDELETE. Its calls can still use preloads after
	// their declaring script has gone. Each round lets go of what no object that is left can read.
	Preloads held;
	std::unordered_set<uint64_t> opened, released;
	for (;;) {
		std::vector<Ref<PetScript>> going;
		{
			std::lock_guard<std::mutex> lock(scripts_mutex);
			going.swap(kept);
		}
		if (going.empty() && held.empty()) {
			return;
		}
		Preloads needed = retain_preloads(live_objects());
		const auto drop_released = [&] {
			needed.erase(std::remove_if(needed.begin(), needed.end(), [&](const auto &p_value) { return released.count(p_value->object()); }), needed.end());
		};
		drop_released();
		if (going.empty() && needed == held && !open_circles(held, opened)) {
			const std::vector<uint64_t> first = foremost(held);
			released.insert(first.begin(), first.end());
			drop_released();
		}
		for (auto &value : held) {
			if (std::find(needed.begin(), needed.end(), value) == needed.end()) {
				value.reset();
			}
		}
		held = std::move(needed);
		// An object can keep its script, which would keep them from going.
		for (const Ref<PetScript> &script : going) {
			script->preloads.clear();
		}
		going.clear();
		Runtime::get().drain(true);
	}
}

Ref<PetScript> PetScript::of_file(const std::shared_ptr<const exec::Image> &p_image, std::string &r_why) {
	const exec::Class *file = p_image ? p_image->file_class(r_why) : nullptr;
	Ref<PetScript> script = file ? script_of(*file) : Ref<PetScript>();
	if (!file || script.is_valid()) {
		return script;
	}
	script.instantiate();
	return script->read(*file, r_why) ? enlisted(script) : Ref<PetScript>();
}

Ref<PetScript> PetScript::of_path(const String &p_path, std::string &r_why) {
	exec::LoadError error;
	const std::shared_ptr<const exec::Image> made = Runtime::get().project().open(utf8_of(p_path), error);
	r_why = error.detail;
	return of_file(made, r_why);
}

Ref<PetScript> PetScript::find(const exec::Class &p_class, std::string &r_why) {
	Ref<PetScript> script = script_of(p_class);
	if (script.is_valid()) {
		return script;
	}
	const exec::Image &program = *p_class.image;
	if (std::string why; is_of_project(p_class) && program.file_class(why) == &p_class) {
		// Scenes name the resource of its file, which gets its path there.
		script = load_resource(godot_string(program.path()));
		if (script.is_null() || script->cls != &p_class) {
			r_why = "the engine has loaded " + program.path() + " without this program";
			return Ref<PetScript>();
		}
		return script;
	}
	script.instantiate();
	// As with GDScript, a class inside of a file has no path of its own. An error of a GDScript
	// shows this name in its place (modules/gdscript/gdscript.cpp:1381-1387; 6b1d992).
	script->set_name(godot_string(inner_name(p_class)));
	return script->read(p_class, r_why) ? enlisted(script) : Ref<PetScript>();
}

Ref<PetScript> PetScript::of_class(const exec::Class &p_class) {
	std::string why;
	const Ref<PetScript> script = find(p_class, why);
	if (script.is_null()) {
		UtilityFunctions::push_error(vformat("There is no script of %s: %s", godot_string(p_class.name), godot_string(why)));
	}
	return script;
}

// C.new(...) without values for members, which the host cannot give here: it gets no object that
// lacks one (spec §5.1.2 第 2 点).
Variant PetScript::_new(const Variant **p_args, GDExtensionInt p_count, GDExtensionCallError &r_error) {
	r_error = { GDEXTENSION_CALL_OK, 0, 0 };
	// What `new` takes is not known without a program.
	if (!_can_instantiate()) {
		const char *why = Engine::get_singleton()->is_editor_hint() ? "scripts do not run in the editor" : (cls ? "it is abstract" : "it has no program");
		UtilityFunctions::push_error(vformat("%s makes no object: %s", godot_string(told(*this)), why));
		return Variant();
	}
	// Said here once. `make` can only say to the program that there is no object.
	if (!fits(base)) {
		return Variant();
	}
	const Ref<PetScript> script(this); // The code that runs can let go of it.
	if (!maker) {
		// Of a program written by hand: the host makes the object, and puts the script on it.
		if (p_count) {
			r_error = { GDEXTENSION_CALL_ERROR_TOO_MANY_ARGUMENTS, 0, 0 };
			return Variant();
		}
		const Variant made = ClassDB::instantiate(base);
		Object *o = made;
		ERR_FAIL_NULL_V(o, Variant());
		o->set_script(script);
		return made;
	}
	// Nil where the arguments do not fit, and after an error, which is reported.
	Variant made;
	::petrichor::call(nullptr, maker, p_args, int(p_count), made, r_error);
	const Object *o = made;
	const uint64_t id = o ? o->get_instance_id() : 0;
	if (const auto lacks = incomplete(id)) {
		refuse_lacking(*lacks);
		free_object(id); // A RefCounted one goes with `made`.
		return Variant();
	}
	return made;
}

std::shared_ptr<const PetInstance> PetScript::make(const exec::Class &p_class) {
	const Ref<PetScript> script = of_class(p_class);
	// The front end does not see every name that the engine's class has
	// (src/compiler/engine/host_facts.cpp, is_hidden), so the class that the script extends can
	// clash too. That is asked before there is an object.
	if (script.is_null() || !script->_can_instantiate() || !script->fits(script->base)) {
		return nullptr;
	}
	// It holds a RefCounted object as long as this function runs.
	const Variant made = ClassDB::instantiate(script->base);
	Object *o = made;
	ERR_FAIL_NULL_V(o, nullptr);
	const uint64_t id = o->get_instance_id();
	making = true;
	o->set_script(script);
	making = false;
	const auto instance = PetInstance::of(id);
	if (!instance) {
		free_object(id);
	} else if (library::is_counted(id)) {
		library::hold_object(id);
	} else {
		Constructions::begin(id);
	}
	return instance;
}

// In the editor a script does not run, and its objects have placeholders, as with GDScript
// (modules/gdscript/gdscript.cpp:257-263; 6b1d992).
bool PetScript::_can_instantiate() const {
	return cls && cls->can_instantiate && !Engine::get_singleton()->is_editor_hint();
}

void *PetScript::_placeholder_instance_create(Object *p_for_object) const {
#ifdef TOOLS_ENABLED
	if (inspector) {
		return inspector->create(p_for_object, this);
	}
#endif
	return gdextension_interface::placeholder_script_instance_create(PetLanguage::get_singleton()->_owner, _owner, p_for_object->_owner);
}

Ref<Script> PetScript::_get_base_script() const {
#ifdef TOOLS_ENABLED
	if (inspector) {
		return inspector->parent();
	}
#endif
	return parent;
}

bool PetScript::_has_property_default_value(const StringName &p_property) const {
#ifdef TOOLS_ENABLED
	return inspector && inspector->initial(p_property, nullptr);
#else
	return false;
#endif
}

Variant PetScript::_get_property_default_value(const StringName &p_property) const {
	Variant result;
#ifdef TOOLS_ENABLED
	if (inspector) {
		inspector->initial(p_property, &result);
	}
#endif
	return result;
}

bool PetScript::fits(const StringName &p_class) const {
	{
		std::lock_guard<std::mutex> lock(scripts_mutex);
		if (fitting.has(p_class)) {
			return true;
		}
	}
	ClassDBSingleton &db = *ClassDBSingleton::get_singleton();
	// A program that counts no references to the class would let such an object go too early. The
	// compiler writes none for a class whose objects can have a count (spec §8.2.1).
	if (!cls->type->holds && db.is_parent_class(p_class, "RefCounted")) {
		ERR_PRINT(vformat("%s can't be assigned to an object of type %s: its program counts no references to its class.", godot_string(told(*this)), p_class));
		return false;
	}
	const HashSet<StringName> native = native_properties(p_class);
	bool fit = true;
	const auto check = [&](const StringName &p_name, const exec::Place *p_place) {
		if (native_member(p_class, native, p_name)) {
			Runtime::get().refuse("MemberClash", p_place, utf8_of(vformat("member %s: %s has one of its own by this name", p_name, p_class)));
			fit = false;
		}
	};
	for (const KeyValue<StringName, Property> &p : properties) {
		check(p.key, p.value.declaration());
	}
	for (const KeyValue<StringName, ReflectedSignal> &s : signals) {
		check(s.key, s.value.place);
	}
	// A method overrides a virtual one of the class that the script extends (spec §2.2), on each
	// object that it goes on. By the name of one that only the object's class has, it is another
	// method, which the engine would call all the same.
	for (const KeyValue<StringName, Method> &m : methods) {
		if (!is_virtual(base, m.key)) {
			check(m.key, declared_at(m.value.entry));
		}
	}
	if (fit) {
		std::lock_guard<std::mutex> lock(scripts_mutex);
		fitting.insert(p_class);
	}
	return fit;
}

// The instance is the object's before C.class.attach runs, so that its members are
// there to write, as modules/gdscript/gdscript.cpp:168 does (6b1d992).
void *PetScript::_instance_create(Object *p_for_object) const {
	// Objects that the code here makes are others.
	const bool made = std::exchange(making, false);
	// The program takes the object to be of the script's base, and Object::
	// set_script asks no such thing (core/object/object.cpp:1065-1068); as
	// GDScript does (modules/gdscript/gdscript.cpp:417-421; 6b1d992), an object
	// of another class gets no instance.
	if (!p_for_object->is_class(base)) {
		ERR_PRINT(vformat("%s extends %s, so it can't be assigned to an object of type %s.", godot_string(told(*this)), base, p_for_object->get_class()));
		return nullptr;
	}
	// It has no arguments for one that it attaches the script to (spec §5.1.2 第 2 点).
	if (const size_t least = !made && cls->attach ? Runtime::taken(cls->attach).least : 0) {
		const exec::Place *place = nullptr;
		for (const auto *c = cls; c; c = c->base) {
			if (const auto entry = c->image->find(c->name + ".func._init")) {
				place = entry.info().init_declaration;
				break;
			}
		}
		Runtime::get().refuse("CallArgs", place, told(*this) + " is not attached: its _init needs " + std::to_string(least) + (least == 1 ? " argument" : " arguments"));
		return nullptr;
	}
	if (!fits(p_for_object->get_class())) {
		return nullptr;
	}
	const auto instance = std::make_shared<PetInstance>();
	instance->owner = p_for_object;
	instance->id = p_for_object->get_instance_id();
	instance->script = Ref<PetScript>(this);
	instance->members.reset(new Slot[cls->slots]());
	cls->init_members(instance->members.get());
	if (!PetInstance::bind(instance)) {
		ERR_PRINT("No more script bindings can be made: the table of bindings is full.");
		return nullptr;
	}
	// One that a program makes has its values looked at as it is handed over (_new, object.deliver).
	if (made || !Object::cast_to<Node>(p_for_object) || instance->lacking().empty()) {
		instance->entering = PetInstance::SEEN;
	}
	if (copying) {
		copying->made.push_back(instance->id);
	}
	instance->engine_instance = gdextension_interface::script_instance_create3(&INSTANCE_INFO, new Instance(instance));
	gdextension_interface::object_set_script_instance(p_for_object->_owner, instance->engine_instance);
	if (cls->attach && !made) {
		Variant nothing;
		GDExtensionCallError error;
		::petrichor::call(instance.get(), cls->attach, nullptr, 0, nothing, error);
	}
	// Object::set_script stores our answer over whatever the initializers attached
	// (6b1d992, core/object/object.cpp:1068). Only our own instances can be returned.
	if (const auto current = PetInstance::of(instance->id)) {
		return current->engine_instance;
	}
	if (const Ref<Script> other = p_for_object->get_script(); other.is_valid()) {
		gdextension_interface::object_set_script_instance(p_for_object->_owner, nullptr);
		const String path = other->get_path();
		ERR_PRINT(vformat("%s is taken off again: the _init or a member's value of %s put it on, and Godot cannot keep a script of another language then.", path.is_empty() ? String("A script without a file") : path, godot_string(told(*this))));
	}
	return nullptr;
}

bool PetScript::_instance_has(Object *p_object) const {
	return p_object && p_object->get_script() == Variant(this);
}

Variant PetScript::_get_script_method_argument_count(const StringName &p_method) const {
	const Method *found = method(p_method);
	return found ? Variant(int64_t(found->params.size())) : Variant();
}

namespace {

Dictionary method_info(const StringName &p_name, const Method &p_method, uint32_t p_flags = METHOD_FLAGS_DEFAULT) {
	MethodInfo info(p_method.result, p_name);
	info.flags = p_flags | (p_method.variadic ? METHOD_FLAG_VARARG : 0);
	for (const PropertyInfo &param : p_method.params) {
		info.arguments.push_back(param);
	}
	for (const MethodDefault &arg : p_method.defaults) {
		info.default_arguments.push_back(arg.value());
	}
	return info;
}

// An object of the script, as `new` gives it. GDScript takes a class_name to be a script's where the
// project lists it (modules/gdscript/gdscript_analyzer.cpp:5916-5926, core/object/script_language.cpp:293-300;
// 6b1d992). A script without a name there gives objects of the engine's class.
PropertyInfo made_by(const PetScript &p_script) {
	PropertyInfo info(Variant::OBJECT, StringName());
	info.class_name = p_script.base;
	const Variant path = p_script.get_path();
	for (const Variant &each : Array(ProjectSettings::get_singleton()->get_global_class_list())) {
		const Dictionary entry = each;
		if (entry.get("path", Variant()) == path) {
			info.class_name = entry["class"].operator StringName();
		}
	}
	return info;
}

} // namespace

bool PetScript::takes_arguments() const {
	if (!cls || !cls->attach) {
		return false;
	}
	const Taken taken = Runtime::taken(cls->attach);
	return taken.most > 0 || taken.rest != nullptr;
}

bool PetScript::_has_method(const StringName &p_method) const {
	return method(p_method) || (p_method == StringName("_init") && takes_arguments());
}

Dictionary PetScript::_get_method_info(const StringName &p_method) const {
	if (const Method *found = method(p_method)) {
		return method_info(p_method, *found);
	}
	if (p_method != StringName("_init") || !takes_arguments()) {
		return Dictionary();
	}
	// It is `new` that the host can call, on the script and without an object, and so it has that
	// name. GDScript does not look at it for a call. By the name `_init` it would take `x._init`, of
	// an object x, to be a method that can be read (modules/gdscript/gdscript_analyzer.cpp:3739-3741,
	// 4361-4368, 6069-6076; 6b1d992).
	Method made = method_of(*cls, "_init", cls->attach);
	made.result = made_by(*this);
	return method_info("new", made, METHOD_FLAGS_DEFAULT | METHOD_FLAG_STATIC);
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

TypedArray<Dictionary> PetScript::_get_script_signal_list() const {
	TypedArray<Dictionary> list;
	for (const KeyValue<StringName, ReflectedSignal> &s : signals) {
		MethodInfo info(s.key);
		for (const PropertyInfo &param : s.value.params) {
			info.arguments.push_back(param);
		}
		list.push_back(Dictionary(info));
	}
	return list;
}

TypedArray<Dictionary> PetScript::_get_script_property_list() const {
#ifdef TOOLS_ENABLED
	if (inspector) {
		return inspector->properties();
	}
#endif
	TypedArray<Dictionary> list;
	for (const PropertyInfo &info : shown) {
		list.push_back(Dictionary(info));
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

#ifdef TOOLS_ENABLED
// A selection exports only the extensions among its dependencies
// (6b1d992 editor/export/editor_export_platform.cpp:674-692,1840-1888).
PackedStringArray PetLoader::_get_dependencies(const String &, bool p_add_types) const {
	std::call_once(located, [this]() {
		for (const String &path : GDExtensionManager::get_singleton()->get_loaded_extensions()) {
			Ref<ConfigFile> config;
			config.instantiate();
			if (config->load(path) == OK && String(config->get_value("configuration", "entry_symbol", String())) == "petrichor_library_init") {
				extension_path = path;
				break;
			}
		}
	});
	if (extension_path.is_empty()) {
		return {};
	}
	return PackedStringArray({ p_add_types ? extension_path + String("::GDExtension") : extension_path });
}
#endif

Ref<PetScript> PetScript::of_artifact(const uint8_t *p_data, size_t p_size, const String &p_origin, const std::vector<uint8_t> &p_lines, bool p_fixture) {
	// An artifact has its source's name and one letter more, in whatever case the source writes its
	// own (artifact_path).
	const String source_path = p_origin.get_extension().to_lower() == "petk" ? p_origin.left(p_origin.length() - 1) : p_origin;
	exec::LoadError error;
	const std::shared_ptr<const exec::Image> made = exec::load(p_data, p_size, Runtime::get(), true, error, p_lines, utf8_of(source_path));
	std::string why = error.detail;
	const Ref<PetScript> script = of_file(made, why);
	if (script.is_null()) {
		UtilityFunctions::push_error(vformat("%s does not load: %s", p_origin, godot_string(why)));
		return script;
	}
	for (const exec::Class *at = p_fixture ? script->cls : nullptr; at; at = at->base) {
		for (const exec::Member &m : at->members) {
			const StringName name(godot_string(m.name));
			if (!script->fixture_members.has(name)) {
				script->fixture_members.insert(name, &m);
			}
		}
	}
	return script;
}

namespace {

// The program in the file, and the table of lines beside it (exec/lines.h). False with why there is none.
bool read_artifact(const String &p_path, exec::UnitFile &r_file, std::string &r_why) {
	const PackedByteArray bytes = FileAccess::get_file_as_bytes(p_path);
	if (bytes.is_empty()) {
		r_why = "there is no " + utf8_of(p_path) + ", which the editor writes when it runs the project";
		return false;
	}
	const int64_t mark = sizeof(NO_PROGRAM) - 1;
	if (bytes.slice(0, mark).get_string_from_ascii() == String(NO_PROGRAM)) {
		r_why = utf8_of(bytes.slice(mark).get_string_from_utf8());
		return false;
	}
	r_file.artifact.assign(bytes.ptr(), bytes.ptr() + bytes.size());
	if (FileAccess::file_exists(p_path + String(".lines"))) {
		const PackedByteArray table = FileAccess::get_file_as_bytes(p_path + String(".lines"));
		r_file.lines.assign(table.ptr(), table.ptr() + table.size());
	}
	return true;
}

} // namespace

bool PetScript::read_unit(const std::string &p_path, exec::UnitFile &r_file, std::string &r_why) {
	const String source = godot_string(p_path);
	// An export has the artifact in the place of the source. Without either the script is gone,
	// even where what an earlier build wrote for it is still there.
	const bool exported = !FileAccess::file_exists(source);
	const String path = exported ? source + String("k") : artifact_path(source);
	if (exported && !FileAccess::file_exists(path)) {
		r_why = "the file is not there";
		return false;
	}
	return read_artifact(path, r_file, r_why);
}

#ifdef TOOLS_ENABLED
void PetScript::set_source(const String &p_source, const String &p_path) {
	has_source = true;
	source = p_source;
	header = read_header(p_path, p_source);
	if (!image) {
		if (!inspector) {
			ScriptExports::watch(this, p_path);
		}
		base = native_base(header);
		signals.clear();
		for (const auto &[name, params] : header.signals) {
			ReflectedSignal signal;
			for (const auto &param : params) {
				signal.params.emplace_back(Variant::NIL, param, PROPERTY_HINT_NONE, "", PROPERTY_USAGE_NIL_IS_VARIANT);
			}
			signals.insert(name, signal);
		}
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
	return cls ? !cls->can_instantiate : header.is_abstract;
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
	return cls && !cls->can_instantiate;
}
#endif

// The editor opens the source of a .pet. A game loads its artifact (build.h).
Variant PetLoader::_load(const String &p_path, const String &p_original_path, bool p_use_sub_threads, int32_t p_cache_mode) const {
#ifdef TOOLS_ENABLED
	if (Engine::get_singleton()->is_editor_hint() && p_path.get_extension().to_lower() == "pet") {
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
	Ref<PetScript> script;
	std::string why;
	exec::UnitFile file;
	// An export has the artifact in the place of the source, and `p_path` is that file then
	// (core/io/resource_loader.cpp:538-541; 6b1d992). It is the project's script all the same.
	if (p_original_path.get_extension().to_lower() == "pet") {
		script = PetScript::of_path(p_original_path, why);
	} else if (read_artifact(p_path, file, why)) {
		script = PetScript::of_artifact(file.artifact.data(), file.artifact.size(), p_original_path, file.lines);
	}
	if (script.is_null()) {
		if (!why.empty()) {
			UtilityFunctions::push_error(vformat("%s does not run: %s", p_original_path, godot_string(why)));
		}
		// A script that cannot run is a script without instances, as in GDScript
		// (modules/gdscript/gdscript_resource_format.cpp:42-60; 6b1d992). Without any, the scene
		// that names it would not load, with all that is in it.
		script.instantiate();
	}
	return script;
}

#ifdef TOOLS_ENABLED
Error PetSaver::_save(const Ref<Resource> &p_resource, const String &p_path, uint32_t) {
	const Ref<PetScript> script = p_resource;
	ERR_FAIL_COND_V(script.is_null() || !script->has_source, ERR_INVALID_PARAMETER);
	const Ref<FileAccess> file = FileAccess::open(p_path, FileAccess::WRITE);
	if (file.is_null()) {
		return FileAccess::get_open_error();
	}
	if (!file->store_string(script->source)) {
		return ERR_CANT_CREATE;
	}
	file->close();
	EditorProject::files_changed();
	return OK;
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
