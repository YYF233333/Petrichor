#include "adapter/editor/inspector.h"

#ifdef TOOLS_ENABLED
#include "adapter/editor/scene_reader.h"
#include "adapter/export_info.h"
#include "adapter/load.h"
#include "adapter/pet_language.h"
#include "adapter/pet_script.h"
#include "adapter/text.h"
#include "library/item.h"
#include "ops/ops.h"

#include <godot_cpp/classes/class_db_singleton.hpp>
#include <godot_cpp/classes/editor_interface.hpp>
#include <godot_cpp/classes/editor_undo_redo_manager.hpp>
#include <godot_cpp/classes/file_access.hpp>
#include <godot_cpp/classes/node.hpp>
#include <godot_cpp/classes/os.hpp>
#include <godot_cpp/classes/packed_scene.hpp>
#include <godot_cpp/classes/scene_state.hpp>
#include <godot_cpp/classes/scene_tree.hpp>
#include <godot_cpp/classes/undo_redo.hpp>
#include <godot_cpp/classes/weak_ref.hpp>
#include <godot_cpp/variant/utility_functions.hpp>

#include <algorithm>
#include <atomic>
#include <map>
#include <mutex>
#include <utility>

using namespace godot;

namespace petrichor {

namespace front = compiler::front;
namespace wire = compiler::front::wire;

namespace {

std::mutex watching;
std::vector<Ref<WeakRef>> scripts;
std::map<std::string, std::shared_ptr<const InspectorTable>> published;
std::map<std::string, std::shared_ptr<ScriptExports>> inner_scripts;
std::atomic<bool> requested_check{ false };

Variant construct(Variant::Type p_kind, const std::vector<Variant> &p_args = {}) {
	std::vector<GDExtensionConstVariantPtr> args;
	for (const Variant &arg : p_args) {
		args.push_back(&arg);
	}
	Variant value;
	GDExtensionCallError error;
	gdextension_interface::variant_construct(GDExtensionVariantType(p_kind), value._native_ptr(), args.data(), int32_t(args.size()), &error);
	return value;
}

struct ExportType {
	library::Tag tag;
	bool optional = false;
	std::optional<std::vector<int64_t>> cases;
	std::optional<HashSet<String>> concrete;
	std::vector<ExportType> items;

	Variant::Type kind() const {
		return optional && tag.type != Variant::OBJECT ? Variant::NIL : Variant::Type(tag.type);
	}

	ContainerShape shape() const {
		ContainerShape tags;
		for (const auto *type = this; !type->items.empty(); type = &type->items.back()) {
			const bool array = type->items.size() == 1;
			tags.push_back({ array ? library::Tag() : type->items.front().tag, type->items.back().tag, array });
		}
		return tags;
	}

	bool restore_tags() const {
		return !items.empty() && (optional || !items.back().items.empty());
	}
};

bool accepts(const ExportType &p_type, Variant &r_value) {
	if (r_value.get_type() == Variant::NIL || (r_value.get_type() == Variant::OBJECT && !*library::payload(r_value))) {
		r_value = Variant();
		return p_type.optional || p_type.tag.type == Variant::NIL;
	}
	if (library::is_gone(r_value)) {
		return false;
	}
	if (p_type.tag.script.booleanize()) {
		const Object *object = r_value.get_type() == Variant::OBJECT ? static_cast<Object *>(r_value) : nullptr;
		const Ref<PetScript> attached = object ? object->get_script() : Variant();
		if (attached.is_null()) {
			return false;
		}
		return p_type.concrete ? p_type.concrete->has(attached->get_path()) : attached->_inherits_script(p_type.tag.script);
	}
	if (!library::receive(p_type.tag, r_value)) {
		return false;
	}
	if (p_type.cases) {
		const auto &numbers = *p_type.cases;
		return std::find(numbers.begin(), numbers.end(), int64_t(r_value)) != numbers.end();
	}
	if (p_type.items.empty()) {
		return true;
	}
	const ExportType &first = p_type.items[0];
	if (p_type.tag.type == Variant::ARRAY) {
		const Array array = r_value;
		if (!array.is_same_typed(array_of(first.tag))) {
			return false;
		}
		for (Variant item : array) {
			if (!accepts(first, item)) {
				return false;
			}
		}
	} else {
		const ExportType &second = p_type.items[1];
		if (!Dictionary(r_value).is_same_typed(dictionary_of(first.tag, second.tag))) {
			return false;
		}
		const library::Entries entries(r_value);
		for (int64_t i = 0; i < entries.size; ++i) {
			Variant key = entries.key(i), value = entries.value(i);
			if (!accepts(first, key) || !accepts(second, value)) {
				return false;
			}
		}
	}
	return true;
}

bool node_tag(const library::Tag &p_tag) {
	return p_tag.type == Variant::OBJECT && ClassDBSingleton::get_singleton()->is_parent_class(p_tag.class_name, "Node");
}

Variant resolved(Node *p_node, const Variant &p_value) {
	return p_value.get_type() == Variant::NODE_PATH ? Variant(p_node->get_node_or_null(p_value)) : p_value;
}

Variant copy_default(const Variant &p_value) {
	return p_value.get_type() == Variant::ARRAY || p_value.get_type() == Variant::DICTIONARY ? p_value.duplicate(true) : p_value;
}

struct Leaf {
	ExportType type;
	bool known;
	Variant value;

	Variant initial() const { return copy_default(value); }

	bool node_dictionary() const {
		return type.items.size() == 2 && (node_tag(type.items[0].tag) || node_tag(type.items[1].tag));
	}

	// If a scene preceded the table, supply the same target tags as get()
	// would have given it (6b1d992 scene/resources/packed_scene.cpp:526-560).
	bool receive(Variant &r_value, Node *p_paths = nullptr) const {
		if (p_paths && type.items.size() == 2 && r_value.get_type() == Variant::DICTIONARY) {
			const bool key = node_tag(type.items[0].tag), item = node_tag(type.items[1].tag);
			const library::Entries entries(r_value);
			Dictionary moved;
			for (int64_t i = 0; i < entries.size; ++i) {
				moved[key ? resolved(p_paths, entries.key(i)) : entries.key(i)] = item ? resolved(p_paths, entries.value(i)) : entries.value(i);
			}
			r_value = moved;
		} else if (p_paths && type.items.size() == 1 && r_value.get_type() == Variant::ARRAY && node_tag(type.items[0].tag)) {
			Array moved;
			for (const Variant &item : Array(r_value)) {
				moved.push_back(resolved(p_paths, item));
			}
			r_value = moved;
		} else if (p_paths && node_tag(type.tag)) {
			r_value = resolved(p_paths, r_value);
		}
		if (value.get_type() == r_value.get_type()) {
			if (value.get_type() == Variant::ARRAY) {
				convert<Array>(r_value);
			} else if (value.get_type() == Variant::DICTIONARY) {
				convert<Dictionary>(r_value);
			}
		}
		return accepts(type, r_value);
	}

	template <typename Container>
	void convert(Variant &r_value) const {
		Container target = value;
		Container source = r_value;
		if (!target.is_same_typed(source)) {
			target = target.duplicate();
			target.clear();
			target.assign(source);
			r_value = target;
		}
	}
};

} // namespace

struct InspectorTable {
	Ref<Script> parent;
	std::vector<PropertyInfo> shown;
	HashMap<StringName, Leaf> leaves;
	// The script default query has no receiver (6b1d992 scene/property_utils.cpp:154-168).
	// On names shared with a native property, only the instance knows which default applies.
	mutable HashSet<StringName> native;

	bool same_as(const InspectorTable &p_other) const {
		if (shown.size() != p_other.shown.size() || leaves.size() != p_other.leaves.size() || parent != p_other.parent) {
			return false;
		}
		for (size_t i = 0; i < shown.size(); ++i) {
			if (Dictionary(shown[i]) != Dictionary(p_other.shown[i])) {
				return false;
			}
		}
		for (const auto &p : leaves) {
			const Leaf *other = p_other.leaves.getptr(p.key);
			if (!other || p.value.known != other->known || p.value.value != other->value || p.value.type.tag.type != other->type.tag.type) {
				return false;
			}
		}
		return true;
	}

	bool shared_default(const StringName &p_name) const {
		std::lock_guard<std::mutex> lock(watching);
		return !native.has(p_name);
	}
};

namespace {

struct Reader {
	const std::vector<front::CheckedScript> &files;
	const compiler::base::NameTable &names;

	const front::ExportClass *find(wire::DeclId p_decl) const {
		if (p_decl.file && p_decl.file <= files.size()) {
			for (const auto &cls : files[p_decl.file - 1].classes) {
				if (cls.decl == p_decl) {
					return &cls;
				}
			}
		}
		return nullptr;
	}

	std::string key(const front::ExportClass &p_class) const {
		const auto &path = files[p_class.decl.file - 1].path;
		return p_class.inner.empty() ? path : path + "::" + p_class.inner;
	}

	const front::ExportClass *parent(const front::ExportClass &p_class) const {
		const auto *base = p_class.parent ? p_class.parent->if_is<wire::ClassRef::Script>() : nullptr;
		return base ? find(base->decl) : nullptr;
	}

	Ref<Script> script(wire::DeclId p_decl) const {
		const auto *cls = find(p_decl);
		if (!p_decl.file || p_decl.file > files.size()) {
			return {};
		}
		if (!cls || cls->inner.empty()) {
			return load_resource(godot_string(files[p_decl.file - 1].path));
		}
		auto &data = inner_scripts[key(*cls)];
		if (!data) {
			data = std::make_shared<ScriptExports>();
			requested_check = true;
			Ref<PetScript> nested;
			nested.instantiate();
			nested->inspector = data;
			data->inner = nested;
		}
		for (const auto *base = cls; base && base->parent; base = parent(*base)) {
			if (const auto *engine = base->parent->if_is<wire::ClassRef::Engine>()) {
				static_cast<PetScript *>(data->inner.ptr())->base = godot_string(names.text(names.at(engine->name)));
			}
		}
		return data->inner;
	}

	ExportType type(const wire::View &p_type) const {
		using V = wire::View;
		ExportType out;
		if (const auto *option = p_type.if_is<V::Option>()) {
			out = type(*option->t);
			out.optional = true;
		} else if (const auto *builtin = p_type.if_is<V::Builtin>()) {
			out.tag.type = compiler::engine::variant_kind(builtin->b);
		} else if (const auto *cls = p_type.if_is<V::Cls>()) {
			out.tag.type = Variant::OBJECT;
			if (const auto *engine = cls->c.if_is<wire::ClassRef::Engine>()) {
				out.tag.class_name = godot_string(names.text(names.at(engine->name)));
			} else {
				const Ref<Script> target = script(cls->c.if_is<wire::ClassRef::Script>()->decl);
				if (target.is_valid()) {
					out.tag.class_name = target->get_instance_base_type();
					out.tag.script = target;
					if (!cls->args.empty()) {
						auto &concrete = out.concrete.emplace();
						for (const auto &file : files) {
							if (file.classes.empty()) {
								continue;
							}
							const auto &bases = file.classes.front().generic_bases;
							if (std::find(bases.begin(), bases.end(), p_type) != bases.end()) {
								concrete.insert(godot_string(file.path));
							}
						}
					}
				}
			}
		} else if (p_type.if_is<V::PackedScene>()) {
			out.tag.type = Variant::OBJECT;
			out.tag.class_name = "PackedScene";
		} else if (const auto *e = p_type.if_is<V::Enum>()) {
			out.tag.type = Variant::INT;
			if (const auto *own = e->e.if_is<wire::EnumRef::Script>(); own && own->decl.file) {
				for (const auto &numbered : files[own->decl.file - 1].enums) {
					if (numbered.decl == own->decl) {
						out.cases = numbered.cases;
						break;
					}
				}
			}
		} else if (const auto *array = p_type.if_is<V::Array>()) {
			out.tag.type = Variant::ARRAY;
			out.items = { type(*array->elem) };
		} else if (const auto *dict = p_type.if_is<V::Dict>()) {
			out.tag.type = Variant::DICTIONARY;
			out.items = { type(*dict->key), type(*dict->val) };
		}
		return out;
	}

	Variant value(const wire::ConstVal &p_value) const {
		using C = wire::ConstVal;
		if (const auto *x = p_value.if_is<C::Some>()) {
			return value(*x->v);
		}
		if (const auto *x = p_value.if_is<C::Bool>()) {
			return x->b;
		}
		if (const auto *x = p_value.if_is<C::Int>()) {
			return x->n;
		}
		if (const auto *x = p_value.if_is<C::Float>()) {
			return ops::float_of(x->bits);
		}
		if (const auto *x = p_value.if_is<C::Enum>()) {
			return x->n;
		}
		if (const auto *x = p_value.if_is<C::String>()) {
			return godot_string(x->s);
		}
		if (const auto *x = p_value.if_is<C::StringName>()) {
			return StringName(godot_string(x->s));
		}
		if (const auto *x = p_value.if_is<C::NodePath>()) {
			return NodePath(godot_string(x->s));
		}
		if (const auto *x = p_value.if_is<C::Preload>()) {
			return load_resource(godot_string(x->path));
		}
		if (const auto *x = p_value.if_is<C::Array>()) {
			Array array = x->of ? array_of(type(*x->of).tag) : Array();
			for (const auto &item : x->vs) {
				array.push_back(value(item));
			}
			return array;
		}
		if (const auto *x = p_value.if_is<C::Dict>()) {
			Dictionary dict = x->of ? dictionary_of(type(x->of->first).tag, type(x->of->second).tag) : Dictionary();
			for (const auto &[key, item] : x->kvs) {
				dict[value(key)] = value(item);
			}
			return dict;
		}
		if (const auto *x = p_value.if_is<C::Parts>()) {
			const auto kind = Variant::Type(compiler::engine::variant_kind(x->t));
			std::vector<Variant> parts;
			for (const auto &part : x->vs) {
				parts.push_back(value(part));
			}
			if (library::is_packed(kind)) {
				Array items;
				for (const auto &part : parts) {
					items.push_back(part);
				}
				return construct(kind, { items });
			}
			return construct(kind, parts);
		}
		return Variant();
	}

	std::shared_ptr<InspectorTable> read(const front::ExportClass &p_class) const {
		auto table = std::make_shared<InspectorTable>();
		if (const auto *base = parent(p_class)) {
			table->parent = script(base->decl);
		}
		for (const auto *cls = &p_class; cls; cls = parent(*cls)) {
			if (cls->parent && cls->parent->if_is<wire::ClassRef::Script>() && !parent(*cls)) {
				return nullptr;
			}
		}
		for (const auto &row : p_class.properties) {
			if (row.type.if_is<wire::View::Void>() && !export_heading(row.usage)) {
				continue;
			}
			const StringName name(godot_string(row.name));
			ExportType field = type(row.type);
			table->shown.push_back(export_info(row, godot_string, name, field.kind(), field.tag.class_name, field.optional));
			if (export_heading(row.usage)) {
				continue;
			}
			const auto kind = field.kind();
			Variant empty;
			if (field.items.size() == 1) {
				empty = array_of(field.items[0].tag);
			} else if (field.items.size() == 2) {
				empty = dictionary_of(field.items[0].tag, field.items[1].tag);
			} else if (kind != Variant::OBJECT) {
				empty = construct(kind);
			}
			Leaf leaf{ std::move(field), false, empty };
			if (!row.initial.if_is<wire::ConstVal::Later>()) {
				Variant initial = value(row.initial);
				if (leaf.type.items.empty() ? accepts(leaf.type, initial) : leaf.receive(initial)) {
					leaf.value = initial;
					leaf.known = true;
				}
			}
			table->leaves.insert(name, std::move(leaf));
		}
		return table;
	}
};

} // namespace

void ScriptExports::watch(PetScript *p_script, const String &p_path) {
	p_script->inspector = std::make_shared<ScriptExports>();
	Ref<WeakRef> resource = UtilityFunctions::weakref(p_script);
	std::lock_guard<std::mutex> lock(watching);
	scripts.push_back(resource);
	if (auto found = published.find(utf8_of(p_path)); found != published.end()) {
		p_script->inspector->table = found->second;
	} else {
		requested_check = true;
	}
}

bool ScriptExports::requested() {
	return requested_check.exchange(false);
}

// The file dock moves a resource without setting its source again
// (6b1d992 editor/docks/filesystem_dock.cpp:1666-1683).
static std::multimap<std::string, std::shared_ptr<ScriptExports>> live_scripts(bool p_new_only) {
	std::multimap<std::string, std::shared_ptr<ScriptExports>> loaded;
	std::vector<Ref<WeakRef>> refs;
	{
		std::lock_guard<std::mutex> lock(watching);
		refs.swap(scripts);
	}
	refs.erase(std::remove_if(refs.begin(), refs.end(), [&](const Ref<WeakRef> &ref) {
		const Ref<PetScript> script = ref->get_ref();
		if (script.is_null()) {
			return true;
		}
		if (!p_new_only || !script->inspector->table) {
			loaded.emplace(utf8_of(script->get_path()), script->inspector);
		}
		return false;
	}),
			refs.end());
	{
		std::lock_guard<std::mutex> lock(watching);
		scripts.insert(scripts.end(), refs.begin(), refs.end());
	}
	for (const auto &entry : inner_scripts) {
		if (!p_new_only || !entry.second->table) {
			loaded.insert(entry);
		}
	}
	return loaded;
}

void ScriptExports::publish(const front::CheckAnswer &p_answer, const compiler::base::NameTable &p_names, bool p_new_only) {
	const auto loaded = live_scripts(p_new_only);
	const Reader reader{ p_answer.scripts, p_names };
	std::map<std::string, std::shared_ptr<const InspectorTable>> tables;
	for (const auto &file : reader.files) {
		for (const auto &cls : file.classes) {
			const auto path = reader.key(cls);
			if (loaded.count(path)) {
				tables[path] = reader.read(cls);
			}
		}
	}
	std::vector<uint64_t> changed;
	for (const auto &[path, script] : loaded) {
		const auto &next = tables[path];
		auto previous = std::atomic_exchange(&script->table, next);
		if (previous == next || (previous && next && previous->same_as(*next))) {
			continue;
		}
		std::lock_guard<std::mutex> lock(watching);
		changed.insert(changed.end(), script->instances.begin(), script->instances.end());
	}
	{
		std::lock_guard<std::mutex> lock(watching);
		if (p_new_only) {
			published.merge(tables);
		} else {
			published.swap(tables);
		}
	}
	for (uint64_t id : changed) {
		if (Object *object = ObjectDB::get_instance(id)) {
			object->notify_property_list_changed();
		}
	}
}

void ScriptExports::clear() {
	const auto loaded = live_scripts(false);
	scripts.clear();
	published.clear();
	inner_scripts.clear();
	for (const auto &[path, script] : loaded) {
		script->table.reset();
		script->inner.unref();
	}
}

// Choosing a Variant type creates a bare empty container. Supply its declared
// tags in the same edit (6b1d992 editor_properties.cpp:92-99, editor_inspector.cpp:5804-5865).
void ScriptExports::container_edit(EditorUndoRedoManager *p_history, Object *p_object, const String &p_name, const Variant &p_value) {
	const bool array = p_value.get_type() == Variant::ARRAY && Array(p_value).is_empty() && !Array(p_value).is_typed();
	const bool dict = p_value.get_type() == Variant::DICTIONARY && Dictionary(p_value).is_empty() && !Dictionary(p_value).is_typed();
	if (!array && !dict) {
		return;
	}
	const Ref<PetScript> script = p_object->get_script();
	if (script.is_null() || !script->inspector) {
		return;
	}
	auto current = std::atomic_load(&script->inspector->table);
	const Leaf *field = current ? current->leaves.getptr(p_name) : nullptr;
	if (!field || !field->type.optional || !current->shared_default(p_name)) {
		return;
	}
	const auto &items = field->type.items;
	if (array && items.size() == 1 && items[0].tag.type != Variant::NIL) {
		p_history->add_do_property(p_object, p_name, array_of(items[0].tag));
	} else if (dict && items.size() == 2) {
		p_history->add_do_property(p_object, p_name, dictionary_of(items[0].tag, items[1].tag));
	}
}

Ref<Script> ScriptExports::parent() const {
	auto current = std::atomic_load(&table);
	return current ? current->parent : Ref<Script>();
}

TypedArray<Dictionary> ScriptExports::properties() const {
	TypedArray<Dictionary> rows;
	if (auto current = std::atomic_load(&table)) {
		for (const PropertyInfo &info : current->shown) {
			rows.push_back(Dictionary(info));
		}
	}
	return rows;
}

bool ScriptExports::initial(const StringName &p_name, Variant *r_value) const {
	auto current = std::atomic_load(&table);
	const Leaf *leaf = current ? current->leaves.getptr(p_name) : nullptr;
	if (!leaf || !leaf->known || !current->shared_default(p_name)) {
		return false;
	}
	if (r_value) {
		*r_value = leaf->initial();
	}
	return true;
}

bool ScriptExports::restore_tags(const StringName &p_name) const {
	const auto current = std::atomic_load(&table);
	const Leaf *field = current ? current->leaves.getptr(p_name) : nullptr;
	return !current || (field && field->type.restore_tags());
}

namespace {

struct SceneLayer {
	Ref<SceneState> state;
	int32_t index;
};

constexpr const char *VERSION = ":pet/undo";

struct Placeholder {
	Object *owner;
	Ref<PetScript> script;
	std::shared_ptr<const InspectorTable> table;
	HashSet<StringName> clashes;
	HashSet<StringName> deferred;
	bool pending_scene = false;
	std::vector<SceneLayer> layers;
	HashMap<StringName, Variant> filled;
	HashSet<StringName> restoring;
	PackedStringArray containers;
	std::vector<PropertyInfo> listing;
	uint64_t history = 0;
	uint64_t version = 0;
	std::vector<StringName> started;
	std::map<uint64_t, std::vector<StringName>> first_fills;

	Placeholder(Object *p_owner, const PetScript *p_script) :
			owner(p_owner), script(Ref<PetScript>(const_cast<PetScript *>(p_script))) {
		if (const auto *node = Object::cast_to<Node>(owner); node && node->is_inside_tree()) {
			read_layers();
		}
		std::lock_guard<std::mutex> lock(watching);
		script->inspector->instances.insert(owner->get_instance_id());
	}

	~Placeholder() {
		forget_history();
		std::lock_guard<std::mutex> lock(watching);
		script->inspector->instances.erase(owner->get_instance_id());
	}

	Callable version_change() const {
		return Callable(owner, "set").bind(StringName(VERSION), history);
	}

	void forget_history() {
		if (history) {
			if (Object *undo = ObjectDB::get_instance(history)) {
				undo->disconnect("version_changed", version_change());
			}
			first_fills.clear();
		}
	}

	// MultiNodeEdit records only get(name), with no linked undo properties.
	// Track the missing bit on the same history (6b1d992 editor/inspector/multi_node_edit.cpp:106,
	// core/object/undo_redo.cpp:81-83,320-330,433-436).
	void track_edit(const StringName &p_name) {
		const auto *os = OS::get_singleton();
		if (os->get_thread_caller_id() != os->get_main_thread_id() || !EditorInterface::get_singleton()) {
			return;
		}
		EditorUndoRedoManager *manager = EditorInterface::get_singleton()->get_editor_undo_redo();
		if (!manager->is_committing_action()) {
			return;
		}
		UndoRedo *undo = manager->get_history_undo_redo(manager->get_object_history_id(owner));
		if (!undo || !undo->is_committing_action()) {
			return;
		}
		if (history != undo->get_instance_id()) {
			forget_history();
			history = undo->get_instance_id();
			version = undo->get_version();
			undo->connect("version_changed", version_change());
		}
		// Observe even the edit that clears a stored value. A merged refill
		// keeps that edit's original undo, and ends on the same version.
		if (!filled.has(p_name)) {
			started.push_back(p_name);
		}
	}

	void version_changed(UndoRedo *p_undo) {
		const uint64_t now = p_undo->get_version();
		if (p_undo->is_committing_action()) {
			if (now > version) {
				first_fills.erase(first_fills.lower_bound(version), first_fills.end());
				if (!started.empty()) {
					first_fills[version] = std::move(started);
				}
			}
			started.clear();
		} else if (now < version) {
			if (auto before = first_fills.find(now); before != first_fills.end()) {
				for (const StringName &key : before->second) {
					filled.erase(key);
				}
			}
		}
		version = now;
	}

	// Keep the ancestors from instantiation. At save time the editor has replaced the
	// edited scene's state and its variants are not yet populated (6b1d992
	// editor/editor_node.cpp:2565-2579, scene/resources/packed_scene.cpp:1434-1467).
	void read_layers(bool p_cached = true) {
		layers.clear();
		Node *node = Object::cast_to<Node>(owner);
		Node *edited = node && node->is_inside_tree() ? node->get_tree()->get_edited_scene_root() : nullptr;
		const StringName name = node ? node->get_name() : StringName();
		std::vector<Node *> owners;
		for (Node *at = node; at; at = at->get_owner()) {
			if (!at->get_scene_file_path().is_empty()) {
				owners.push_back(at);
			}
		}
		// Outermost overrides first, as in scene/property_utils.cpp:238-282.
		for (auto it = owners.rbegin(); it != owners.rend(); ++it) {
			Node *at = *it;
			const String path = at->get_scene_file_path();
			Ref<PackedScene> scene;
			if (p_cached) {
				scene = ResourceLoader::get_singleton()->call("get_cached_ref", path);
			}
			if (scene.is_null() && FileAccess::file_exists(path)) {
				scene = ResourceLoader::get_singleton()->call("load", path, "PackedScene", ResourceLoader::CACHE_MODE_IGNORE);
			}
			// New instances enter the tree before set_owner (editor/docks/scene_tree_dock.cpp:421-425).
			const bool instance = at->get_owner() || (edited && edited->is_ancestor_of(at));
			for (bool own = !instance; scene.is_valid(); own = false) {
				const Ref<SceneState> state = scene->get_state();
				if (!state->get_node_count()) {
					break;
				}
				for (int32_t i = 0; (!own || pending_scene) && i < state->get_node_count(); ++i) {
					// The root can have another name in the scene around it. SceneState may prefix a
					// descendant with "./" (packed_scene.cpp:2106-2135).
					if ((i && state->get_node_name(i) != name) || at->get_node_or_null(state->get_node_path(i)) != node) {
						continue;
					}
					if (pending_scene) {
						read_deferred(scene, i, deferred);
					}
					if (!own) {
						layers.push_back({ state, i });
					}
					break;
				}
				scene = state->get_node_instance(0);
			}
		}
		pending_scene = false;
	}

	// A detached subtree may be queried for the first time during pack().
	void resolve_pending() {
		if (pending_scene) {
			read_layers(false);
		}
	}

	bool inherited(const StringName &p_name, const Leaf &p_field, Variant *r_value = nullptr) const {
		for (const auto &[state, i] : layers) {
			HashSet<StringName> names;
			for (int32_t j = 0; j < state->get_node_property_count(i); ++j) {
				const StringName name = state->get_node_property_name(i, j);
				if (p_field.type.restore_tags() && name == StringName(STORED_CONTAINERS)) {
					read_storage(state->get_node_property_value(i, j), names);
				}
				if (name != p_name) {
					continue;
				}
				Variant value = copy_default(state->get_node_property_value(i, j));
				if (names.has(p_name)) {
					restore_container(p_field.type.shape(), value);
				}
				if (p_field.receive(value, Object::cast_to<Node>(owner))) {
					if (r_value) {
						*r_value = value;
					}
					return true;
				}
				break;
			}
		}
		return false;
	}

	void refresh() {
		auto next = std::atomic_load(&script->inspector->table);
		if (next == table) {
			return;
		}
		resolve_pending();
		if (table) {
			for (const auto &p : filled) {
				const auto *field = leaf(p.key);
				if (field && std::any_of(field->type.items.begin(), field->type.items.end(), [](const ExportType &item) { return node_tag(item.tag); })) {
					deferred.insert(p.key);
				}
			}
		}
		table = std::move(next);
		clashes.clear();
		if (!table) {
			return;
		}
		const StringName cls = owner->get_class();
		const bool derived = cls != script->base;
		const auto native = derived ? native_properties(cls) : HashSet<StringName>();
		for (const auto &row : table->leaves) {
			if (derived && native_member(cls, native, row.key)) {
				clashes.insert(row.key);
				std::lock_guard<std::mutex> lock(watching);
				table->native.insert(row.key);
			} else if (Variant *saved = filled.getptr(row.key)) {
				if (restoring.erase(row.key)) {
					restore_container(row.value.type.shape(), *saved);
				}
				if (!row.value.receive(*saved, deferred.has(row.key) ? Object::cast_to<Node>(owner) : nullptr)) {
					withdraw(row.key, row.value);
				}
			}
		}
	}

	const Leaf *leaf(const StringName &p_name) const {
		return table && !clashes.has(p_name) ? table->leaves.getptr(p_name) : nullptr;
	}

	void withdraw(const StringName &p_name, const Leaf &p_field) {
		const bool had = filled.erase(p_name);
		// The base scene's value stands as it does once the scene is instantiated, so that a copy
		// of the node, or an instance made local, keeps it.
		if (Variant base; inherited(p_name, p_field, &base)) {
			filled.insert(p_name, base);
		} else if (had && layers.empty()) {
			// PackedScene applies overrides before the node has its final owners and path.
			const auto *node = Object::cast_to<Node>(owner);
			pending_scene |= node && !node->is_inside_tree();
		}
	}

	bool get(const StringName &p_name, Variant &r_value) {
		if (p_name == StringName(STORED_CONTAINERS)) {
			r_value = String(",").join(containers);
			return true;
		}
		if (const Leaf *field = leaf(p_name)) {
			if (Variant *saved = filled.getptr(p_name)) {
				if (accepts(field->type, *saved)) {
					r_value = *saved;
					return true;
				}
				withdraw(p_name, *field);
			}
			resolve_pending();
			if (!inherited(p_name, *field, &r_value)) {
				r_value = field->initial();
			}
			return true;
		}
		return false;
	}

	bool set(const StringName &p_name, Variant p_value) {
		if (p_name == StringName(STORED_CONTAINERS)) {
			read_storage(p_value, restoring);
			return true;
		}
		if (const Leaf *field = leaf(p_name)) {
			if (restoring.erase(p_name)) {
				restore_container(field->type.shape(), p_value);
			}
			Node *node = Object::cast_to<Node>(owner);
			if (!node || node->is_inside_tree()) {
				track_edit(p_name);
			}
			const bool cleared = p_value.get_type() == Variant::RID && !field->known;
			if (cleared || !accepts(field->type, p_value)) {
				// Any other value that does not fit changes nothing, as in the game (§6.5.2).
				if (cleared || p_value.get_type() == Variant::NIL) {
					withdraw(p_name, *field);
				}
			} else if (field->known && p_value == field->value && (!node || (node->is_inside_tree() && !inherited(p_name, *field)))) {
				filled.erase(p_name);
			} else {
				filled.insert(p_name, p_value);
			}
			return true;
		}
		if (history && p_name == StringName(VERSION) && uint64_t(p_value) == history) {
			version_changed(Object::cast_to<UndoRedo>(ObjectDB::get_instance(history)));
			return true;
		}
		return false;
	}

	bool stored(const StringName &p_name, const Leaf &p_field, const Variant &p_value) const {
		Node *node = Object::cast_to<Node>(owner);
		// PropertyUtils resolves node arrays but treats a whole dictionary as one
		// path (6b1d992 scene/property_utils.cpp:118-141).
		if (node && node->is_inside_tree() && p_field.node_dictionary()) {
			Variant base;
			if (inherited(p_name, p_field, &base)) {
				return base != p_value;
			}
		}
		if (!p_field.known || p_field.value != p_value) {
			return true;
		}
		return node && (table->shared_default(p_name) || inherited(p_name, p_field));
	}

	void list() {
		resolve_pending();
		listing.clear();
		containers.clear();
		if (table) {
			for (auto info : table->shown) {
				if (!export_heading(info.usage)) {
					const Leaf *field = leaf(info.name);
					if (!field) {
						continue;
					}
					const Variant *saved = filled.getptr(info.name);
					if (!saved || !stored(info.name, *field, *saved)) {
						info.usage &= ~PROPERTY_USAGE_STORAGE;
					} else if ((info.usage & PROPERTY_USAGE_STORAGE) && saved->get_type() != Variant::NIL && field->type.restore_tags()) {
						containers.push_back(String(info.name));
					}
				}
				listing.push_back(info);
			}
		}
		for (const auto &p : filled) {
			if (!leaf(p.key)) {
				if (p.value.get_type() == Variant::ARRAY || p.value.get_type() == Variant::DICTIONARY) {
					containers.push_back(String(p.key));
				}
				const bool node = p.value.get_type() == Variant::OBJECT && !library::is_gone(p.value) && Object::cast_to<Node>(p.value);
				PropertyInfo info(p.value.get_type(), p.key, node ? PROPERTY_HINT_NODE_TYPE : PROPERTY_HINT_NONE, "",
						PROPERTY_USAGE_STORAGE | PROPERTY_USAGE_SCRIPT_VARIABLE);
				if (deferred.has(p.key) && (info.type == Variant::ARRAY || info.type == Variant::DICTIONARY)) {
					// Packing passes paths through and turns any remaining nodes back into paths.
					info.hint = PROPERTY_HINT_TYPE_STRING;
					info.hint_string = info.type == Variant::ARRAY ? "24/34:Node" : "24/34:Node;24/34:Node";
				}
				listing.push_back(info);
			}
		}
		if (!containers.is_empty()) {
			listing.insert(listing.begin(), storage_info());
		}
	}

	bool revert(const StringName &p_name, Variant *r_value = nullptr) const {
		const Leaf *field = leaf(p_name);
		if (!field || !filled.has(p_name)) {
			return false;
		}
		const bool shared = field->known && table->shared_default(p_name);
		const bool dictionary = field->node_dictionary();
		if ((dictionary || !shared) && inherited(p_name, *field, r_value)) {
			return dictionary;
		}
		if (shared) {
			return false;
		}
		if (r_value) {
			// Even an explicit NIL must compare unequal to the revert action (editor_inspector.cpp:941-946).
			*r_value = field->known ? field->initial() : Variant(RID());
		}
		return true;
	}
};

Placeholder &self(GDExtensionScriptInstanceDataPtr p_data) {
	auto &instance = *static_cast<Placeholder *>(p_data);
	instance.refresh();
	return instance;
}

const StringName &name_of(GDExtensionConstStringNamePtr p_name) {
	return *static_cast<const StringName *>(p_name);
}

GDExtensionScriptInstanceInfo3 placeholder_info() {
	GDExtensionScriptInstanceInfo3 info = {};
	info.get_owner_func = [](void *p) { return static_cast<Placeholder *>(p)->owner->_owner; };
	info.get_script_func = [](void *p) { return static_cast<Placeholder *>(p)->script->_owner; };
	info.get_language_func = [](void *) { return PetLanguage::get_singleton()->_owner; };
	info.refcount_decremented_func = [](void *) -> GDExtensionBool { return true; };
	info.is_placeholder_func = [](void *) -> GDExtensionBool { return true; };
	info.call_func = [](void *, const void *, const void *const *, GDExtensionInt, void *, GDExtensionCallError *error) {
		*error = { GDEXTENSION_CALL_ERROR_INVALID_METHOD, 0, 0 };
	};
	info.notification_func = [](void *p, int32_t what, GDExtensionBool) {
		auto *instance = static_cast<Placeholder *>(p);
		if (what == Node::NOTIFICATION_ENTER_TREE || (what == Node::NOTIFICATION_SCENE_INSTANTIATED && instance->pending_scene)) {
			instance->read_layers();
		}
	};
	info.free_func = [](void *p) { delete static_cast<Placeholder *>(p); };
	info.get_class_category_func = [](void *, GDExtensionPropertyInfo *) -> GDExtensionBool { return false; };
	info.get_property_list_func = [](void *p, uint32_t *r_count) -> const GDExtensionPropertyInfo * {
		auto &instance = self(p);
		instance.list();
		const auto &rows = instance.listing;
		auto *result = new GDExtensionPropertyInfo[rows.size()];
		*r_count = uint32_t(rows.size());
		std::transform(rows.begin(), rows.end(), result, [](const PropertyInfo &row) { return row._to_gdextension(); });
		return result;
	};
	info.free_property_list_func = [](void *, const GDExtensionPropertyInfo *p_list, uint32_t) { delete[] p_list; };
	info.get_property_type_func = [](void *p, const void *n, GDExtensionBool *r_valid) -> GDExtensionVariantType {
		const Leaf *leaf = self(p).leaf(name_of(n));
		*r_valid = leaf != nullptr;
		return leaf ? GDExtensionVariantType(leaf->type.kind()) : GDEXTENSION_VARIANT_TYPE_NIL;
	};
	info.set_func = [](void *p, const void *n, const void *v) -> GDExtensionBool {
		return self(p).set(name_of(n), *static_cast<const Variant *>(v));
	};
	info.get_func = [](void *p, const void *n, void *v) -> GDExtensionBool {
		return self(p).get(name_of(n), *static_cast<Variant *>(v));
	};
	// Unknown keys reach the fallback only after native properties (6b1d992 core/object/object.cpp:244,321).
	info.set_fallback_func = [](void *p, const void *n, const void *v) -> GDExtensionBool {
		auto &instance = self(p);
		if (instance.clashes.has(name_of(n))) {
			return false;
		}
		const auto &value = *static_cast<const Variant *>(v);
		if (const auto *node = Object::cast_to<Node>(instance.owner); node && !node->is_inside_tree()) {
			instance.pending_scene |= value.get_type() == Variant::ARRAY || value.get_type() == Variant::DICTIONARY;
		}
		instance.filled.insert(name_of(n), value);
		return true;
	};
	info.get_fallback_func = [](void *p, const void *n, void *v) -> GDExtensionBool {
		auto &instance = self(p);
		const Variant *saved = instance.filled.getptr(name_of(n));
		if (saved) {
			*static_cast<Variant *>(v) = *saved;
			return true;
		}
		// PackedScene requires a successful read to deliver a deferred container.
		// NIL lets it start with an untyped empty array or dictionary.
		const Node *node = Object::cast_to<Node>(instance.owner);
		return node && !node->is_inside_tree();
	};
	info.property_can_revert_func = [](void *p, const void *n) -> GDExtensionBool { return self(p).revert(name_of(n)); };
	info.property_get_revert_func = [](void *p, const void *n, void *v) -> GDExtensionBool {
		return self(p).revert(name_of(n), static_cast<Variant *>(v));
	};
	return info;
}

const auto PLACEHOLDER = placeholder_info();

} // namespace

void *ScriptExports::create(Object *p_owner, const PetScript *p_script) {
	return gdextension_interface::script_instance_create3(&PLACEHOLDER, new Placeholder(p_owner, p_script));
}

} // namespace petrichor
#endif
