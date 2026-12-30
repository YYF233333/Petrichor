#include "library/handed.h"

#include "library/item.h"

#include <godot_cpp/classes/class_db_singleton.hpp>
#include <godot_cpp/classes/multiplayer_api.hpp>
#include <godot_cpp/classes/node.hpp>
#include <godot_cpp/classes/scene_tree.hpp>
#include <godot_cpp/classes/script.hpp>
#include <godot_cpp/classes/tree_item.hpp>
#include <godot_cpp/templates/hash_map.hpp>
#include <godot_cpp/variant/utility_functions.hpp>

#include <algorithm>
#include <map>
#include <mutex>
#include <optional>
#include <set>
#include <tuple>
#include <utility>

using namespace godot;

namespace petrichor::library {

namespace {

struct Names {
	const Variant callable = "callable";
	const Variant flags = "flags";
	const StringName call = "call";
	const StringName set = "set";
	const StringName free = "free";
	const HashMap<StringName, Forward> methods{
#include "ops/forwards.gen.inc"
		{ "execute", Forward::INPUTS },
	};
	// Where the name of the property stands among the arguments. The value is the next one.
	const HashMap<StringName, size_t> writes{
		{ "set", 0 },
		{ "set_deferred", 0 },
		{ "set_thread_safe", 0 },
		{ "set_deferred_thread_group", 0 },
		{ "set_indexed", 0 },
		{ "set_group", 1 },
		{ "set_group_flags", 2 },
	};
	std::mutex mutex;
	std::set<StringName> properties; // Those that `is_followed` knows.
	int64_t classes = 0;
};
std::optional<Names> names;

bool has_class(const Dictionary &p_place) {
	return int64_t(p_place["type"]) == Variant::OBJECT;
}

bool is_name(const Variant &p_value) {
	return type_of(p_value) == Variant::STRING_NAME || type_of(p_value) == Variant::STRING;
}

bool lists(const TypedArray<Dictionary> &p_members, const StringName &p_name) {
	for (const Dictionary member : p_members) {
		if (StringName(member["name"]) == p_name) {
			return true;
		}
	}
	return false;
}

bool script_method(const Object *p_object, const StringName &p_name) {
	// GDScript::has_method only looks in one class (6b1d992 modules/gdscript/gdscript.cpp:359,1971-1979).
	for (Ref<Script> script = p_object->get_script(); script.is_valid(); script = script->get_base_script()) {
		if (script->has_script_method(p_name)) {
			return true;
		}
	}
	return false;
}

// Whether the Callable leads to a method by its name. One to a function of a script can have an object and a
// name as well, but not the hash (6b1d992 core/variant/callable.cpp:253, callable_bind.cpp:35,172).
bool is_method(const Callable &p_callable, Object *p_object, const StringName &p_name) {
	return p_object && !p_name.is_empty() && (!p_callable.is_custom() || p_callable.hash() == Callable(p_object, p_name).hash());
}

// Each item keeps its ObjectID, so that also a read-only array says what it said.
void forget_pointers(const Array &p_items) {
	for (int64_t i = 0; i < p_items.size(); i++) {
		if (const Variant &item = p_items[i]; is_gone(item)) {
			const_cast<Variant &>(item) = gone_item(*payload(item));
		}
	}
}

// Whether a parameter of the engine's method has a class and `p_gone` says that it gets an object that is gone.
template <class F>
bool takes_class(const Object *p_object, const StringName &p_method, F p_gone) {
	for (const Dictionary info : ClassDBSingleton::get_singleton()->class_get_method_list(p_object->get_class())) {
		if (StringName(info["name"]) != p_method) {
			continue;
		}
		const Array places = info["args"];
		for (int64_t i = 0; i < places.size(); i++) {
			if (has_class(places[i]) && p_gone(size_t(i))) {
				return true;
			}
		}
		break;
	}
	return false;
}

// Whether some class of the engine has a property of the name that follows an object without asking
// for it. One that keeps a Ref asks (6b1d992 core/object/ref_counted.h:156-164).
bool is_followed(const StringName &p_property) {
	const std::lock_guard<std::mutex> lock(names->mutex);
	ClassDBSingleton *db = ClassDBSingleton::get_singleton();
	const PackedStringArray classes = db->get_class_list();
	if (names->classes != classes.size()) {
		names->classes = classes.size();
		names->properties.clear();
		for (const String &name : classes) {
			for (const Dictionary property : db->class_get_property_list(name, true)) {
				if (has_class(property) && !db->is_parent_class(String(property["class_name"]).get_slice(",", 0), "RefCounted")) {
					names->properties.insert(property["name"]);
				}
			}
		}
	}
	return names->properties.count(p_property);
}

} // namespace

bool sets_class(const Object *p_object, const StringName &p_property) {
	if (!p_object) {
		return false;
	}
	const Ref<Script> script = p_object->get_script();
	if (script.is_valid() && lists(script->get_script_property_list(), p_property)) {
		return false;
	}
	for (const Dictionary property : ClassDBSingleton::get_singleton()->class_get_property_list(p_object->get_class())) {
		if (StringName(property["name"]) == p_property) {
			return has_class(property);
		}
	}
	return false;
}

Array Handed::items(const Array &p_original) const {
	if (kept.empty()) {
		return p_original;
	}
	Array made;
	for (const Variant *a : at) {
		made.push_back(*a);
	}
	return made;
}

void Handed::take(const Variant &p_value) {
	const bool lost = is_gone(p_value);
	gone = gone || lost;
	at.push_back(lost ? &kept.emplace_back(gone_item(*payload(p_value))) : &p_value);
}

void Handed::settle(size_t p_index, bool p_frozen) {
	const Variant &value = *at[p_index];
	if (p_frozen && is_packed(type_of(value))) {
		replace(p_index, frozen_copy(value));
	} else if (type_of(value) == Variant::CALLABLE) {
		if (Callable target = *static_cast<const Callable *>(inside(value)); rebind(target)) {
			replace(p_index, target);
		}
	}
}

void Handed::add(const Variant &p_value) {
	take(p_value);
	settle(at.size() - 1, false);
}

void Handed::add(const Array &p_items) {
	for (int64_t i = 0; i < p_items.size(); i++) {
		take(p_items[i]);
		settle(at.size() - 1, p_items.is_read_only());
	}
}

void Handed::replace(size_t p_index, const Variant &p_value) {
	at[p_index] = &kept.emplace_back(p_value);
}

void init_handed() {
	names.emplace();
}

void clear_handed() {
	names.reset();
}

Forward forwarding(const StringName &p_method) {
	const Forward *found = names->methods.getptr(p_method);
	return found ? *found : Forward::NONE;
}

namespace {

template <class T, class F, class... Options>
bool each_below(T *p_root, F p_visit, Options... p_options) {
	if (!p_root) {
		return true;
	}
	if (!p_visit(p_root)) {
		return false;
	}
	const int count = p_root->get_child_count(p_options...);
	for (int i = 0; i < count; i++) {
		if (!each_below(p_root->get_child(i, p_options...), p_visit, p_options...)) {
			return false;
		}
	}
	return true;
}

// The objects that get the call that a method passes on, until one is refused.
template <class F>
bool each_receiver(Object *p_object, Forward p_how, const StringName &p_group, F p_visit) {
	switch (p_how) {
		case Forward::PROPAGATE:
			return each_below(Object::cast_to<Node>(p_object), p_visit, true);
		case Forward::RECURSIVE:
			return each_below(Object::cast_to<TreeItem>(p_object), p_visit);
		case Forward::GROUP:
		case Forward::GROUP_FLAGS:
			if (SceneTree *tree = Object::cast_to<SceneTree>(p_object)) {
				for (Object *node : tree->get_nodes_in_group(p_group)) {
					if (!p_visit(node)) {
						return false;
					}
				}
			}
			return true;
		default:
			return p_visit(p_object);
	}
}

// All that some calls could lead to, in whatever order, with any argument in any place. Which of it
// they do lead to cannot be told in general: each round of a signal can choose the next by its arguments.
class Reach {
	std::set<uint64_t> objects;
	std::set<StringName> words;
	std::vector<Array> lists;
	bool gone = false;

	template <class F>
	bool any_call(F p_test) const {
		for (const uint64_t id : objects) {
			for (const StringName &word : words) {
				Object *object = ObjectDB::get_instance(id);
				if (object && p_test(object, word)) {
					return true;
				}
			}
		}
		return false;
	}

	void follow(Object *p_object, const StringName &p_name) {
		for (const Dictionary connection : Signal(p_object, p_name).get_connections()) {
			const Callable target = connection["callable"];
			add(target.get_object());
			add(target.get_method());
			add_items(target.get_bound_arguments());
		}
		const Forward how = forwarding(p_name);
		if (how == Forward::NONE || script_method(p_object, p_name)) {
			return;
		}
		const bool grouped = how == Forward::GROUP || how == Forward::GROUP_FLAGS;
		for (const StringName &group : grouped ? words : std::set<StringName>{ StringName() }) {
			each_receiver(p_object, how, group, [&](Object *object) {
				add(object);
				return true;
			});
		}
	}

public:
	void add(const Variant &p_value) {
		switch (type_of(p_value)) {
			case Variant::OBJECT:
				if (is_gone(p_value)) {
					gone = true;
				} else if (*payload(p_value)) {
					objects.insert(*payload(p_value));
				}
				break;
			case Variant::ARRAY:
				if (std::none_of(lists.begin(), lists.end(), [&](const Array &a) { return UtilityFunctions::is_same(a, p_value); })) {
					lists.push_back(p_value);
				}
				break;
			case Variant::STRING:
			case Variant::STRING_NAME:
			case Variant::NODE_PATH: {
				const String text = p_value;
				words.insert(text);
				words.insert(text.get_slice(":", text.get_slice_count(":") - 1));
				break;
			}
			default:
				break;
		}
	}

	void add_items(const Array &p_items) {
		for (int64_t i = 0; i < p_items.size(); i++) {
			add(p_items[i]);
		}
	}

	bool takes_gone() {
		for (size_t before = 0, now = 0; before != (now = objects.size() + words.size() + lists.size()); before = now) {
			for (size_t i = 0; i < lists.size(); i++) {
				add_items(Array(lists[i]));
			}
			any_call([&](Object *object, const StringName &word) {
				follow(object, word);
				return false;
			});
		}
		if (!gone) {
			return false;
		}
		const bool property = std::any_of(words.begin(), words.end(), is_followed);
		std::set<std::pair<StringName, StringName>> asked;
		return any_call([&](Object *object, const StringName &word) {
			if (script_method(object, word) || !asked.insert({ object->get_class(), word }).second) {
				return false;
			}
			return names->writes.has(word) ? property : takes_class(object, word, [](size_t) { return true; });
		});
	}
};

} // namespace

struct Handed::Walk {
	bool emitting = false;
	bool lasting = false; // The engine keeps the Callable for later.
	bool rebound = false;
	bool now = false; // One call leads to the next, before the program goes on.
	Start refusal = Start::FREED;

	using Arguments = std::vector<Variant>;
	std::map<std::tuple<uint64_t, bool, StringName, StringName>, std::vector<Arguments>> seen;
	bool can_return = false; // Only a signal or a list can lead back to a call.
	size_t returns = 128;
	Reach rest;

	// Whether to follow a call. Its arguments can be longer each time that it comes back, so there
	// is a limit to that, and `rest` answers for what is behind it.
	bool enters(const Handed &args, Object *object, const StringName &name, size_t first, bool check) {
		Arguments given;
		for (size_t i = first; i < args.at.size(); i++) {
			given.push_back(*args.at[i]);
		}
		auto &known = seen[{ object->get_instance_id(), check, name, is_name(given[0]) ? StringName(given[0]) : StringName() }];
		for (const Arguments &one : known) {
			if (std::equal(one.begin(), one.end(), given.begin(), given.end(), [](const Variant &a, const Variant &b) { return UtilityFunctions::is_same(a, b); })) {
				return false;
			}
		}
		if (emitting && !known.empty()) {
			if (!returns) {
				rest.add(object);
				rest.add(name);
				for (const Variant &value : given) {
					rest.add(value);
				}
				return false;
			}
			--returns;
		}
		known.push_back(std::move(given));
		return true;
	}

	bool ready(bool ok) { return ok && !rest.takes_gone(); }

	// Whether the engine's method takes an argument that is gone for a parameter or a property that has a class.
	bool refuses(const Handed &args, Object *object, const StringName &name, size_t first) {
		const auto lost = [&](size_t i) { return i < args.at.size() && is_gone(*args.at[i]); };
		const size_t *before = names->writes.getptr(name);
		if (!before) {
			return takes_class(object, name, [&](size_t i) { return lost(first + i); });
		}
		const size_t property = first + *before;
		if (!lost(property + 1)) {
			return false;
		}
		if (name == StringName("set_indexed")) {
			const NodePath path = NodePath(*args.at[property]).get_as_property_path();
			const int64_t count = path.get_subname_count();
			// To follow the path would run getters. Only a connection still has the pointer, so
			// that the last name has to do there.
			return count == 1 ? sets_class(object, path.get_subname(0)) : count && emitting && is_followed(path.get_subname(count - 1));
		}
		if (!is_name(*args.at[property])) {
			return false;
		}
		if (!*before) {
			return sets_class(object, *args.at[property]);
		}
		return is_name(*args.at[property - 1]) && !each_receiver(object, Forward::GROUP, *args.at[property - 1], [&](Object *receiver) {
			return !sets_class(receiver, *args.at[property]);
		});
	}

	bool method(Handed &args, Object *object, const StringName &name, size_t first, bool check) {
		if (!object) {
			return true;
		}
		// The engine looks only in debug builds, also at the arguments, and never knows of a hook
		// that runs (6b1d992 core/object/object.cpp:198,854-880).
		if (now && name == names->free && free_refused(object->get_instance_id())) {
			refusal = Start::REFUSED;
			return false;
		}
		if (first == args.at.size()) {
			return true;
		}
		if (now && name == names->set && args.at.size() - first == 2 && is_name(*args.at[first]) && type_of(*args.at[first + 1]) == Variant::OBJECT && !script_method(object, name)) {
			// Copies: the script can change what they stand in.
			const StringName property = *args.at[first];
			const Variant value = *args.at[first + 1];
			refusal = set_by_name(object, property, value, false) ? Start::DONE : Start::FREED;
			return false;
		}
		const Forward how = forwarding(name);
		if (how == Forward::NONE && !(check && args.gone)) {
			return true;
		}
		if (script_method(object, name)) {
			return true;
		}
		if (check && args.gone && refuses(args, object, name, first)) {
			return false;
		}
		if (can_return && how != Forward::NONE && how != Forward::INPUTS && !enters(args, object, name, first, check)) {
			return true;
		}
		now = now && (name == names->call || how == Forward::CALLV);
		return forward(args, object, how, first, check);
	}

	bool forward(Handed &args, Object *object, Forward how, size_t first, bool check) {
		const size_t end = args.at.size();
		const auto named = [&](size_t i) { return i < end && is_name(*args.at[i]); };
		// A list that the engine takes apart for this call alone goes out as a copy if something in
		// it has to change. Where others get it too, now or later, it stays the same list.
		const auto unpack = [&](size_t i, auto pass) {
			if (i >= end || type_of(*args.at[i]) != Variant::ARRAY) {
				return true;
			}
			can_return = true;
			const Array items = *args.at[i];
			Handed inner;
			for (int64_t j = 0; j < items.size(); j++) {
				inner.take(items[j]);
			}
			if (!pass(inner)) {
				return false;
			}
			if (emitting || lasting) {
				if (inner.gone && (how == Forward::INPUTS || !check)) {
					forget_pointers(items);
				}
				return true;
			}
			for (size_t j = 0; j < inner.at.size(); j++) {
				inner.settle(j, items.is_read_only());
			}
			if (!inner.kept.empty()) {
				args.replace(i, inner.items(items));
			}
			return true;
		};
		switch (how) {
			case Forward::RPC:
				if (Object::cast_to<MultiplayerAPI>(object)) {
					if (end - first < 3 || !named(first + 2) || type_of(*args.at[first + 1]) != Variant::OBJECT) {
						return true;
					}
					Object *receiver = ObjectDB::get_instance(*payload(*args.at[first + 1]));
					return unpack(first + 3, [&](Handed &inner) { return method(inner, receiver, *args.at[first + 2], 0, check); });
				}
				[[fallthrough]];
			case Forward::CALL:
				return !named(first) || method(args, object, *args.at[first], first + 1, check);
			case Forward::RPC_ID:
				return !named(first + 1) || method(args, object, *args.at[first + 1], first + 2, check);
			case Forward::CALLV:
				return !named(first) || end - first != 2 || unpack(first + 1, [&](Handed &inner) {
					return method(inner, object, *args.at[first], 0, check);
				});
			case Forward::EMIT:
				return !named(first) || signal(args, Signal(object, *args.at[first]), first + 1);
			case Forward::PROPAGATE:
				return !named(first) || unpack(first + 1, [&](Handed &inner) {
					const StringName name = *args.at[first];
					return (!emitting && forwarding(name) == Forward::NONE) || each_receiver(object, how, StringName(), [&](Object *receiver) {
						return method(inner, receiver, name, 0, emitting);
					});
				});
			case Forward::RECURSIVE:
				return !named(first) || each_receiver(object, how, StringName(), [&](Object *receiver) {
					return method(args, receiver, *args.at[first], first + 1, check);
				});
			case Forward::GROUP:
			case Forward::GROUP_FLAGS: {
				const size_t group = first + (how == Forward::GROUP_FLAGS);
				if (!named(group) || !named(group + 1)) {
					return true;
				}
				const StringName name = *args.at[group + 1];
				if (!check && forwarding(name) == Forward::NONE) {
					return true;
				}
				return each_receiver(object, how, *args.at[group], [&](Object *receiver) {
					return method(args, receiver, name, group + 2, check);
				});
			}
			case Forward::INPUTS:
				return !object->is_class("Expression") || unpack(first, [](Handed &) { return true; });
			case Forward::NONE:
				return true;
		}
		return true;
	}

	bool callable(Handed &args, Callable &target, size_t first, Object *sender, bool check) {
		const bool custom = target.is_custom();
		const int64_t bound = custom ? target.get_bound_arguments_count() : 0;
		const int64_t taken = custom ? target.get_unbound_arguments_count() : 0;
		const int64_t count = int64_t(args.at.size() - first) - taken;
		const auto frees = [&] { return now && target.get_method() == names->free; };
		if (count < 0 || (!bound && !count && !frees())) {
			return true;
		}
		// Our own function values have no method name to ask for.
		if (custom && !bound && !taken && target.get_custom()) {
			return true;
		}
		if (!bound && !taken && !sender) {
			Object *object = target.get_object();
			const StringName name = target.get_method();
			return !is_method(target, object, name) || method(args, object, name, first, check);
		}

		// Godot 6b1d992 core/object/object.cpp:1336-1358, core/variant/callable_bind.cpp:103-150.
		Handed all;
		for (int64_t i = 0; i < count; i++) {
			all.take(*args.at[first + i]);
		}
		const Variant source = sender;
		if (sender) {
			all.take(source);
		}
		const size_t prefix = all.at.size();
		Array more = target.get_bound_arguments();
		all.add(more);
		if (all.kept.empty() && all.at.size() == 1 && !is_name(*all.at[0]) && type_of(*all.at[0]) != Variant::ARRAY && !frees()) {
			return true;
		}
		Object *object = target.get_object();
		const StringName name = target.get_method();
		if (!is_method(target, object, name)) {
			return true;
		}
		const bool ok = method(all, object, name, 0, check);
		if (emitting || all.kept.empty() || (check && !ok)) {
			return ok;
		}
		for (int64_t i = 0; i < count; i++) {
			if (all.at[i] != args.at[first + i]) {
				args.replace(first + i, *all.at[i]);
			}
		}
		for (int64_t i = 0; i < bound; i++) {
			if (const Variant *now = all.at[prefix + i]; now != &std::as_const(more)[i]) {
				more[i] = *now;
				rebound = true;
			}
		}
		if (rebound) {
			target = Callable(object, name).bindv(more);
			if (taken) {
				target = target.unbind(taken);
			}
		}
		return ok;
	}

	bool signal(Handed &args, const Signal &signal, size_t first) {
		Object *source = signal.get_object();
		if (!source || source->is_blocking_signals()) {
			return true;
		}
		const bool inspect = args.gone || std::any_of(args.at.begin() + first, args.at.end(), [](const Variant *a) {
			return is_name(*a) || type_of(*a) == Variant::ARRAY;
		});
		const Array connections = signal.get_connections();
		const bool outer = emitting;
		emitting = can_return = true;
		for (const Variant &entry : connections) {
			const Dictionary &connection = *static_cast<const Dictionary *>(inside(entry));
			const Callable &listener = *static_cast<const Callable *>(inside(connection[names->callable]));
			if (!listener.is_custom() && (!inspect || (!args.gone && forwarding(listener.get_method()) == Forward::NONE))) {
				continue;
			}
			Callable target = listener;
			Object *sender = int64_t(connection[names->flags]) & Object::CONNECT_APPEND_SOURCE_OBJECT ? source : nullptr;
			if (!callable(args, target, first, sender, true)) {
				return false;
			}
		}
		emitting = outer;
		return true;
	}
};

Start Handed::start(Object *p_object, const StringName &p_method) {
	Walk walk;
	walk.now = true;
	return walk.ready(walk.method(*this, p_object, p_method, 0, true)) ? Start::SEND : walk.refusal;
}

Start Handed::start(Callable &r_callable) {
	Walk walk;
	walk.now = true;
	return walk.ready(walk.callable(*this, r_callable, 0, nullptr, true)) ? Start::SEND : walk.refusal;
}

bool Handed::prepare(Callable &r_callable, bool p_check) {
	Walk walk;
	return walk.ready(walk.callable(*this, r_callable, 0, nullptr, p_check));
}

bool Handed::rebind(Callable &r_callable) {
	if (!r_callable.is_custom() || !r_callable.get_bound_arguments_count()) {
		return false;
	}
	// The engine will bring as many arguments as an `unbind` drops.
	const Variant dropped;
	Handed args;
	args.at.assign(r_callable.get_unbound_arguments_count(), &dropped);
	Walk walk;
	walk.lasting = true;
	walk.callable(args, r_callable, 0, nullptr, false);
	return walk.rebound;
}

bool Handed::prepare(const Signal &p_signal) {
	Walk walk;
	return walk.ready(walk.signal(*this, p_signal, 0));
}

bool Handed::prepare(Object *p_object, Forward p_forward) {
	Walk walk;
	return walk.ready(walk.forward(*this, p_object, p_forward, 0, false));
}

} // namespace petrichor::library
