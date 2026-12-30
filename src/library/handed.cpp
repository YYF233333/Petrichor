#include "library/handed.h"

#include "library/item.h"
#include "library/variant_method.h"

#include <godot_cpp/classes/class_db_singleton.hpp>
#include <godot_cpp/classes/multiplayer_api.hpp>
#include <godot_cpp/classes/node.hpp>
#include <godot_cpp/classes/scene_tree.hpp>
#include <godot_cpp/classes/script.hpp>
#include <godot_cpp/classes/tree_item.hpp>
#include <godot_cpp/templates/hash_map.hpp>
#include <godot_cpp/variant/utility_functions.hpp>

#include <algorithm>
#include <cstring>
#include <map>
#include <mutex>
#include <optional>
#include <set>
#include <tuple>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

using namespace godot;

namespace petrichor::library {

namespace {

static_assert(sizeof(Variant) >= PAYLOAD + sizeof(Slot) + sizeof(void *), "ObjData lies after type in Variant");

struct Names {
	const Variant callable = "callable", flags = "flags", args = "args", method = "method";
	const HashMap<StringName, Forward> methods{
#include "ops/forwards.gen.inc"
		{ "execute", Forward::INPUTS },
		{ "add_custom_monitor", Forward::MONITOR },
		{ "track_insert_key", Forward::TRACK_KEY },
		{ "track_set_key_value", Forward::TRACK_KEY },
		{ "add_do_method", Forward::UNDO_METHOD },
		{ "add_undo_method", Forward::UNDO_METHOD },
	};
	const HashMap<StringName, size_t> writes{
		{ "set", 0 },
		{ "set_deferred", 0 },
		{ "set_thread_safe", 0 },
		{ "set_deferred_thread_group", 0 },
		{ "set_indexed", 0 },
		{ "set_group", 1 },
		{ "set_group_flags", 2 },
	};
	const HashMap<StringName, size_t> meta{
		{ "set_meta", 1 },
		{ "set_metadata", 1 },
		{ "set_item_metadata", 1 },
		{ "set_tab_metadata", 1 },
		{ "set_slot_metadata_left", 1 },
		{ "set_slot_metadata_right", 1 },
		{ "set_vertex_meta", 1 },
		{ "set_edge_meta", 1 },
		{ "set_face_meta", 1 },
		{ "set_bone_meta", 2 },
		{ "set_line_gutter_metadata", 2 },
		{ "set_project_metadata", 2 },
	};
	const HashMap<StringName, uint8_t> callable_methods{
		{ "call", 1 },
		{ "callv", 2 },
		{ "call_deferred", 3 },
		{ "rpc", 4 },
		{ "rpc_id", 5 },
	};
	const HashMap<StringName, uint8_t> array_methods{
		{ "any", 1 },
		{ "all", 1 },
		{ "map", 1 },
		{ "filter", 1 },
		{ "find_custom", 1 },
		{ "rfind_custom", 1 },
		{ "sort_custom", 2 },
		{ "reduce", 3 },
		{ "bsearch_custom", 4 },
	};
	const StringName call = "call", set = "set", free = "free", emit = "emit", script = "script", set_indexed = "set_indexed",
					 call_deferred = "call_deferred", call_deferred_thread_group = "call_deferred_thread_group";
	std::mutex mutex;
	std::set<StringName> followed, all_properties;
	std::map<StringName, bool> native_methods;
	int64_t classes = 0, method_track = -1;
};
std::optional<Names> names;

const Variant &array_item(const Array &p_array, int64_t p_index) {
	return *static_cast<const Variant *>(gdextension_interface::array_operator_index_const(&p_array, p_index));
}

bool is_old_pointer(const Variant &p_value) {
	if (!is_gone(p_value)) {
		return false;
	}
	void *ptr = nullptr;
	// Variant::ObjData holds ObjectID then Object * (6b1d992 core/variant/variant.h:174-176,267).
	std::memcpy(&ptr, reinterpret_cast<const char *>(&p_value) + PAYLOAD + sizeof(Slot), sizeof(ptr));
	return ptr != nullptr;
}

bool has_class(const Dictionary &p_place) {
	return int64_t(p_place["type"]) == Variant::OBJECT;
}
bool is_name(const Variant &p_value) {
	return type_of(p_value) == Variant::STRING_NAME || type_of(p_value) == Variant::STRING;
}
bool is_path_arg(const Variant &p_value) {
	return is_name(p_value) || type_of(p_value) == Variant::NODE_PATH;
}
bool may_reach_type(Variant::Type p_t) {
	return p_t == Variant::OBJECT || p_t == Variant::ARRAY || p_t == Variant::DICTIONARY || p_t == Variant::CALLABLE || p_t == Variant::SIGNAL;
}
bool may_name_type(Variant::Type p_t) {
	return p_t == Variant::STRING || p_t == Variant::STRING_NAME || p_t == Variant::NODE_PATH;
}
bool is_metadata_prop(const StringName &p_name) {
	return String(p_name).begins_with("metadata/");
}

bool script_property(const Object *p_object, const StringName &p_name) {
	if (!p_object) {
		return false;
	}
	const Ref<Script> script = p_object->get_script();
	if (!script.is_valid()) {
		return false;
	}
	constexpr int64_t SKIP = PROPERTY_USAGE_CATEGORY | PROPERTY_USAGE_GROUP | PROPERTY_USAGE_SUBGROUP;
	for (const Dictionary member : script->get_script_property_list()) {
		if (StringName(member["name"]) == p_name && !(int64_t(member["usage"]) & SKIP)) {
			return true;
		}
	}
	return false;
}

bool script_has_method(Ref<Script> p_script, const StringName &p_name) {
	// GDScript::has_method only looks in one class (6b1d992 modules/gdscript/gdscript.cpp:359,1971-1979).
	for (; p_script.is_valid(); p_script = p_script->get_base_script()) {
		if (p_script->has_script_method(p_name)) {
			return true;
		}
	}
	return false;
}

bool script_method(const Object *p_object, const StringName &p_name) {
	return p_object && script_has_method(p_object->get_script(), p_name);
}

bool is_gdscript_lambda(const String &p_text) {
	return p_text == "(anonymous lambda)" || p_text == "(anonymous self lambda)" ||
			p_text == "<invalid lambda>" || p_text == "<invalid self lambda>" ||
			p_text.ends_with("(lambda)") || p_text.ends_with("(self lambda)");
}

bool is_own_callable_text(const String &p_text) {
	return p_text == "<Petrichor function>" || p_text == "<Petrichor signal target>" ||
			p_text == "<Petrichor wait>" || p_text == "<Petrichor value>" ||
			(p_text.begins_with("<Petrichor method ") && p_text.ends_with(">"));
}

template <class F>
bool takes_class(const Object *p_object, const StringName &p_method, F p_gone) {
	if (!p_object) {
		return false;
	}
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

bool property_in(bool p_followed_only, const StringName &p_property) {
	const std::lock_guard<std::mutex> lock(names->mutex);
	ClassDBSingleton *db = ClassDBSingleton::get_singleton();
	const PackedStringArray classes = db->get_class_list();
	if (names->classes != classes.size()) {
		names->classes = classes.size();
		names->native_methods.clear();
		names->followed.clear();
		names->all_properties.clear();
		for (const String &name : classes) {
			for (const Dictionary property : db->class_get_property_list(name, true)) {
				const StringName prop = property["name"];
				names->all_properties.insert(prop);
				if (has_class(property) && !db->is_parent_class(String(property["class_name"]).get_slice(",", 0), "RefCounted")) {
					names->followed.insert(prop);
				}
			}
		}
	}
	return (p_followed_only ? names->followed : names->all_properties).count(p_property) != 0;
}

// Whether the engine may have a property of the name. If not, only a script can take what is written to it.
bool may_be_native(const StringName &p_property) {
	return String(p_property).contains("/") || p_property == names->script || property_in(false, p_property);
}

// The same for a method.
bool is_native_method(const StringName &p_method) {
	property_in(false, p_method); // Forgets the answers if there are other classes now.
	const std::lock_guard<std::mutex> lock(names->mutex);
	const auto known = names->native_methods.find(p_method);
	if (known != names->native_methods.end()) {
		return known->second;
	}
	ClassDBSingleton *db = ClassDBSingleton::get_singleton();
	const PackedStringArray classes = db->get_class_list();
	return names->native_methods[p_method] = std::any_of(classes.ptr(), classes.ptr() + classes.size(), [&](const String &name) {
		return db->class_has_method(name, p_method, true);
	});
}

bool is_method_track(Object *p_object, int64_t p_track) {
	if (!p_object || !p_object->is_class("Animation") || p_track < 0) {
		return false;
	}
	if (names->method_track < 0) {
		names->method_track = ClassDBSingleton::get_singleton()->class_get_integer_constant("Animation", "TYPE_METHOD");
	}
	return p_track < int64_t(p_object->call("get_track_count")) && int64_t(p_object->call("track_get_type", p_track)) == names->method_track;
}

bool may_emit(Forward p_how) {
	return p_how != Forward::NONE && p_how != Forward::INPUTS && p_how != Forward::MONITOR &&
			p_how != Forward::TRACK_KEY && p_how != Forward::UNDO_METHOD;
}

enum class CallableKind { NONE,
	SAFE,
	METHOD,
	VARIANT,
	OPAQUE };

// Without `p_ask` a method of a script is a METHOD as well.
CallableKind classify(const Callable &p_callable, Object *&r_object, StringName &r_method, std::vector<VariantEntry> *r_variants = nullptr, bool p_ask = true) {
	r_object = nullptr;
	r_method = StringName();
	if (p_callable.is_null()) {
		return CallableKind::NONE;
	}
	if (!p_callable.is_custom()) {
		r_object = p_callable.get_object();
		if (!r_object) {
			return CallableKind::NONE;
		}
		r_method = p_callable.get_method();
		return script_method(r_object, r_method) ? CallableKind::SAFE : CallableKind::METHOD;
	}
	if (p_callable.get_custom()) {
		if (auto own = own_variant_method(p_callable)) {
			if (r_variants) {
				*r_variants = { std::move(*own) };
			}
			return CallableKind::VARIANT;
		}
		return CallableKind::SAFE;
	}
	if (const uint64_t oid = p_callable.get_object_id()) {
		r_object = ObjectDB::get_instance(oid);
		if (!r_object) {
			return CallableKind::NONE;
		}
		r_method = p_callable.get_method();
		if (!r_method.is_empty() && p_callable.hash() == Callable(r_object, r_method).hash()) {
			return p_ask && script_method(r_object, r_method) ? CallableKind::SAFE : CallableKind::METHOD;
		}
		const String shown = Variant(p_callable).stringify();
		return is_gdscript_lambda(shown) || is_own_callable_text(shown) ? CallableKind::SAFE : CallableKind::OPAQUE;
	}
	if (auto found = lookup_variant_methods(p_callable); !found.empty()) {
		if (r_variants) {
			*r_variants = std::move(found);
		}
		return CallableKind::VARIANT;
	}
	const String shown = Variant(p_callable).stringify();
	return is_own_callable_text(shown) || is_gdscript_lambda(shown) ? CallableKind::SAFE : CallableKind::OPAQUE;
}

template <class T, class F, class... Options>
bool each_below(T *p_root, F p_visit, Options... p_options) {
	if (!p_root || !p_visit(p_root)) {
		return !p_root;
	}
	for (int i = 0, count = p_root->get_child_count(p_options...); i < count; i++) {
		if (!each_below(p_root->get_child(i, p_options...), p_visit, p_options...)) {
			return false;
		}
	}
	return true;
}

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

enum ReachMask : uint8_t { REACH_NONE = 0,
	REACH_GONE = 1,
	REACH_OLD = 2 };

// Step 1: monotonic fixpoint asking only whether an old pointer (or freed object for §6.3.2) is reachable.
struct Reach {
	uint8_t want = REACH_OLD, found = REACH_NONE;
	bool track_graph = false, tables = true;
	std::unordered_set<Slot> containers;
	std::unordered_set<uint64_t> obj_set, group_set;
	HashMap<StringName, bool> word_set;
	std::vector<uint64_t> objs, group_trees;
	std::vector<StringName> words;
	std::vector<std::pair<uint64_t, StringName>> pending_signals;
	std::set<std::pair<uint64_t, StringName>> done_signals;

	bool done() const { return (found & want) != 0; }
	void add_obj(uint64_t p_id) {
		if (obj_set.insert(p_id).second) {
			objs.push_back(p_id);
		}
	}
	void add_word(const StringName &p_word) {
		if (!word_set.has(p_word)) {
			word_set.insert(p_word, true);
			words.push_back(p_word);
		}
	}

	void add_value(const Variant &p_value) {
		if (done()) {
			return;
		}
		switch (type_of(p_value)) {
			case Variant::OBJECT:
				if (is_gone(p_value)) {
					found |= is_old_pointer(p_value) ? (REACH_GONE | REACH_OLD) : REACH_GONE;
				} else if (track_graph && *payload(p_value)) {
					add_obj(*payload(p_value));
				}
				break;
			case Variant::STRING:
			case Variant::STRING_NAME:
			case Variant::NODE_PATH:
				if (track_graph) {
					const String text = p_value;
					add_word(text);
					if (const int64_t parts = text.get_slice_count(":"); parts > 1) {
						add_word(text.get_slice(":", parts - 1));
					}
				}
				break;
			case Variant::ARRAY:
				if (containers.insert(*payload(p_value)).second) {
					const Array &arr = *reinterpret_cast<const Array *>(payload(p_value));
					for (int64_t i = 0; i < arr.size() && !done(); i++) {
						add_value(array_item(arr, i));
					}
				}
				break;
			case Variant::DICTIONARY:
				if (tables && containers.insert(*payload(p_value)).second) {
					const Entries entries(*reinterpret_cast<const Dictionary *>(payload(p_value)));
					for (int64_t i = 0; i < entries.size && !done(); i++) {
						add_value(entries.key(i));
						add_value(entries.value(i));
					}
				}
				break;
			case Variant::SIGNAL:
				if (track_graph) {
					const Signal &s = *static_cast<const Signal *>(inside(p_value));
					if (const uint64_t id = uint64_t(s.get_object_id())) {
						add_obj(id);
						pending_signals.emplace_back(id, s.get_name());
					}
				}
				break;
			case Variant::CALLABLE:
				add_callable(*static_cast<const Callable *>(inside(p_value)), false);
				break;
			default:
				break;
		}
	}

	void add_callable(const Callable &p_callable, bool p_as_listener) {
		if (done() || p_callable.is_null()) {
			return;
		}
		Object *obj = nullptr;
		StringName m;
		std::vector<VariantEntry> variants;
		const CallableKind kind = classify(p_callable, obj, m, &variants);
		if (kind == CallableKind::NONE || (p_as_listener && kind == CallableKind::SAFE)) {
			return;
		}
		if (track_graph) {
			if (obj) {
				add_obj(obj->get_instance_id());
			}
			if (!m.is_empty()) {
				add_word(m);
			}
		}
		const bool outer = std::exchange(tables, true); // One can be the key of a method track.
		if (p_callable.is_custom() && p_callable.get_bound_arguments_count() > 0) {
			const Array more = p_callable.get_bound_arguments();
			for (int64_t i = 0; i < more.size() && !done(); i++) {
				add_value(array_item(more, i));
			}
		}
		for (const VariantEntry &e : variants) {
			if (track_graph) {
				add_word(e.method);
			}
			add_value(e.target);
		}
		tables = outer;
	}

	void follow_connections(const Array &p_connections) {
		for (int64_t i = 0; i < p_connections.size() && !done(); i++) {
			const Dictionary &connection = *static_cast<const Dictionary *>(inside(array_item(p_connections, i)));
			add_callable(*static_cast<const Callable *>(inside(connection[names->callable])), true);
		}
	}

	void follow_signal(Object *p_source, const StringName &p_name) {
		if (p_source->has_signal(p_name)) {
			follow_connections(Signal(p_source, p_name).get_connections());
		}
	}

	void expand() {
		size_t obj_done = 0, word_done = 0, sig_done = 0;
		const auto add_receiver = [&](Object *r) {
			if (r) {
				add_obj(r->get_instance_id());
			}
			return true;
		};
		const auto visit = [&](uint64_t id, Object *obj, bool blocked, StringName w, size_t w_end) {
			if (!blocked && !done_signals.count({ id, w })) {
				follow_signal(obj, w);
			}
			if (done()) {
				return;
			}
			const Forward how = forwarding(w);
			if (how == Forward::PROPAGATE || how == Forward::RECURSIVE) {
				if (!script_method(obj, w)) {
					each_receiver(obj, how, StringName(), add_receiver);
				}
			} else if ((how == Forward::GROUP || how == Forward::GROUP_FLAGS) && !script_method(obj, w) && group_set.insert(id).second) {
				group_trees.push_back(id);
				for (size_t g = 0; g < w_end; g++) {
					each_receiver(obj, Forward::GROUP, words[g], add_receiver);
				}
			}
		};
		while (!done() && (sig_done < pending_signals.size() || obj_done < objs.size() || word_done < words.size())) {
			while (sig_done < pending_signals.size() && !done()) {
				const auto s = pending_signals[sig_done++];
				if (done_signals.insert(s).second) {
					if (Object *obj = ObjectDB::get_instance(s.first); obj && !obj->is_blocking_signals()) {
						follow_signal(obj, s.second);
					}
				}
			}
			const size_t o_end = objs.size(), w_end = words.size();
			if (word_done < w_end) {
				for (const uint64_t id : group_trees) {
					if (Object *obj = ObjectDB::get_instance(id)) {
						for (size_t j = word_done; j < w_end; j++) {
							each_receiver(obj, Forward::GROUP, words[j], add_receiver);
						}
					}
				}
				for (size_t i = 0; i < obj_done && !done(); i++) {
					const uint64_t id = objs[i];
					Object *obj = ObjectDB::get_instance(id);
					if (!obj) {
						continue;
					}
					const bool blocked = obj->is_blocking_signals();
					for (size_t j = word_done; j < w_end && !done(); j++) {
						visit(id, obj, blocked, words[j], w_end);
					}
				}
			}
			for (size_t i = obj_done; i < o_end && !done(); i++) {
				const uint64_t id = objs[i];
				Object *obj = ObjectDB::get_instance(id);
				if (!obj) {
					continue;
				}
				const bool blocked = obj->is_blocking_signals();
				for (size_t j = 0; j < w_end && !done(); j++) {
					visit(id, obj, blocked, words[j], w_end);
				}
			}
			obj_done = o_end;
			word_done = w_end;
		}
	}
};

// Fast path for top-level signal emission: never scan containers when all listeners are scripts or function values.
bool signal_reaches(const Signal &p_signal, const std::vector<const Variant *> &p_args, uint8_t p_want) {
	Object *source = p_signal.get_object();
	if (!source || source->is_blocking_signals()) {
		return false;
	}
	bool args_need = false, args_named = false, scan_args = false, needs_fixpoint = false;
	for (const Variant *a : p_args) {
		args_need = args_need || may_reach_type(type_of(*a));
		args_named = args_named || may_name_type(type_of(*a));
	}
	Reach direct;
	direct.want = p_want;
	const Array connections = p_signal.get_connections();
	Object *cached_obj = nullptr;
	Ref<Script> cached_script;
	const auto is_script = [&](Object *p_obj, const StringName &p_m) {
		if (p_obj != cached_obj) {
			cached_obj = p_obj;
			cached_script = p_obj->get_script();
		}
		return script_has_method(cached_script, p_m);
	};
	const auto scan_bound = [&](const Array *p_more, int64_t p_count) {
		if (p_more) {
			for (int64_t j = 0; j < p_more->size() && !direct.done(); j++) {
				direct.add_value(array_item(*p_more, j));
			}
		}
		scan_args = scan_args || p_count > 0;
	};
	const auto check_method = [&](Object *obj, const StringName &m, int64_t count, Object *sender, const Array *more) {
		const Forward how = forwarding(m);
		if (!may_emit(how)) {
			scan_bound(more, count);
			return;
		}
		const size_t bound_count = more ? size_t(more->size()) : 0;
		const size_t total = size_t(count) + (sender ? 1 : 0) + bound_count;
		const Variant sender_var = sender ? Variant(sender) : Variant();
		const auto arg_at = [&](size_t k) -> const Variant & {
			if (k < size_t(count)) {
				return *p_args[k];
			}
			if (sender && k == size_t(count)) {
				return sender_var;
			}
			return array_item(*more, int64_t(k - size_t(count) - (sender ? 1 : 0)));
		};
		if (how == Forward::CALL && total >= 1 && is_name(arg_at(0))) {
			const StringName target = arg_at(0);
			if (is_script(obj, target)) {
				return;
			}
			if (!may_emit(forwarding(target))) {
				scan_bound(more, count);
				return;
			}
		} else if (how == Forward::CALLV && total == 2 && is_name(arg_at(0)) && type_of(arg_at(1)) == Variant::ARRAY) {
			const StringName target = arg_at(0);
			if (is_script(obj, target)) {
				return;
			}
			if (!may_emit(forwarding(target))) {
				scan_bound(more, count);
				return;
			}
		} else if ((how == Forward::PROPAGATE || how == Forward::RECURSIVE) && total >= 1 && is_name(arg_at(0))) {
			if (!may_emit(forwarding(StringName(arg_at(0))))) {
				scan_bound(more, count);
				return;
			}
		} else if (how == Forward::GROUP || how == Forward::GROUP_FLAGS) {
			const size_t idx = (how == Forward::GROUP_FLAGS ? 1 : 0) + 1;
			if (total > idx && is_name(arg_at(idx)) && !may_emit(forwarding(StringName(arg_at(idx))))) {
				scan_bound(more, count);
				return;
			}
		} else if (how == Forward::EMIT && total >= 1 && is_name(arg_at(0))) {
			const StringName sig = arg_at(0);
			if (obj->is_blocking_signals() || !obj->has_signal(sig)) {
				return;
			}
			const Array sub = Signal(obj, sig).get_connections();
			bool all_safe = true;
			for (int64_t j = 0; j < sub.size() && all_safe; j++) {
				const Dictionary &sc = *static_cast<const Dictionary *>(inside(array_item(sub, j)));
				const Callable &sl = *static_cast<const Callable *>(inside(sc[names->callable]));
				if (!sl.is_custom()) {
					Object *so = sl.get_object();
					all_safe = !so || is_script(so, sl.get_method());
				} else if (sl.get_custom()) {
					all_safe = !own_variant_method(sl).has_value();
				} else {
					all_safe = false;
				}
			}
			if (all_safe) {
				return;
			}
		}
		needs_fixpoint = true;
	};
	for (int64_t i = 0; i < connections.size() && !needs_fixpoint && !direct.done(); i++) {
		const Dictionary &connection = *static_cast<const Dictionary *>(inside(array_item(connections, i)));
		const Callable &listener = *static_cast<const Callable *>(inside(connection[names->callable]));
		if (!listener.is_custom()) {
			if (!args_need && !args_named) {
				continue;
			}
			Object *obj = listener.get_object();
			if (!obj) {
				continue;
			}
			const StringName m = listener.get_method();
			const Forward how = forwarding(m);
			if ((!args_need && !may_emit(how)) || is_script(obj, m)) {
				continue;
			}
			if (may_emit(how)) {
				Object *sender = int64_t(connection[names->flags]) & Object::CONNECT_APPEND_SOURCE_OBJECT ? source : nullptr;
				check_method(obj, m, int64_t(p_args.size()), sender, nullptr);
			} else if (!p_args.empty()) {
				scan_args = true;
			}
			continue;
		}
		if (listener.get_custom()) {
			if (const auto own = own_variant_method(listener)) {
				if (type_of(own->target) == Variant::CALLABLE) {
					Object *inner_obj = nullptr;
					StringName inner_m;
					const CallableKind k = classify(*static_cast<const Callable *>(inside(own->target)), inner_obj, inner_m);
					if (k == CallableKind::NONE || k == CallableKind::SAFE) {
						continue;
					}
				}
				needs_fixpoint = true;
			}
			continue;
		}
		const int64_t count = int64_t(p_args.size()) - listener.get_unbound_arguments_count();
		if (count < 0) {
			continue;
		}
		Array more;
		bool got_more = false;
		if (!args_need && !args_named && listener.get_object_id()) {
			more = listener.get_bound_arguments();
			got_more = true;
			bool hot = false;
			for (int64_t j = 0; j < more.size() && !hot; j++) {
				const Variant::Type t = type_of(array_item(more, j));
				hot = may_reach_type(t) || may_name_type(t);
			}
			if (!hot) {
				continue;
			}
		}
		Object *obj = nullptr;
		StringName m;
		const CallableKind kind = classify(listener, obj, m);
		if (kind == CallableKind::NONE || kind == CallableKind::SAFE) {
			continue;
		}
		if (kind == CallableKind::VARIANT) {
			needs_fixpoint = true;
			break;
		}
		if (!got_more && listener.get_bound_arguments_count() > 0) {
			more = listener.get_bound_arguments();
			got_more = true;
		}
		if (kind == CallableKind::METHOD) {
			Object *sender = int64_t(connection[names->flags]) & Object::CONNECT_APPEND_SOURCE_OBJECT ? source : nullptr;
			check_method(obj, m, count, sender, got_more ? &more : nullptr);
		} else {
			scan_bound(got_more ? &more : nullptr, count);
		}
	}
	if (direct.done()) {
		return true;
	}
	if (needs_fixpoint) {
		Reach reach;
		reach.want = p_want;
		reach.track_graph = true;
		const uint64_t id = source->get_instance_id();
		reach.add_obj(id);
		reach.done_signals.insert({ id, p_signal.get_name() });
		for (const Variant *a : p_args) {
			reach.add_value(*a);
		}
		reach.follow_connections(connections);
		reach.expand();
		return reach.done();
	}
	if (scan_args) {
		for (const Variant *a : p_args) {
			direct.add_value(*a);
		}
	}
	return direct.done();
}

bool reaches_old(const Variant &p_value) {
	Reach reach;
	reach.want = REACH_OLD;
	reach.add_value(p_value);
	return reach.done();
}

bool any_old_in(const Handed &p_args, size_t p_first, size_t p_end) {
	for (size_t i = p_first; i < p_end; i++) {
		if (reaches_old(*p_args.at[i])) {
			return true;
		}
	}
	return false;
}

// Whether `clean_deep` has something to replace. A dictionary goes out as it is: no call takes one apart, and
// a copy could not keep the entries whose keys are gone.
bool needs_cleaning(const Variant &p_value) {
	Reach reach;
	reach.tables = false;
	reach.add_value(p_value);
	return reach.done();
}

bool propagates_to_native(Object *p_object, const StringName &p_name) {
	return !p_object || forwarding(p_name) != Forward::NONE || !each_receiver(p_object, Forward::PROPAGATE, StringName(), [&](Object *receiver) {
		return script_method(receiver, p_name) || !receiver->has_method(p_name);
	});
}

// Replace every layer that reaches an old pointer with a clean copy without mutating the original.
Variant clean_deep(const Variant &p_value, std::unordered_map<Slot, Variant> &r_made) {
	if (!needs_cleaning(p_value)) {
		return p_value;
	}
	switch (type_of(p_value)) {
		case Variant::OBJECT:
			return gone_item(*payload(p_value));
		case Variant::CALLABLE: {
			Callable c = *static_cast<const Callable *>(inside(p_value));
			Handed::rebind(c);
			return c;
		}
		case Variant::ARRAY: {
			const Slot id = *payload(p_value);
			if (const auto it = r_made.find(id); it != r_made.end()) {
				return it->second;
			}
			const Array &src = *reinterpret_cast<const Array *>(payload(p_value));
			Array dst;
			if (src.is_typed()) {
				dst.set_typed(uint32_t(src.get_typed_builtin()), src.get_typed_class_name(), src.get_typed_script());
			}
			r_made.emplace(id, dst);
			const int64_t size = src.size();
			dst.resize(size);
			for (int64_t i = 0; i < size; i++) {
				const Variant &item = array_item(src, i);
				Variant cleaned = src.is_read_only() && is_packed(type_of(item)) ? frozen_copy(item) : clean_deep(item, r_made);
				std::swap(*static_cast<Variant *>(gdextension_interface::array_operator_index(&dst, i)), cleaned);
			}
			if (src.is_read_only()) {
				dst.make_read_only();
			}
			return dst;
		}
		default:
			return p_value;
	}
}

} // namespace

bool handed_active() {
	return names.has_value();
}

bool wraps_variant_method(Variant::Type p_type, const StringName &p_method) {
	if (p_type == Variant::CALLABLE) {
		return names->callable_methods.has(p_method);
	}
	return p_type == Variant::SIGNAL ? p_method == names->emit : (p_type == Variant::ARRAY && names->array_methods.has(p_method));
}

bool sets_class(const Object *p_object, const StringName &p_property) {
	if (!p_object || script_property(p_object, p_property)) {
		return false;
	}
	for (const Dictionary property : ClassDBSingleton::get_singleton()->class_get_property_list(p_object->get_class())) {
		if (StringName(property["name"]) == p_property) {
			return has_class(property);
		}
	}
	return false;
}

void clean_handed(Variant &r_value) {
	const Variant::Type t = type_of(r_value);
	if (t == Variant::OBJECT && is_old_pointer(r_value)) {
		r_value = gone_item(*payload(r_value));
	} else if (t == Variant::CALLABLE) {
		if (Callable target = *static_cast<const Callable *>(inside(r_value)); Handed::rebind(target)) {
			r_value = target;
		}
	}
}

Array Handed::items(const Array &p_original) const {
	if (kept.empty()) {
		return p_original;
	}
	Array made;
	if (p_original.is_typed()) {
		made.set_typed(uint32_t(p_original.get_typed_builtin()), p_original.get_typed_class_name(), p_original.get_typed_script());
	}
	const int64_t size = int64_t(at.size());
	made.resize(size);
	for (int64_t i = 0; i < size; i++) {
		Variant item = *at[size_t(i)];
		std::swap(*static_cast<Variant *>(gdextension_interface::array_operator_index(&made, i)), item);
	}
	if (p_original.is_read_only()) {
		made.make_read_only();
	}
	return made;
}

void Handed::take(const Variant &p_value, bool p_clean, bool p_frozen) {
	const bool lost = is_gone(p_value);
	gone = gone || lost;
	if (p_clean) {
		if (lost && is_old_pointer(p_value)) {
			at.push_back(&kept.emplace_back(gone_item(*payload(p_value))));
			return;
		}
		if (p_frozen && is_packed(type_of(p_value))) {
			at.push_back(&kept.emplace_back(frozen_copy(p_value)));
			return;
		}
		if (type_of(p_value) == Variant::CALLABLE) {
			if (Callable target = *static_cast<const Callable *>(inside(p_value)); rebind(target)) {
				at.push_back(&kept.emplace_back(std::move(target)));
				return;
			}
		}
	}
	at.push_back(&p_value);
}

void Handed::add(const Variant &p_value) {
	take(p_value, true, false);
}

void Handed::add(const Array &p_items) {
	const bool frozen = p_items.is_read_only();
	for (int64_t i = 0; i < p_items.size(); i++) {
		take(array_item(p_items, i), true, frozen);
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

// Steps 2 and 3: clean own lists/Callables and refuse unreplaceable old pointers unless target is safe.
struct Handed::Walk {
	bool locked = false, lasting = false, deferred = false, rebound = false, can_return = false, exhausted = false;
	bool now = false; // One call leads to the next, before the program goes on.
	Start refusal = Start::FREED;
	using Arguments = std::vector<Variant>;
	std::map<std::tuple<uint64_t, bool, StringName, StringName>, std::vector<Arguments>> seen;
	size_t returns = 128;

	bool enters(const Handed &args, Object *object, const StringName &name, size_t first, bool check) {
		Arguments given;
		for (size_t i = first; i < args.at.size(); i++) {
			given.push_back(*args.at[i]);
		}
		const StringName key_name = !given.empty() && is_name(given[0]) ? StringName(given[0]) : StringName();
		auto &known = seen[{ object ? object->get_instance_id() : 0, check, name, key_name }];
		for (const Arguments &one : known) {
			if (std::equal(one.begin(), one.end(), given.begin(), given.end(), [](const Variant &a, const Variant &b) { return UtilityFunctions::is_same(a, b); })) {
				return false;
			}
		}
		if (locked && !known.empty()) {
			if (!returns) {
				exhausted = true;
				return false;
			}
			--returns;
		}
		known.push_back(std::move(given));
		return true;
	}

	bool check_write(const Handed &args, Object *object, const StringName &name, size_t first, size_t before, bool check) const {
		const size_t prop_idx = first + before, val_idx = prop_idx + 1;
		for (size_t i = first; locked && i < args.at.size(); i++) {
			if (i != val_idx && reaches_old(*args.at[i])) {
				return false;
			}
		}
		if (val_idx >= args.at.size()) {
			return true;
		}
		const bool val_old = locked && reaches_old(*args.at[val_idx]);
		const bool val_gone = check && is_gone(*args.at[val_idx]);
		if (!val_old && !val_gone) {
			return true;
		}
		const auto allows_prop = [&](const Object *p_obj, const StringName &p_prop) {
			return !(val_old && !is_metadata_prop(p_prop) && !script_property(p_obj, p_prop)) && !(val_gone && sets_class(p_obj, p_prop));
		};
		if (name == names->set_indexed) {
			if (!is_path_arg(*args.at[prop_idx])) {
				return !val_old;
			}
			const NodePath path = NodePath(*args.at[prop_idx]).get_as_property_path();
			const int64_t count = path.get_subname_count();
			if (!count) {
				return !val_old;
			}
			if (count == 1) {
				return allows_prop(object, path.get_subname(0));
			}
			const StringName last = path.get_subname(count - 1);
			if (val_old && !is_metadata_prop(last) && may_be_native(last)) {
				return false;
			}
			return !(val_gone && locked && property_in(true, last));
		}
		if (!is_name(*args.at[prop_idx])) {
			return !val_old;
		}
		const StringName prop = *args.at[prop_idx];
		if (!before) {
			return allows_prop(object, prop);
		}
		return is_name(*args.at[prop_idx - 1])
				? each_receiver(object, Forward::GROUP, *args.at[prop_idx - 1], [&](Object *receiver) { return allows_prop(receiver, prop); })
				: !val_old;
	}

	// Whether what the engine keeps for later can only come to a script, or into metadata. No object: nobody knows which.
	bool stays_with_script(const Handed &args, const Object *object, const StringName &name, size_t first) const {
		const size_t *before = names->writes.getptr(name);
		if (!before) {
			return names->meta.has(name) || (!object && !is_native_method(name));
		}
		if (first + *before + 1 >= args.at.size()) {
			return false;
		}
		const Variant &to = *args.at[first + *before];
		StringName property;
		if (name != names->set_indexed) {
			property = is_name(to) ? StringName(to) : StringName();
		} else if (is_path_arg(to)) {
			const NodePath path = NodePath(to).get_as_property_path();
			property = path.get_subname_count() == 1 ? path.get_subname(0) : StringName();
		}
		if (property.is_empty()) {
			return false;
		}
		return is_metadata_prop(property) || (object && !*before ? script_property(object, property) : !may_be_native(property));
	}

	bool method(Handed &args, Object *object, const StringName &name, size_t first, bool check) {
		// The engine looks only in debug builds, also at the arguments, and never knows of a hook
		// that runs (6b1d992 core/object/object.cpp:198,854-880).
		if (now && object && name == names->free && free_refused(object->get_instance_id())) {
			refusal = Start::REFUSED;
			return false;
		}
		if (now && !locked && object && name == names->set && args.at.size() - first == 2 && is_name(*args.at[first]) && type_of(*args.at[first + 1]) == Variant::OBJECT && !script_method(object, name)) {
			// Copies: the script can change what they stand in.
			const StringName property = *args.at[first];
			const Variant value = *args.at[first + 1];
			refusal = set_by_name(object, property, value, false) ? Start::DONE : Start::FREED;
			return false;
		}
		const Forward how = forwarding(name);
		// Before the script is asked, which takes longer than the call.
		if (how == Forward::NONE && !locked && !lasting && !args.gone) {
			return true;
		}
		if (first > args.at.size() || (object && script_method(object, name))) {
			return true;
		}
		const auto class_gone = [&]() {
			return check && args.gone && takes_class(object, name, [&](size_t i) {
				return first + i < args.at.size() && is_gone(*args.at[first + i]);
			});
		};
		if (how != Forward::NONE) {
			if (class_gone()) {
				return false;
			}
			if (can_return && may_emit(how) && !enters(args, object, name, first, check)) {
				return !exhausted;
			}
			const bool was_deferred = deferred, was_now = now;
			deferred = deferred || name == names->call_deferred || name == names->call_deferred_thread_group;
			now = now && (name == names->call || how == Forward::CALLV);
			const bool ok = forward(args, object, how, first, check);
			deferred = was_deferred;
			now = was_now;
			return ok;
		}
		if (first == args.at.size()) {
			return true;
		}
		if (lasting) {
			for (size_t i = first; i < args.at.size(); i++) {
				if (needs_cleaning(*args.at[i])) {
					return stays_with_script(args, object, name, first) || clean_all_deep(args, first);
				}
			}
			return true;
		}
		if (!object) {
			return true;
		}
		if (const size_t *before = names->writes.getptr(name)) {
			return check_write(args, object, name, first, *before, check);
		}
		if (const size_t *slot = names->meta.getptr(name)) {
			for (size_t i = first; locked && i < args.at.size(); i++) {
				if (i != first + *slot && reaches_old(*args.at[i])) {
					return false;
				}
			}
			return !class_gone();
		}
		return !(locked && any_old_in(args, first, args.at.size())) && !class_gone();
	}

	template <class F>
	bool unpack_at(Handed &args, size_t i, size_t first, F pass) {
		if (i >= args.at.size() || type_of(*args.at[i]) != Variant::ARRAY) {
			return !(locked && any_old_in(args, first, args.at.size()));
		}
		can_return = true;
		const Array items = *args.at[i];
		Handed inner;
		for (int64_t j = 0; j < items.size(); j++) {
			inner.take(array_item(items, j), !locked, false);
		}
		if (!pass(inner)) {
			return false;
		}
		if (!locked) {
			if (items.is_read_only()) {
				for (size_t j = 0; j < inner.at.size(); j++) {
					if (is_packed(type_of(*inner.at[j]))) {
						inner.replace(j, frozen_copy(*inner.at[j]));
					}
				}
			}
			if (!inner.kept.empty()) {
				args.replace(i, inner.items(items));
			}
		}
		return true;
	}

	bool clean_all_deep(Handed &args, size_t first) {
		std::unordered_map<Slot, Variant> made;
		for (size_t i = first; i < args.at.size(); i++) {
			if (needs_cleaning(*args.at[i])) {
				args.replace(i, clean_deep(*args.at[i], made));
			}
		}
		return true;
	}

	bool forward(Handed &args, Object *object, Forward how, size_t first, bool check) {
		const size_t end = args.at.size();
		const auto named = [&](size_t i) { return i < end && is_name(*args.at[i]); };
		const auto unpack = [&](size_t i, auto pass) { return unpack_at(args, i, first, pass); };
		const auto fallback = [&]() { return lasting ? clean_all_deep(args, first) : !(locked && any_old_in(args, first, end)); };
		switch (how) {
			case Forward::RPC:
				if (object && Object::cast_to<MultiplayerAPI>(object)) {
					if (end - first < 3 || !named(first + 2) || type_of(*args.at[first + 1]) != Variant::OBJECT) {
						return fallback();
					}
					if (locked && (reaches_old(*args.at[first]) || reaches_old(*args.at[first + 1]))) {
						return false;
					}
					Object *receiver = ObjectDB::get_instance(*payload(*args.at[first + 1]));
					const StringName target = *args.at[first + 2];
					return (lasting && receiver && script_method(receiver, target)) ||
							unpack(first + 3, [&](Handed &inner) { return method(inner, receiver, target, 0, check); });
				}
				[[fallthrough]];
			case Forward::CALL:
				return named(first) ? method(args, object, *args.at[first], first + 1, check) : fallback();
			case Forward::RPC_ID:
				return named(first + 1) ? (!(locked && reaches_old(*args.at[first])) && method(args, object, *args.at[first + 1], first + 2, check)) : fallback();
			case Forward::CALLV:
				if (!named(first) || end - first != 2) {
					return fallback();
				}
				return (lasting && object && script_method(object, *args.at[first])) ||
						unpack(first + 1, [&](Handed &inner) { return method(inner, object, *args.at[first], 0, check); });
			case Forward::EMIT:
				return lasting ? clean_all_deep(args, first) : (named(first) ? signal(args, Signal(object, *args.at[first]), first + 1) : fallback());
			case Forward::PROPAGATE:
				if (!named(first)) {
					return fallback();
				}
				if (locked && end - first > 2 && reaches_old(*args.at[first + 2])) {
					return false;
				}
				return (lasting && !propagates_to_native(object, *args.at[first])) ||
						unpack(first + 1, [&](Handed &inner) {
							const StringName name = *args.at[first];
							if (!object) {
								return method(inner, nullptr, name, 0, false);
							}
							const bool ok = (!locked && !deferred && forwarding(name) == Forward::NONE) || each_receiver(object, how, StringName(), [&](Object *receiver) {
								return method(inner, receiver, name, 0, locked);
							});
							if (!ok) {
								return false;
							}
							if (!locked && deferred && forwarding(name) != Forward::NONE) {
								const bool was = std::exchange(lasting, true);
								method(inner, nullptr, name, 0, false);
								lasting = was;
							}
							return true;
						});
			case Forward::RECURSIVE:
				if (!named(first)) {
					return fallback();
				}
				return object ? each_receiver(object, how, StringName(), [&](Object *receiver) { return method(args, receiver, *args.at[first], first + 1, check); })
							  : method(args, nullptr, *args.at[first], first + 1, false);
			case Forward::GROUP:
			case Forward::GROUP_FLAGS: {
				const size_t group = first + (how == Forward::GROUP_FLAGS);
				if (!named(group) || !named(group + 1)) {
					return fallback();
				}
				if (locked && how == Forward::GROUP_FLAGS && reaches_old(*args.at[first])) {
					return false;
				}
				const StringName name = *args.at[group + 1];
				if (!object || lasting) {
					return method(args, nullptr, name, group + 2, false);
				}
				const bool deferred_group = deferred || (how == Forward::GROUP_FLAGS && type_of(*args.at[first]) == Variant::INT && (*payload(*args.at[first]) & SceneTree::GROUP_CALL_DEFERRED));
				if (!check && !locked && !deferred_group && forwarding(name) == Forward::NONE) {
					return true;
				}
				bool any = false;
				const bool ok = each_receiver(object, how, *args.at[group], [&](Object *receiver) {
					any = true;
					return method(args, receiver, name, group + 2, check);
				});
				if (!ok) {
					return false;
				}
				if (!locked && (deferred_group || !any)) {
					const bool was = std::exchange(lasting, true);
					method(args, nullptr, name, group + 2, false);
					lasting = was;
				}
				return true;
			}
			case Forward::INPUTS:
				if (locked) {
					return !any_old_in(args, first, end);
				}
				if (lasting) {
					return clean_all_deep(args, first);
				}
				return (object && !object->is_class("Expression")) || first >= end || type_of(*args.at[first]) != Variant::ARRAY || unpack(first, [](Handed &) { return true; });
			case Forward::MONITOR:
				if (locked) {
					return !any_old_in(args, first, end);
				}
				if (lasting) {
					return clean_all_deep(args, first);
				}
				if ((object && !object->is_class("Performance")) || first + 2 >= end || type_of(*args.at[first + 2]) != Variant::ARRAY) {
					return true;
				}
				return unpack(first + 2, [&](Handed &inner) {
					if (type_of(*args.at[first + 1]) == Variant::CALLABLE) {
						Callable cb = *static_cast<const Callable *>(inside(*args.at[first + 1]));
						const bool was = std::exchange(lasting, true);
						callable(inner, cb, 0, nullptr, false);
						lasting = was;
					}
					return true;
				});
			case Forward::TRACK_KEY:
				if (locked) {
					return !any_old_in(args, first, end);
				}
				if (lasting) {
					clean_all_deep(args, first);
				}
				if (first + 2 < end && type_of(*args.at[first]) == Variant::INT && type_of(*args.at[first + 2]) == Variant::DICTIONARY &&
						reaches_old(*args.at[first + 2]) && (lasting || is_method_track(object, int64_t(*payload(*args.at[first]))))) {
					const Dictionary &d = *reinterpret_cast<const Dictionary *>(payload(*args.at[first + 2]));
					if (d.has(names->args) && type_of(d[names->args]) == Variant::ARRAY && needs_cleaning(d[names->args])) {
						const Array list = d[names->args];
						Handed inner(list);
						if (d.has(names->method) && is_name(d[names->method])) {
							const bool was = std::exchange(lasting, true);
							method(inner, nullptr, d[names->method], 0, false);
							lasting = was;
						}
						Dictionary copy = d.duplicate(false);
						copy[names->args] = inner.items(list);
						if (d.is_read_only()) {
							copy.make_read_only();
						}
						args.replace(first + 2, copy);
					}
				}
				return true;
			case Forward::UNDO_METHOD:
				if (object && !object->is_class("EditorUndoRedoManager")) {
					return fallback();
				}
				if (end - first < 2 || !named(first + 1) || type_of(*args.at[first]) != Variant::OBJECT || (locked && reaches_old(*args.at[first]))) {
					return fallback();
				}
				if (Object *receiver = ObjectDB::get_instance(*payload(*args.at[first]))) {
					const bool was = lasting;
					lasting = !locked;
					const bool ok = method(args, receiver, *args.at[first + 1], first + 2, check);
					lasting = was;
					return ok;
				}
				return true;
			case Forward::NONE:
				return true;
		}
		return true;
	}

	bool array_method(const Array &p_items, const StringName &p_method, Handed &args, size_t first, bool check) {
		const uint8_t *kind = names->array_methods.getptr(p_method);
		if (!kind) {
			return !locked;
		}
		const size_t cb_idx = first + (*kind == 4 ? 1 : 0);
		if (cb_idx >= args.at.size() || type_of(*args.at[cb_idx]) != Variant::CALLABLE) {
			return !(locked && any_old_in(args, first, args.at.size()));
		}
		if (*kind == 4 && locked && p_items.is_typed() && p_items.get_typed_builtin() == Variant::OBJECT && reaches_old(*args.at[first])) {
			return false;
		}
		Callable cb = *static_cast<const Callable *>(inside(*args.at[cb_idx]));
		Object *obj = nullptr;
		StringName m;
		const CallableKind cb_kind = classify(cb, obj, m);
		if (cb_kind == CallableKind::NONE || cb_kind == CallableKind::SAFE) {
			return true;
		}
		const bool outer = locked;
		locked = can_return = true;
		const auto run_with = [&](std::initializer_list<const Variant *> items) {
			Handed pass;
			for (const Variant *v : items) {
				pass.take(*v, false, false);
			}
			Callable copy = cb;
			return callable(pass, copy, 0, nullptr, check);
		};
		const bool forwards = (cb_kind == CallableKind::METHOD && (forwarding(m) != Forward::NONE || (now && m == names->free))) || cb_kind == CallableKind::VARIANT;
		const Variant nil;
		const bool has_acc = *kind == 3 && first + 1 < args.at.size() && type_of(*args.at[first + 1]) != Variant::NIL;
		const Variant &extra = *kind == 4 ? *args.at[first] : (has_acc ? *args.at[first + 1] : nil);
		const bool extra_hot = (*kind == 4 || has_acc) && (is_gone(extra) || reaches_old(extra));
		bool ok = true;
		if (*kind != 2 || p_items.size() >= 2) {
			for (int64_t i = 0; i < p_items.size() && ok; i++) {
				const Variant &item = array_item(p_items, i);
				if (forwards || extra_hot || is_gone(item) || reaches_old(item)) {
					ok = *kind == 1 ? run_with({ &item })
									: (*kind == 4 ? (run_with({ &item, &extra }) && run_with({ &extra, &item }))
												  : (has_acc ? run_with({ &extra, &item }) : run_with({ &item, &item })));
				}
			}
			if (ok && *kind != 1 && forwards && (reaches_old(p_items) || ((*kind == 4 || has_acc) && reaches_old(extra)))) {
				ok = false;
			}
		}
		locked = outer;
		return ok;
	}

	bool variant_method(Handed &args, Variant &r_target, const StringName &p_method, size_t first, bool check) {
		const size_t end = args.at.size();
		if (type_of(r_target) == Variant::SIGNAL && p_method == names->emit) {
			now = false;
			return lasting ? clean_all_deep(args, first) : signal(args, *static_cast<const Signal *>(inside(r_target)), first);
		}
		if (type_of(r_target) == Variant::ARRAY) {
			return lasting || array_method(*reinterpret_cast<const Array *>(payload(r_target)), p_method, args, first, check);
		}
		if (type_of(r_target) != Variant::CALLABLE) {
			return !(locked && any_old_in(args, first, end));
		}
		const uint8_t *kind = names->callable_methods.getptr(p_method);
		if (!kind) {
			return !(locked && any_old_in(args, first, end));
		}
		now = now && *kind <= 2;
		Callable inner = *static_cast<const Callable *>(inside(r_target));
		const auto run_inner = [&](Handed &a, size_t start, bool inner_check) {
			const bool ok = callable(a, inner, start, nullptr, inner_check);
			if (ok && !locked) {
				r_target = inner;
			}
			return ok;
		};
		if (*kind == 1 || *kind == 3) {
			return run_inner(args, first, check);
		}
		if (*kind == 2) {
			return end - first == 1 && type_of(*args.at[first]) == Variant::ARRAY
					? unpack_at(args, first, first, [&](Handed &inner_args) { return run_inner(inner_args, 0, check); })
					: (lasting ? clean_all_deep(args, first) : !(locked && any_old_in(args, first, end)));
		}
		if (*kind == 4) {
			return run_inner(args, first, locked);
		}
		return first >= end || (!(locked && reaches_old(*args.at[first])) && run_inner(args, first + 1, locked));
	}

	bool callable(Handed &args, Callable &target, size_t first, Object *sender, bool check) {
		if (!target.is_custom() && !sender) {
			Object *object = target.get_object();
			return !object || method(args, object, target.get_method(), first, check);
		}
		Object *object = nullptr;
		StringName name;
		std::vector<VariantEntry> variants;
		const CallableKind kind = classify(target, object, name, &variants, locked || lasting);
		if (kind == CallableKind::NONE || kind == CallableKind::SAFE) {
			return true;
		}
		const bool custom = target.is_custom();
		const int64_t bound = custom ? target.get_bound_arguments_count() : 0;
		const int64_t taken = custom ? target.get_unbound_arguments_count() : 0;
		const int64_t count = int64_t(args.at.size() - first) - taken;
		if (count < 0) {
			return true;
		}
		const auto dispatch = [&](Handed &a, size_t start, bool &r_target_changed) {
			if (kind == CallableKind::METHOD) {
				return method(a, object, name, start, check);
			}
			if (kind == CallableKind::VARIANT) {
				now = now && variants.size() == 1;
				for (VariantEntry &e : variants) {
					const bool prev = std::exchange(rebound, false);
					const bool ok = variant_method(a, e.target, e.method, start, check);
					if (ok && !locked && variants.size() == 1 && rebound) {
						r_target_changed = true;
					}
					rebound = prev || rebound;
					if (!ok) {
						return false;
					}
				}
				return true;
			}
			return !(locked && any_old_in(a, start, a.at.size()));
		};
		if (!bound && !taken && !sender) {
			bool target_changed = false;
			const bool ok = dispatch(args, first, target_changed);
			if (ok && target_changed) {
				target = make_variant_method(variants[0].target, variants[0]);
			}
			return ok;
		}
		// Godot 6b1d992 core/object/object.cpp:1336-1358, core/variant/callable_bind.cpp:103-150.
		Handed all;
		for (int64_t i = 0; i < count; i++) {
			all.take(*args.at[first + size_t(i)], false, false);
		}
		const Variant source = sender;
		if (sender) {
			all.take(source, false, false);
		}
		const size_t prefix = all.at.size();
		Array more = bound ? target.get_bound_arguments() : Array();
		for (int64_t i = 0; i < more.size(); i++) {
			all.take(array_item(more, i), !locked, false);
		}
		bool target_changed = false;
		const bool ok = dispatch(all, 0, target_changed);
		if (locked || !ok || (all.kept.empty() && !target_changed)) {
			return ok;
		}
		for (int64_t i = 0; i < count; i++) {
			if (all.at[size_t(i)] != args.at[first + size_t(i)]) {
				args.replace(first + size_t(i), *all.at[size_t(i)]);
			}
		}
		bool changed = target_changed;
		for (int64_t i = 0; i < bound; i++) {
			if (const Variant *now = all.at[prefix + size_t(i)]; now != &array_item(more, i)) {
				more[i] = *now;
				changed = true;
			}
		}
		if (changed) {
			if (kind == CallableKind::METHOD) {
				target = Callable(object, name).bindv(more);
			} else if (kind == CallableKind::VARIANT && variants.size() == 1) {
				target = make_variant_method(variants[0].target, variants[0]);
				if (bound) {
					target = target.bindv(more);
				}
			} else {
				return true;
			}
			if (taken) {
				target = target.unbind(taken);
			}
			rebound = true;
		}
		return true;
	}

	bool signal(Handed &args, const Signal &p_signal, size_t first) {
		Object *source = p_signal.get_object();
		if (!source || source->is_blocking_signals()) {
			return true;
		}
		if (!locked && !signal_reaches(p_signal, { args.at.begin() + ptrdiff_t(first), args.at.end() }, REACH_GONE | REACH_OLD)) {
			return true;
		}
		const Array connections = p_signal.get_connections();
		const bool outer = locked;
		locked = can_return = true;
		for (int64_t i = 0; i < connections.size(); i++) {
			const Dictionary &connection = *static_cast<const Dictionary *>(inside(array_item(connections, i)));
			Callable target = *static_cast<const Callable *>(inside(connection[names->callable]));
			Object *sender = int64_t(connection[names->flags]) & Object::CONNECT_APPEND_SOURCE_OBJECT ? source : nullptr;
			if (!callable(args, target, first, sender, true)) {
				locked = outer;
				return false;
			}
		}
		locked = outer;
		return true;
	}
};

bool Handed::rebind(Callable &r_callable) {
	if (!r_callable.is_custom() || (r_callable.get_object_id() && !r_callable.get_bound_arguments_count())) {
		return false;
	}
	Object *obj = nullptr;
	StringName name;
	const CallableKind kind = classify(r_callable, obj, name);
	if (kind == CallableKind::NONE || kind == CallableKind::OPAQUE) {
		return false;
	}
	const int64_t bound = r_callable.get_bound_arguments_count();
	if (kind == CallableKind::SAFE) {
		if (!bound) {
			return false;
		}
		Array more = r_callable.get_bound_arguments();
		bool changed = false;
		for (int64_t i = 0; i < more.size(); i++) {
			const Variant &item = array_item(more, i);
			if (is_old_pointer(item)) {
				more[i] = gone_item(*payload(item));
				changed = true;
			} else if (type_of(item) == Variant::CALLABLE) {
				if (Callable sub = *static_cast<const Callable *>(inside(item)); rebind(sub)) {
					more[i] = sub;
					changed = true;
				}
			}
		}
		if (!changed || !obj || name.is_empty() || r_callable.hash() != Callable(obj, name).hash()) {
			return false;
		}
		const int64_t taken = r_callable.get_unbound_arguments_count();
		r_callable = Callable(obj, name).bindv(more);
		if (taken) {
			r_callable = r_callable.unbind(taken);
		}
		return true;
	}
	if (kind == CallableKind::METHOD && !bound) {
		return false;
	}
	Reach reach;
	reach.want = REACH_OLD;
	reach.add_callable(r_callable, false);
	if (!reach.done()) {
		return false;
	}
	const Variant dropped;
	Handed args;
	args.at.assign(size_t(r_callable.get_unbound_arguments_count()), &dropped);
	Walk walk;
	walk.lasting = true;
	walk.callable(args, r_callable, 0, nullptr, false);
	return walk.rebound;
}

Start Handed::start(Object *p_object, const StringName &p_method) {
	Walk walk;
	walk.now = true;
	return walk.method(*this, p_object, p_method, 0, true) ? Start::SEND : walk.refusal;
}

Start Handed::start(Callable &r_callable) {
	Walk walk;
	walk.now = true;
	return walk.callable(*this, r_callable, 0, nullptr, true) ? Start::SEND : walk.refusal;
}

bool Handed::prepare(Callable &r_callable, bool p_check) {
	Walk walk;
	return walk.callable(*this, r_callable, 0, nullptr, p_check);
}

bool Handed::prepare(const Signal &p_signal) {
	Walk walk;
	return walk.signal(*this, p_signal, 0);
}

bool Handed::prepare(Object *p_object, Forward p_forward, bool p_deferred) {
	Walk walk;
	walk.deferred = p_deferred;
	return walk.forward(*this, p_object, p_forward, 0, false);
}

bool Handed::prepare_variant(Variant &r_target, const StringName &p_method) {
	Walk walk;
	return walk.variant_method(*this, r_target, p_method, 0, true);
}

} // namespace petrichor::library
