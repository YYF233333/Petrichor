#include "compiler/scene/saved_file.h"

#include "compiler/engine/host_facts.h"
#include "compiler/scene/old_classes.h"

#include <algorithm>
#include <cstring>
#include <tuple>

namespace petrichor::compiler::scene {

using front::wire::ConstVal;
using front::wire::View;

Resource own_resource(const File &p_file) {
	const SceneModel &model = *p_file.model;
	return { &p_file, p_file.text(model.type), model.first_own_property, model.own_property_count, {}, model.own_span };
}

Resource sub_resource(const File &p_file, uint32_t p_id) {
	const auto found = p_file.subs.find(p_file.text(p_id));
	if (found == p_file.subs.end()) {
		return {};
	}
	const SubResource &sub = p_file.model->sub_resources[found->second];
	return { &p_file, p_file.text(sub.type), sub.first_property, sub.property_count, {}, sub.span };
}

bool engine_inherits(const snapshot::EngineApiTable &p_engine, std::string_view p_class, std::string_view p_base) {
	const snapshot::EngineClass *cls = p_engine.find_class(p_class);
	while (cls && cls->name != p_base) {
		cls = cls->parent.empty() ? nullptr : p_engine.find_class(cls->parent);
	}
	return cls;
}

namespace {

Resource inline_resource(const File &p_file, const Value &p_value) {
	Resource made{ &p_file, p_file.text(p_value.text), 0, 0, {}, p_value.span };
	for (uint32_t i = 0; i < p_value.child_count; i++) {
		made.values.push_back(p_file.model->children[p_value.first_child + i]);
	}
	return made;
}

// What stands behind a value that is a resource with its properties at hand.
Resource resource_in(const File &p_in, const Value &p_value, const Around &p_around, std::vector<FilePtr> &r_from) {
	switch (p_value.kind) {
		case ValueKind::SubResource:
			return sub_resource(p_in, p_value.text);
		case ValueKind::Object:
			return inline_resource(p_in, p_value);
		case ValueKind::ExtResource: {
			const Target of = p_in.external_at(p_value.text);
			if (!of.file || (of.kind != snapshot::FileKind::TextResource && of.kind != snapshot::FileKind::BinaryResource)) {
				return {};
			}
			const FilePtr other = p_around.file(*of.file);
			if (!other) {
				return {};
			}
			r_from.push_back(other);
			return other->model ? own_resource(*other) : Resource();
		}
		default:
			return {};
	}
}

// Turns the values of files into those of the language's facts, and numbers the objects
// that they lead to.
class Values {
public:
	Values(base::NameTable &p_names, const snapshot::EngineApiTable &p_engine, const Open *p_open) :
			names_(p_names), engine_(p_engine), open_(p_open) {
		if (p_open) {
			places_.resize(p_open->nodes.size(), 0);
			for (uint32_t i = 0; i < p_open->order.size(); i++) {
				places_[p_open->order[i]] = i;
			}
		}
	}

	struct Found {
		Resource resource;
		uint32_t scope;
	};
	// The resources behind the objects, from `first` on.
	std::vector<Found> found;
	uint32_t first = 0;

	uint32_t place(uint32_t p_node) const { return places_[p_node]; }

	uint32_t add(Resource p_resource, uint32_t p_scope) {
		const void *key = p_resource.values.empty() ? static_cast<const void *>(p_resource.in->model->properties.data() + p_resource.first) : &p_resource.in->value(p_resource.values[0]);
		// Two without a property differ by their headers.
		const auto [at, is_new] = numbers_.try_emplace({ key, p_resource.header.begin, p_resource.local() ? p_scope : NONE }, first + uint32_t(found.size()));
		if (is_new) {
			found.push_back({ std::move(p_resource), p_scope });
		}
		return at->second;
	}

	// `p_node` is the one that stores it, from which the paths to nodes start.
	ConstVal value(const File &p_in, uint32_t p_value, uint32_t p_scope, bool p_to_nodes = false, uint32_t p_node = NONE) {
		const Value &value = p_in.value(p_value);
		const auto text = [&] { return std::string(p_in.text(value.text)); };
		const auto file = [&](const Target &p_target) { return p_target.file ? ConstVal{ ConstVal::Resource{ *p_target.file } } : ConstVal{ ConstVal::Later{} }; };
		const auto inner = [&](uint32_t p_index) { return this->value(p_in, p_in.model->children[value.first_child + p_index], p_scope, p_to_nodes, p_node); };
		switch (value.kind) {
			case ValueKind::Nil:
				return { ConstVal::None{} };
			case ValueKind::Bool:
				return { ConstVal::Bool{ value.integer != 0 } };
			case ValueKind::Int:
				return { ConstVal::Int{ value.integer } };
			case ValueKind::Float: {
				ConstVal::Float made;
				std::memcpy(&made.bits, &value.real, sizeof(made.bits));
				return { made };
			}
			case ValueKind::String:
				return { ConstVal::String{ text() } };
			case ValueKind::StringName:
				return { ConstVal::StringName{ text() } };
			case ValueKind::NodePath:
				return p_to_nodes ? node(p_node, p_in.text(value.text)) : ConstVal{ ConstVal::NodePath{ text() } };
			case ValueKind::Construct: {
				const std::optional<wire::Builtin> type = engine::value_type(p_in.text(value.text));
				return type ? ConstVal{ ConstVal::Value{ *type } } : ConstVal{ ConstVal::Later{} };
			}
			case ValueKind::Array: {
				ConstVal::Array made;
				if (value.types == 1 && !(made.of = type(p_in, p_in.model->children[value.first_child]))) {
					return { ConstVal::Later{} };
				}
				for (uint32_t i = value.types; i < value.child_count; i++) {
					made.vs.push_back(inner(i));
				}
				return { std::move(made) };
			}
			case ValueKind::Dictionary: {
				ConstVal::Dict made;
				if (value.types == 2) {
					const std::optional<View> key = type(p_in, p_in.model->children[value.first_child]);
					const std::optional<View> of = type(p_in, p_in.model->children[value.first_child + 1]);
					if (!key || !of) {
						return { ConstVal::Later{} };
					}
					made.of = { *key, *of };
				}
				for (uint32_t i = value.types; i + 1 < value.child_count; i += 2) {
					ConstVal key = inner(i);
					made.kvs.emplace_back(std::move(key), inner(i + 1));
				}
				return { std::move(made) };
			}
			case ValueKind::ExtResource:
				return file(p_in.external_at(value.text));
			case ValueKind::File: {
				const auto path = p_in.paths.find(text());
				return file(path == p_in.paths.end() ? Target() : path->second);
			}
			case ValueKind::SubResource: {
				Resource of = sub_resource(p_in, value.text);
				return of ? ConstVal{ ConstVal::Object{ add(std::move(of), p_scope) } } : ConstVal{ ConstVal::Later{} };
			}
			case ValueKind::Object:
				return { ConstVal::Object{ add(inline_resource(p_in, value), p_scope) } };
			case ValueKind::Property:
			case ValueKind::Type:
			case ValueKind::Unread:
				break;
		}
		return { ConstVal::Later{} };
	}

private:
	// A null where the path leads to no node (SceneState::_instantiate).
	ConstVal node(uint32_t p_from, std::string_view p_path) const {
		if (!open_ || p_from == NONE) {
			return { ConstVal::Later{} };
		}
		const Reached reached = open_->walk(p_from, Path(p_path));
		if (reached.kind == Reached::Node) {
			return { ConstVal::Object{ places_[reached.node] } };
		}
		// The engine looks for it while the root has no owner yet.
		const bool nowhere = reached.kind == Reached::Nowhere || reached.kind == Reached::OfOwner;
		return nowhere && open_->whole ? ConstVal{ ConstVal::None{} } : ConstVal{ ConstVal::Later{} };
	}

	// The type of a typed container's elements.
	std::optional<View> type(const File &p_in, uint32_t p_type) {
		const Value &written = p_in.value(p_type);
		if (written.kind == ValueKind::ExtResource) {
			const Target script = p_in.external_at(written.text);
			return script.is_script() ? std::optional<View>(View{ View::Cls{ script.cls(), {} } }) : std::nullopt;
		}
		if (written.kind != ValueKind::Type) {
			return std::nullopt;
		}
		const std::string_view name = p_in.text(written.text);
		if (const std::optional<wire::Builtin> builtin = engine::value_type(name)) {
			return View{ View::Builtin{ *builtin } };
		}
		if (!engine_.find_class(name)) {
			return std::nullopt;
		}
		return View{ View::Cls{ wire::ClassRef{ wire::ClassRef::Engine{ names_.intern(name).index() } }, {} } };
	}

	base::NameTable &names_;
	const snapshot::EngineApiTable &engine_;
	const Open *open_;
	std::vector<uint32_t> places_;
	std::map<std::tuple<const void *, uint32_t, uint32_t>, uint32_t> numbers_;
};

} // namespace

std::shared_ptr<Built> build(const FilePtr &p_file, const OpenPtr &p_open, wire::SavedRole p_role, const Around &p_around) {
	const FilePtr &self = p_file;
	const bool is_scene = p_open != nullptr;
	const auto made = std::make_shared<Built>();
	const auto saved = std::make_shared<wire::Saved>();
	made->from.push_back(self);
	if (is_scene) {
		made->open = p_open;
		made->from.insert(made->from.end(), made->open->from.begin(), made->open->from.end());
	}
	saved->partial_ = !self->whole() || (is_scene && !made->open->whole);
	saved->role = p_role;

	const Open *opened = made->open.get();
	const auto resource = [&](const File &p_in, const Value &p_value) { return resource_in(p_in, p_value, p_around, made->from); };
	Values values(p_around.names, p_around.engine, opened);
	const auto name = [&](std::string_view p_text) { return p_around.names.intern(p_text).index(); };
	const auto give = [&](wire::SavedObject &r_object, uint32_t p_index, std::string_view p_name, ConstVal p_value, bool p_own, Span p_span) {
		r_object.given.push_back({ std::string(p_name), std::move(p_value), p_own });
		if (p_own) {
			made->given.emplace(std::make_pair(p_index, std::string(p_name)), p_span);
		}
	};
	if (is_scene) {
		values.first = uint32_t(opened->order.size());
		for (const uint32_t at : opened->order) {
			const Live &live = opened->nodes[at];
			wire::SavedObject object;
			std::string path;
			for (uint32_t node = at; node != 0; node = opened->nodes[node].parent) {
				path = std::string(opened->nodes[node].name) + (path.empty() ? "" : "/") + path;
			}
			object.path = path.empty() ? "." : path;
			object.cls = { name(live.native), live.script };
			object.parent = live.parent == NONE ? std::nullopt : std::optional<uint32_t>(values.place(live.parent));
			object.owner = live.owner == NONE ? std::nullopt : std::optional<uint32_t>(values.place(live.owner));
			object.own = live.cls_from == self.get();
			if (object.own && live.script_inside) {
				object.was = wire::NodeClass{ object.cls.native, *live.script_inside };
			}
			object.placed = live.place_from == self.get();
			const uint32_t index = uint32_t(saved->objects.size());
			for (const Given &given : live.given) {
				give(object, index, given.name, values.value(*given.in, given.value, opened->scope(at), given.to_nodes, at), given.in == self.get(), given.span);
			}
			saved->objects.push_back(std::move(object));
			made->objects.push_back(live.header_from == self.get() ? live.header : Span());
		}
	} else {
		values.add(own_resource(*self), 0);
	}

	const auto resources = [&] {
		for (size_t i = saved->objects.size() - values.first; i < values.found.size(); i++) {
			const Values::Found found = values.found[i];
			const bool own = found.resource.in == self.get();
			wire::SavedObject object;
			const std::string_view native = class_today(found.resource.type, p_around.engine);
			object.cls.native = name(native.empty() ? "Resource" : native);
			saved->partial_ = saved->partial_ || native.empty();
			object.own = own;
			object.placed = own;
			const uint32_t index = uint32_t(saved->objects.size());
			found.resource.each([&](std::string_view p_name, uint32_t p_value, Span p_span) {
				if (p_name != "script") {
					give(object, index, p_name, values.value(*found.resource.in, p_value, found.scope), own, p_span);
					return;
				}
				const Value &script = found.resource.in->value(p_value);
				const Target target = script.kind == ValueKind::ExtResource ? found.resource.in->external_at(script.text) : Target();
				if (target.is_script()) {
					object.cls.script = target.cls();
				} else if (script.kind != ValueKind::Nil) {
					saved->partial_ = true;
				}
			});
			saved->objects.push_back(std::move(object));
			made->objects.push_back(own ? found.resource.header : Span());
		}
	};
	resources();

	if (is_scene) {
		for (const Link &link : opened->links) {
			const Connection &connection = *link.connection;
			wire::SavedConnection written;
			written.source = values.place(link.source);
			written.signal = link.in->text(connection.signal);
			written.target = link.target == NONE ? std::nullopt : std::optional<uint32_t>(values.place(link.target));
			written.method = link.in->text(connection.method);
			written.flags = connection.flags;
			written.unbinds = uint32_t(std::max(connection.unbinds, 0));
			for (const uint32_t bind : connection.binds) {
				written.binds.push_back(values.value(*link.in, bind, 0));
			}
			written.own = link.in == self.get();
			saved->connections.push_back(std::move(written));
			made->connections.emplace_back(written.own ? connection.signal_span : Span(), written.own ? connection.method_span : Span());
		}

		// What an animation or a synchronizer names begins at the node that a path leads to,
		// the parent of the player if it says nothing else
		// (scene/animation/animation_mixer.cpp:678,
		// modules/multiplayer/multiplayer_synchronizer.h:55 at 6b1d992).
		const auto base_of = [&](uint32_t p_node, std::string_view p_property) {
			const Given *given = opened->nodes[p_node].find(p_property);
			const Value *value = given ? &given->in->value(given->value) : nullptr;
			return opened->walk(p_node, Path(value && value->text != NONE ? given->in->text(value->text) : std::string_view("..")));
		};
		// `p_text` is a path with the property after a colon, or without a property and with
		// the name of a method.
		const auto use = [&](const Reached &p_base, bool p_own, const File &p_in, const Value &p_path, const Value *p_method, const Value *p_args) {
			const Path path(p_in.text(p_path.text));
			if (!p_method && path.properties.empty()) {
				return;
			}
			Reached target = p_base;
			if (p_base.kind == Reached::Node && !path.empty()) {
				target = opened->walk(p_base.node, path);
			}
			if (target.kind == Reached::Above || target.kind == Reached::OfOwner || target.kind == Reached::Unknown || path.absolute) {
				return; // Whatever stands around the scene.
			}
			wire::SavedUse written;
			written.target = target.kind == Reached::Node ? std::optional<uint32_t>(values.place(target.node)) : std::nullopt;
			written.kind = p_method ? wire::NameKind::Method : wire::NameKind::Property;
			written.name = p_method ? p_in.text(p_method->text) : path.properties;
			for (uint32_t i = p_args ? p_args->types : 0; p_args && i < p_args->child_count; i++) {
				written.args.push_back(values.value(p_in, p_in.model->children[p_args->first_child + i], 0));
			}
			written.own = p_own;
			Span span = p_method ? p_method->span : p_path.span;
			if (!p_method && span.size() > path.properties.size()) {
				span.begin = span.end - uint32_t(path.properties.size());
			}
			const auto holder = std::find_if(made->from.begin(), made->from.end(), [&](const FilePtr &p_file) { return p_file.get() == &p_in; });
			made->uses.emplace_back(*holder, written.own ? span : Span());
			saved->uses.push_back(std::move(written));
		};
		const auto entry = [](const File &p_in, const Value &p_dictionary, std::string_view p_key) -> const Value * {
			for (uint32_t i = p_dictionary.types; p_dictionary.kind == ValueKind::Dictionary && i + 1 < p_dictionary.child_count; i += 2) {
				const Value &key = p_in.value(p_in.model->children[p_dictionary.first_child + i]);
				if (key.text != NONE && p_in.text(key.text) == p_key) {
					return &p_in.value(p_in.model->children[p_dictionary.first_child + i + 1]);
				}
			}
			return nullptr;
		};
		const auto animation = [&](const Reached &p_base, bool p_own, const Resource &p_animation) {
			if (!p_animation) {
				return;
			}
			const File &in = *p_animation.in;
			for (uint32_t track = 0;; track++) {
				const std::string prefix = "tracks/" + std::to_string(track) + "/";
				const Value *type = p_animation.find(prefix + "type");
				const Value *path = p_animation.find(prefix + "path");
				if (!type) {
					break;
				}
				const std::string_view kind = in.text(type->text);
				if (!path || path->text == NONE) {
					continue;
				}
				if (kind == "value" || kind == "bezier") {
					use(p_base, p_own, in, *path, nullptr, nullptr);
				} else if (kind == "method") {
					const Value *keys = p_animation.find(prefix + "keys");
					const Value *list = keys ? entry(in, *keys, "values") : nullptr;
					for (uint32_t i = list ? list->types : 0; list && i < list->child_count; i++) {
						const Value &call = in.value(in.model->children[list->first_child + i]);
						const Value *method = entry(in, call, "method");
						if (method && method->text != NONE) {
							use(p_base, p_own, in, *path, method, entry(in, call, "args"));
						}
					}
				}
			}
		};
		const auto library = [&](const Reached &p_base, bool p_own, const Resource &p_library) {
			const Value *data = p_library ? p_library.find("_data") : nullptr;
			for (uint32_t i = data ? data->types : 0; data && i + 1 < data->child_count; i += 2) {
				animation(p_base, p_own, resource(*p_library.in, p_library.in->value(p_library.in->model->children[data->first_child + i + 1])));
			}
		};
		for (const uint32_t at : opened->order) {
			const Live &live = opened->nodes[at];
			const bool plays = engine_inherits(p_around.engine, live.native, "AnimationMixer");
			if (!plays && !engine_inherits(p_around.engine, live.native, "MultiplayerSynchronizer")) {
				continue;
			}
			const Reached start = base_of(at, plays ? "root_node" : "root_path");
			for (const Given &given : live.given) {
				const Value &value = given.in->value(given.value);
				const bool own = given.in == self.get();
				if (plays && given.name == "libraries") {
					for (uint32_t i = value.types; value.kind == ValueKind::Dictionary && i + 1 < value.child_count; i += 2) {
						library(start, own, resource(*given.in, given.in->value(given.in->model->children[value.first_child + i + 1])));
					}
				} else if (plays && given.name.substr(0, 10) == "libraries/") {
					library(start, own, resource(*given.in, value));
				} else if (plays && given.name.substr(0, 6) == "anims/") {
					animation(start, own, resource(*given.in, value));
				} else if (!plays && given.name == "replication_config") {
					const Resource config = resource(*given.in, value);
					for (uint32_t i = 0; config; i++) {
						const Value *path = config.find("properties/" + std::to_string(i) + "/path");
						if (!path) {
							break;
						}
						if (path->text != NONE) {
							use(start, own, *config.in, *path, nullptr, nullptr);
						}
					}
				}
			}
		}
		// Those that a bind or an argument leads to.
		resources();
	}
	made->saved = saved;
	return made;
}

} // namespace petrichor::compiler::scene
