#include "compiler/scene/open_scene.h"

#include "compiler/scene/old_classes.h"

#include <algorithm>
#include <utility>

namespace petrichor::compiler::scene {

Path::Path(std::string_view p_text) {
	const size_t colon = p_text.find(':');
	if (colon != std::string_view::npos) {
		properties = p_text.substr(colon + 1);
		p_text = p_text.substr(0, colon);
	}
	absolute = p_text.substr(0, 1) == "/";
	while (!p_text.empty()) {
		const size_t slash = p_text.find('/');
		if (slash != 0) {
			names.push_back(p_text.substr(0, slash));
		}
		p_text = slash == std::string_view::npos ? std::string_view() : p_text.substr(slash + 1);
	}
}

uint32_t Open::child(uint32_t p_node, std::string_view p_name) const {
	for (const uint32_t child : nodes[p_node].children) {
		if (nodes[child].name == p_name) {
			return child;
		}
	}
	return NONE;
}

uint32_t Open::unique(uint32_t p_node, std::string_view p_name) const {
	for (const uint32_t owner : { p_node, nodes[p_node].owner }) {
		for (uint32_t i = 0; owner != NONE && i < nodes.size(); i++) {
			if (nodes[i].owner == owner && nodes[i].name == p_name && nodes[i].unique) {
				return i;
			}
		}
	}
	return NONE;
}

Reached Open::walk(uint32_t p_from, const Path &p_path) const {
	if (p_path.absolute) {
		return { Reached::Above, 0, 0 };
	}
	if (p_path.names.empty()) {
		return { Reached::Nowhere };
	}
	uint32_t node = p_from;
	for (size_t i = 0; i < p_path.names.size(); i++) {
		const std::string_view name = p_path.names[i];
		if (name == ".") {
			continue;
		}
		if (name == "..") {
			if (node == 0) {
				return { Reached::Above, 0, i + 1 };
			}
			node = nodes[node].parent;
			continue;
		}
		if (nodes[node].closed) {
			return { Reached::Unknown };
		}
		const uint32_t from = node;
		node = name[0] == '%' ? unique(node, name.substr(1)) : child(node, name);
		if (node == NONE) {
			return { from == 0 && name[0] == '%' ? Reached::OfOwner : Reached::Nowhere };
		}
	}
	return { Reached::Node, node };
}

uint32_t Open::scope(uint32_t p_node) const {
	if (p_node == 0 || nodes[p_node].instance) {
		return p_node;
	}
	return nodes[p_node].owner == NONE ? 0 : nodes[p_node].owner;
}

namespace {

using Opener = std::function<OpenPtr(uint32_t)>;

// Puts one file's layer on the scene that it inherits and those that it has instances of.
class Composer {
public:
	Composer(const FilePtr &p_file, const snapshot::EngineApiTable &p_engine, const Opener &p_open) :
			file_(p_file.get()), engine_(p_engine), open_(std::make_shared<Open>()) {
		open_->from.push_back(p_file);
		if (!file_->model) {
			open_->whole = false;
			return;
		}
		const SceneModel &model = *file_->model;
		open_->whole = file_->whole();
		for (uint32_t i = 0; i < model.nodes.size(); i++) {
			const Node &node = model.nodes[i];
			const uint32_t made = i == 0 ? root(node, p_open) : other(node, p_open);
			if (made != NONE) {
				store(made, node);
				if (i > 0 && (node.type != NONE || node.instance != NONE)) {
					claim(made); // It has just got its owner.
				}
			} else if (i == 0) {
				open_->whole = false;
				open_->nodes.clear();
				return;
			}
		}
		for (const Connection &connection : model.connections) {
			const uint32_t source = at(connection.from);
			if (source != NONE) {
				// The engine leaves out one that has no source, too.
				open_->links.push_back({ source, at(connection.to), file_, &connection });
			}
		}
		if (!open_->nodes.empty()) {
			put_in_order(0);
		}
	}

	OpenPtr take() { return std::move(open_); }

private:
	std::string_view text(uint32_t p_string) const { return file_->text(p_string); }

	uint32_t at(uint32_t p_path) const {
		if (open_->nodes.empty()) {
			return NONE;
		}
		const Path path(text(p_path));
		if (path.names.empty() && p_path != NONE && text(p_path) == "") {
			return NONE;
		}
		const Reached reached = open_->walk(0, path);
		return reached.kind == Reached::Node ? reached.node : NONE;
	}

	// The nodes of another scene, in this one. Its root is the first of them.
	uint32_t include(const Target &p_scene, const Opener &p_open) {
		const OpenPtr inner = p_scene.file ? p_open(*p_scene.file) : nullptr;
		if (inner) {
			open_->from.insert(open_->from.end(), inner->from.begin(), inner->from.end());
		}
		if (!inner || inner->nodes.empty()) {
			open_->whole = false;
			return NONE;
		}
		open_->whole = open_->whole && inner->whole;
		const uint32_t first = uint32_t(open_->nodes.size());
		const auto moved = [&](uint32_t p_node) { return p_node == NONE ? NONE : p_node + first; };
		for (Live node : inner->nodes) {
			node.parent = moved(node.parent);
			node.owner = moved(node.owner);
			for (uint32_t &child : node.children) {
				child += first;
			}
			open_->nodes.push_back(std::move(node));
		}
		for (const Link &link : inner->links) {
			open_->links.push_back({ link.source + first, moved(link.target), link.in, link.connection });
		}
		return first;
	}

	// Of a class that the engine does not have only that it is a node.
	std::string_view today(uint32_t p_type) {
		const std::string_view found = class_today(text(p_type), engine_);
		open_->whole = open_->whole && !found.empty();
		return found.empty() ? "Node" : found;
	}

	uint32_t create(std::string_view p_native) {
		Live made;
		made.native = p_native;
		made.cls_from = file_;
		open_->nodes.push_back(std::move(made));
		return uint32_t(open_->nodes.size() - 1);
	}

	uint32_t root(const Node &p_node, const Opener &p_open) {
		uint32_t made = NONE;
		if (p_node.instance != NONE) {
			made = include(file_->external_at(p_node.instance), p_open);
		} else if (p_node.type != NONE) {
			made = create(today(p_node.type));
			open_->nodes[made].place_from = file_;
		}
		if (made != NONE) {
			open_->nodes[made].name = text(p_node.name);
			open_->nodes[made].instance = false;
		}
		return made;
	}

	uint32_t other(const Node &p_node, const Opener &p_open) {
		uint32_t parent = at(p_node.parent_path);
		if (parent == NONE && p_node.parent_path != NONE) {
			parent = by_ids(p_node.parent_id_path);
		}
		if (parent == NONE) {
			return NONE;
		}
		uint32_t made = NONE;
		if (p_node.instance != NONE) {
			made = include(file_->external_at(p_node.instance), p_open);
		} else if (p_node.instance_placeholder != NONE) {
			made = create("InstancePlaceholder");
			open_->nodes[made].closed = true;
		} else if (p_node.type != NONE) {
			made = create(today(p_node.type));
		} else {
			// A node that an inner scene has, which this one only changes.
			made = open_->child(parent, text(p_node.name));
			return made == NONE ? by_id(parent, p_node.unique_id) : made;
		}
		if (made == NONE) {
			return NONE;
		}
		Live &node = open_->nodes[made];
		node.name = text(p_node.name);
		node.parent = parent;
		node.owner = p_node.owner_path == NONE ? 0 : at(p_node.owner_path);
		node.place_from = file_;
		node.instance = p_node.instance != NONE;
		std::vector<uint32_t> &siblings = open_->nodes[parent].children;
		const bool between = p_node.index >= 0 && size_t(p_node.index) < siblings.size();
		siblings.insert(between ? siblings.begin() + p_node.index : siblings.end(), made);
		return made;
	}

	// The engine's way to a node whose name an inner scene has changed.
	uint32_t by_id(uint32_t p_from, int32_t p_id) const {
		if (p_id == 0) {
			return NONE;
		}
		uint32_t owner = p_from;
		while (owner != 0 && !open_->nodes[owner].instance) {
			owner = open_->nodes[owner].parent;
		}
		return owned(owner, p_id);
	}
	uint32_t by_ids(const std::vector<int32_t> &p_ids) const {
		uint32_t node = p_ids.empty() ? NONE : 0;
		for (const int32_t id : p_ids) {
			node = node == NONE ? NONE : owned(node, id);
		}
		return node;
	}
	uint32_t owned(uint32_t p_owner, int32_t p_id) const {
		for (uint32_t i = 0; i < open_->nodes.size(); i++) {
			if ((i == p_owner || open_->nodes[i].owner == p_owner) && open_->nodes[i].unique_id == p_id) {
				return i;
			}
		}
		return NONE;
	}

	// The first node that claims a unique name of its owner has it. Any other one loses the
	// mark for good (scene/main/node.cpp:2266-2300 at 6b1d992).
	void claim(uint32_t p_node) {
		Live &live = open_->nodes[p_node];
		for (uint32_t i = 0; live.unique && live.owner != NONE && i < open_->nodes.size(); i++) {
			const Live &other = open_->nodes[i];
			live.unique = i == p_node || !other.unique || other.owner != live.owner || other.name != live.name;
		}
	}

	void store(uint32_t p_made, const Node &p_node) {
		Live &live = open_->nodes[p_made];
		if (p_node.unique_id != 0) {
			live.unique_id = p_node.unique_id;
		}
		live.header_from = file_;
		live.header = p_node.name_span;
		if (live.closed) {
			return;
		}
		if (p_node.script_setting != ScriptSetting::Inherited) {
			if (live.cls_from != file_) {
				live.script_inside = live.script;
			}
			live.script = std::nullopt;
			live.cls_from = file_;
			if (p_node.script_setting == ScriptSetting::Set) {
				const Value &script = file_->value(p_node.script);
				const Target target = script.kind == ValueKind::ExtResource ? file_->external_at(script.text) : Target();
				if (target.is_script()) {
					live.script = target.cls();
				} else {
					// It is not there, or stands in the scene itself.
					open_->whole = false;
				}
			}
		}
		for (uint32_t i = 0; i < p_node.property_count; i++) {
			const PropertyValue &property = file_->model->properties[p_node.first_property + i];
			const Given made{ text(property.name), file_, property.value, property.to_nodes, property.span };
			if (made.name == "unique_name_in_owner") {
				const Value &mark = file_->value(property.value);
				const bool was = live.unique;
				live.unique = mark.kind == ValueKind::Bool && mark.integer;
				if (!was && p_node.type == NONE && p_node.instance == NONE) {
					claim(p_made); // One of an inner scene has its owner already.
				}
			}
			const auto found = std::find_if(live.given.begin(), live.given.end(), [&](const Given &p_given) { return p_given.name == made.name; });
			if (found == live.given.end()) {
				live.given.push_back(made);
			} else {
				*found = made;
			}
		}
	}

	void put_in_order(uint32_t p_node) {
		// No recursion: a scene can be deeper than the stack.
		std::vector<uint32_t> left{ p_node };
		while (!left.empty()) {
			const uint32_t node = left.back();
			left.pop_back();
			open_->order.push_back(node);
			const std::vector<uint32_t> &children = open_->nodes[node].children;
			left.insert(left.end(), children.rbegin(), children.rend());
		}
	}

	const File *file_;
	const snapshot::EngineApiTable &engine_;
	std::shared_ptr<Open> open_;
};

} // namespace

OpenPtr compose(const FilePtr &p_file, const snapshot::EngineApiTable &p_engine, const std::function<OpenPtr(uint32_t)> &p_open) {
	return Composer(p_file, p_engine, p_open).take();
}

} // namespace petrichor::compiler::scene
