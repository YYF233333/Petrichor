#include "compiler/scene/scene_facts.h"

#include "compiler/engine/host_facts.h"

#include <algorithm>
#include <cstring>
#include <map>
#include <mutex>
#include <set>
#include <string>
#include <tuple>
#include <unordered_map>
#include <utility>
#include <variant>

namespace petrichor::compiler::scene {

namespace wire = front::wire;
using base::Span;
using front::Answer;
using front::Missing;
using front::wire::ConstVal;
using front::wire::View;
using snapshot::FileKind;
using snapshot::FileState;

namespace {

/* Files by themselves */

// What a file names in another place of the project.
struct Target {
	std::optional<uint32_t> file; // None where no file is there.
	FileKind kind = FileKind::Other;
	bool operator==(const Target &p_other) const { return file == p_other.file && kind == p_other.kind; }

	bool is_script() const { return file && names::is_script(kind); }
	// Every way to a script names its class so (names/name_facts.h).
	wire::ClassRef cls() const { return wire::ClassRef{ wire::ClassRef::Script{ { *file, 0 } } }; }
};

// A scene or resource file as it stands, and where its references lead. As long as
// nothing of that changes, every state has the same object.
struct File {
	uint32_t number = 0;
	std::shared_ptr<const SceneModel> model; // Null where nothing of it can be read.
	std::optional<snapshot::SceneModelRequest> request; // What would read it.
	std::unordered_map<std::string_view, Target> external; // By the ids in the file.
	std::unordered_map<std::string_view, uint32_t> subs;
	std::map<std::string, Target> paths; // What it names by a path alone.
	std::vector<uint32_t> names; // The other files, in any of these ways.

	bool same(const File &p_other) const {
		return model == p_other.model && request.has_value() == p_other.request.has_value() && external == p_other.external && paths == p_other.paths && (!request || request->content == p_other.request->content);
	}
	bool whole() const { return model && model->diagnostics.empty(); }
	std::string_view text(uint32_t p_string) const { return p_string == NONE ? std::string_view() : std::string_view(model->string(p_string)); }
	const Value &value(uint32_t p_index) const { return model->values[p_index]; }
	Target external_at(uint32_t p_id) const {
		const auto found = external.find(text(p_id));
		return found == external.end() ? Target() : found->second;
	}
};
using FilePtr = std::shared_ptr<const File>;

/* Node paths */

// core/string/node_path.cpp at 6b1d992
struct Path {
	bool absolute = false;
	std::vector<std::string_view> names;
	std::string_view properties; // `a:b` after the first colon.

	explicit Path(std::string_view p_text) {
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
	bool empty() const { return !absolute && names.empty(); }
};

/* Scenes as they open */

struct Given {
	std::string_view name;
	const File *in = nullptr; // Which file stores it.
	uint32_t value = 0;
	bool to_nodes = false;
	Span span;
};

struct Live {
	std::string_view name;
	std::string_view native;
	std::optional<wire::ClassRef> script;
	uint32_t parent = NONE;
	uint32_t owner = NONE;
	std::vector<uint32_t> children;
	int32_t unique_id = 0;
	bool instance = false; // The root of one.
	bool closed = false; // Stands for a scene that the game loads later.
	std::vector<Given> given;
	// The last file that gave it its class or script, that put it where it is, and that
	// has a header for it, by which a report shows it.
	const File *cls_from = nullptr;
	const File *place_from = nullptr;
	const File *header_from = nullptr;
	Span header;

	const Given *find(std::string_view p_name) const {
		const auto found = std::find_if(given.begin(), given.end(), [&](const Given &p_given) { return p_given.name == p_name; });
		return found == given.end() ? nullptr : &*found;
	}
	bool flag(std::string_view p_name) const {
		const Given *found = find(p_name);
		return found && found->in->value(found->value).kind == ValueKind::Bool && found->in->value(found->value).integer;
	}
};

struct Link {
	uint32_t source;
	uint32_t target; // NONE where no node is there.
	const File *in;
	const Connection *connection;
};

// Where a path leads that begins at a node.
struct Reached {
	enum Kind : uint8_t {
		Node,
		Nowhere,
		Above, // Out of the scene, with the names from `rest` on left.
		Unknown, // Into something that is not in the project's files.
	};
	Kind kind;
	uint32_t node = 0;
	size_t rest = 0;
};

struct Open {
	std::vector<Live> nodes; // The root first; `order` has them as the tree does.
	std::vector<uint32_t> order;
	std::vector<Link> links;
	bool whole = true;
	std::vector<FilePtr> from; // Every file that it rests on. They hold what the rest points to.

	uint32_t child(uint32_t p_node, std::string_view p_name) const {
		for (const uint32_t child : nodes[p_node].children) {
			if (nodes[child].name == p_name) {
				return child;
			}
		}
		return NONE;
	}

	// `%Name` among those that the node owns, or its owner
	// (scene/main/node.cpp:1905-1965 at 6b1d992).
	uint32_t unique(uint32_t p_node, std::string_view p_name) const {
		for (const uint32_t owner : { p_node, nodes[p_node].owner }) {
			for (uint32_t i = 0; owner != NONE && i < nodes.size(); i++) {
				if (nodes[i].owner == owner && nodes[i].name == p_name && nodes[i].flag("unique_name_in_owner")) {
					return i;
				}
			}
		}
		return NONE;
	}

	Reached walk(uint32_t p_from, const Path &p_path) const {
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
			node = name[0] == '%' ? unique(node, name.substr(1)) : child(node, name);
			if (node == NONE) {
				return { Reached::Nowhere };
			}
		}
		return { Reached::Node, node };
	}

	// The scene that a node belongs to, by which copies of a resource are apart
	// (SceneState::make_local_resource, scene/resources/packed_scene.cpp at 6b1d992).
	uint32_t scope(uint32_t p_node) const {
		if (p_node == 0 || nodes[p_node].instance) {
			return p_node;
		}
		return nodes[p_node].owner == NONE ? 0 : nodes[p_node].owner;
	}
};
using OpenPtr = std::shared_ptr<const Open>;

// Puts one file's layer on the scene that it inherits and those that it has instances of,
// in the order of SceneState::_instantiate (scene/resources/packed_scene.cpp at 6b1d992).
class Composer {
public:
	// `p_open` gives another scene as it opens, or null.
	template <typename F>
	Composer(const FilePtr &p_file, F &&p_open) :
			file_(p_file.get()), open_(std::make_shared<Open>()) {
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
	template <typename F>
	uint32_t include(const Target &p_scene, F &&p_open) {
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

	uint32_t create(std::string_view p_native) {
		Live made;
		made.native = p_native;
		made.cls_from = file_;
		open_->nodes.push_back(std::move(made));
		return uint32_t(open_->nodes.size() - 1);
	}

	template <typename F>
	uint32_t root(const Node &p_node, F &&p_open) {
		uint32_t made = NONE;
		if (p_node.instance != NONE) {
			made = include(file_->external_at(p_node.instance), p_open);
		} else if (p_node.type != NONE) {
			made = create(text(p_node.type));
			open_->nodes[made].place_from = file_;
		}
		if (made != NONE) {
			open_->nodes[made].name = text(p_node.name);
			open_->nodes[made].instance = false;
		}
		return made;
	}

	template <typename F>
	uint32_t other(const Node &p_node, F &&p_open) {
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
			made = create(text(p_node.type));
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

	void store(uint32_t p_made, const Node &p_node) {
		Live &live = open_->nodes[p_made];
		if (p_node.unique_id != 0) {
			live.unique_id = p_node.unique_id;
		}
		live.header_from = file_;
		live.header = p_node.span;
		if (live.closed) {
			return;
		}
		if (p_node.script_setting != ScriptSetting::Inherited) {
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
	std::shared_ptr<Open> open_;
};

/* What they store */

// The properties of a resource without a file of its own, or of a resource file.
struct Resource {
	const File *in = nullptr;
	std::string_view type;
	uint32_t first = 0;
	uint32_t count = 0;
	std::vector<uint32_t> values; // Of a resource that stands in a value: its properties.
	Span header;

	explicit operator bool() const { return in; }

	template <typename F>
	void each(F &&p_take) const {
		for (uint32_t i = 0; i < count; i++) {
			const PropertyValue &property = in->model->properties[first + i];
			p_take(in->text(property.name), property.value, property.span);
		}
		for (const uint32_t at : values) {
			const Value &property = in->value(at);
			p_take(in->text(property.text), in->model->children[property.first_child], property.span);
		}
	}
	const Value *find(std::string_view p_name) const {
		const Value *found = nullptr;
		each([&](std::string_view p_property, uint32_t p_value, Span) {
			if (p_property == p_name) {
				found = &in->value(p_value);
			}
		});
		return found;
	}
	bool local() const {
		const Value *flag = find("resource_local_to_scene");
		return flag && flag->kind == ValueKind::Bool && flag->integer;
	}
};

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

Resource inline_resource(const File &p_file, const Value &p_value) {
	Resource made{ &p_file, p_file.text(p_value.text), 0, 0, {}, p_value.span };
	for (uint32_t i = 0; i < p_value.child_count; i++) {
		made.values.push_back(p_file.model->children[p_value.first_child + i]);
	}
	return made;
}

// The answer to `saved`, and what a report needs beside it.
struct Built {
	std::shared_ptr<const wire::Saved> saved;
	OpenPtr open; // Of a scene.
	std::vector<FilePtr> from;
	uint64_t since = 1;

	// Where each part stands that the file writes itself.
	std::vector<Span> objects;
	std::map<std::pair<uint32_t, std::string>, Span> given;
	std::vector<std::pair<Span, Span>> connections;
	std::vector<Span> uses;
};

// How often a scene has a resource: one that stands in a file by its place there, one with a
// file of its own by the file. With `scope` where each instance has its own copy.
using Identity = std::tuple<const File *, const void *, uint32_t, uint32_t>;

} // namespace

struct SceneFacts::Data {
	struct Root {
		std::optional<wire::ClassRef> cls;
		uint64_t since = 1;
	};

	base::ProjectTables *tables = nullptr;
	std::shared_ptr<const snapshot::Snapshot> snapshot;
	const snapshot::InputStore *inputs = nullptr;
	uint64_t revision = 1;

	// Of this state, as far as somebody has asked, and of the states before, which count
	// again if nothing has changed.
	mutable std::mutex mutex;
	mutable std::unordered_map<uint32_t, FilePtr> files, files_before;
	mutable std::unordered_map<uint32_t, OpenPtr> opens, opens_before;
	mutable std::unordered_map<uint32_t, std::shared_ptr<const Built>> built, built_before;
	mutable std::unordered_map<uint32_t, Root> roots, roots_before;
	// The paths in the strings of a script, by its text.
	using Strings = std::pair<base::Fingerprint, std::shared_ptr<const std::vector<std::string>>>;
	mutable std::unordered_map<uint32_t, Strings> strings;
	mutable std::optional<std::set<uint32_t>> named;
	mutable bool unread = false; // Some binary file may name others, too.
	mutable std::set<uint32_t> opening;
	mutable std::optional<snapshot::InputRequest> waits;

	std::string_view path_of(uint32_t p_file) const { return tables->paths.text(tables->paths.at(p_file)); }

	/* Files */

	Target target(uint32_t p_within, std::string_view p_path) const {
		const std::optional<uint32_t> found = names::find_file(*tables, *snapshot, p_within, p_path);
		const snapshot::FileEntry *entry = found ? snapshot->file(tables->paths.at(*found)) : nullptr;
		return entry && entry->state != FileState::Missing ? Target{ found, entry->kind } : Target();
	}

	FilePtr file(uint32_t p_file) const {
		if (const auto found = files.find(p_file); found != files.end()) {
			return found->second;
		}
		const auto made = std::make_shared<File>();
		made->number = p_file;
		const base::FileId id = tables->paths.at(p_file);
		const snapshot::FileEntry *entry = snapshot->file(id);
		const auto then = files_before.find(p_file);
		if (entry && entry->state == FileState::Present) {
			made->model = snapshot->scene_model({ id, "" });
			const bool text = entry->kind == FileKind::TextScene || entry->kind == FileKind::TextResource;
			if (!made->model && text && entry->text) {
				const bool kept = then != files_before.end() && then->second->model && then->second->model->origin == Origin::Text && then->second->model->content == entry->text->fingerprint();
				made->model = kept ? then->second->model : read_text({ id, "" }, *entry->text);
			} else if (!made->model) {
				made->model = inputs->scene_model(id, "", entry->fingerprint());
				if (!made->model) {
					made->request = snapshot::SceneModelRequest{ id, "", entry->fingerprint() };
				}
			}
		}
		if (made->model) {
			resolve(*made);
		}
		const FilePtr result = then != files_before.end() && then->second->same(*made) ? then->second : made;
		files.emplace(p_file, result);
		return result;
	}

	void resolve(File &r_file) const {
		const SceneModel &model = *r_file.model;
		const auto name = [&](const Target &p_target) {
			if (p_target.file && *p_target.file != r_file.number) {
				r_file.names.push_back(*p_target.file);
			}
			return p_target;
		};
		for (const ExtResource &external : model.ext_resources) {
			// The uid counts where a file has it
			// (scene/resources/resource_format_text.cpp:416-437 at 6b1d992).
			Target found = external.uid == NONE ? Target() : target(r_file.number, model.string(external.uid));
			if (!found.file) {
				found = target(r_file.number, r_file.text(external.path));
			}
			r_file.external[r_file.text(external.id)] = name(found);
		}
		for (uint32_t i = 0; i < model.sub_resources.size(); i++) {
			r_file.subs[r_file.text(model.sub_resources[i].id)] = i;
		}
		const auto by_path = [&](uint32_t p_path) {
			if (p_path != NONE) {
				r_file.paths[model.string(p_path)] = name(target(r_file.number, model.string(p_path)));
			}
		};
		for (const Node &node : model.nodes) {
			by_path(node.instance_placeholder);
		}
		for (const Value &value : model.values) {
			if (value.kind == ValueKind::File) {
				by_path(value.text);
			}
		}
	}

	// The model that the engine has to read before anything about the file is known.
	bool ready(const File &p_file) const {
		if (p_file.request && !waits) {
			waits = *p_file.request;
		}
		return !p_file.request;
	}

	static bool is_scene(FileKind p_kind) { return p_kind == FileKind::TextScene || p_kind == FileKind::BinaryScene; }
	static bool is_resource(FileKind p_kind) { return p_kind == FileKind::TextResource || p_kind == FileKind::BinaryResource; }

	/* Open scenes */

	bool current(const std::vector<FilePtr> &p_from) const {
		return std::all_of(p_from.begin(), p_from.end(), [&](const FilePtr &p_file) { return file(p_file->number) == p_file; });
	}

	// Null for a scene that has itself inside, and while the engine has to read one.
	OpenPtr open(uint32_t p_file) const {
		if (const auto found = opens.find(p_file); found != opens.end()) {
			return found->second;
		}
		if (const auto then = opens_before.find(p_file); then != opens_before.end() && current(then->second->from)) {
			return opens.emplace(p_file, then->second).first->second;
		}
		const FilePtr self = file(p_file);
		if (!ready(*self) || !opening.insert(p_file).second) {
			return nullptr;
		}
		const OpenPtr made = Composer(self, [&](uint32_t p_inner) { return open(p_inner); }).take();
		opening.erase(p_file);
		if (!waits && opening.empty()) {
			opens.emplace(p_file, made);
		} else if (!waits && made->whole) {
			// One that was cut short because it is inside itself is not what it is alone.
			opens.emplace(p_file, made);
		}
		return made;
	}

	/* Classes */

	std::optional<wire::ClassRef> root_class(uint32_t p_file, int p_depth = 0) const {
		const FilePtr self = file(p_file);
		if (!ready(*self) || !self->model || p_depth > 256) {
			return std::nullopt;
		}
		if (self->model->kind == ModelKind::Resource && self->model->type != NONE) {
			const Value *script = own_resource(*self).find("script");
			if (!script || script->kind == ValueKind::Nil) {
				return engine_class(self->text(self->model->type));
			}
			const Target of = script->kind == ValueKind::ExtResource ? self->external_at(script->text) : Target();
			return of.is_script() ? std::optional<wire::ClassRef>(of.cls()) : std::nullopt;
		}
		if (self->model->nodes.empty()) {
			return std::nullopt;
		}
		const Node &node = self->model->nodes[0];
		if (node.script_setting == ScriptSetting::Set) {
			const Value &script = self->value(node.script);
			const Target of = script.kind == ValueKind::ExtResource ? self->external_at(script.text) : Target();
			return of.is_script() ? std::optional<wire::ClassRef>(of.cls()) : std::nullopt;
		}
		if (node.instance == NONE) {
			return node.type == NONE ? std::nullopt : std::optional<wire::ClassRef>(engine_class(self->text(node.type)));
		}
		const Target base = self->external_at(node.instance);
		if (!base.file) {
			return std::nullopt;
		}
		if (node.script_setting == ScriptSetting::Cleared) {
			const OpenPtr opened = open(*base.file);
			return opened && !opened->nodes.empty() ? std::optional<wire::ClassRef>(engine_class(opened->nodes[0].native)) : std::nullopt;
		}
		return root_class(*base.file, p_depth + 1);
	}

	wire::ClassRef engine_class(std::string_view p_name) const {
		return wire::ClassRef{ wire::ClassRef::Engine{ tables->names.intern(p_name).index() } };
	}

	bool engine_inherits(std::string_view p_class, std::string_view p_base) const {
		const snapshot::EngineClass *cls = snapshot->engine().find_class(p_class);
		while (cls && cls->name != p_base) {
			cls = cls->parent.empty() ? nullptr : snapshot->engine().find_class(cls->parent);
		}
		return cls;
	}

	// What stands above a script's class: the next class, or none where that is not known.
	// The item is set where it has to be worked out first.
	std::optional<wire::ClassRef> above(const wire::DeclId &p_class, const front::Items &p_items, std::optional<Missing> &r_missing) const {
		const base::FileId id = tables->paths.at(p_class.file);
		const snapshot::FileEntry *entry = snapshot->file(id);
		if (!entry || entry->kind == FileKind::Script) {
			const wire::Item item{ wire::Item::Base{ p_class } };
			const wire::Bytes *bytes = p_items.find(item);
			if (!bytes) {
				r_missing = item;
				return std::nullopt;
			}
			wire::Item::Base::Answer base;
			return wire::decode(*bytes, base) && base ? std::optional<wire::ClassRef>(base->cls) : std::nullopt;
		}
		const snapshot::ScriptClassInfo *info = snapshot->script_class(id);
		if (!info) {
			return std::nullopt;
		}
		if (info->base_script.is_valid()) {
			return wire::ClassRef{ wire::ClassRef::Script{ { info->base_script.index(), 0 } } };
		}
		return info->native_base.empty() ? std::nullopt : std::optional<wire::ClassRef>(engine_class(info->native_base));
	}

	enum class Runs : uint8_t { No,
		Yes,
		Unknown };

	// Whether an object of this class runs the code of `p_class`.
	Runs runs(const Live &p_node, const wire::ClassRef &p_class, const front::Items &p_items, std::optional<Missing> &r_missing) const {
		if (const wire::ClassRef::Engine *engine = p_class.if_is<wire::ClassRef::Engine>()) {
			return engine_inherits(p_node.native, tables->names.text(tables->names.at(engine->name))) ? Runs::Yes : Runs::No;
		}
		std::optional<wire::ClassRef> at = p_node.script;
		// Classes that extend each other in a circle have an error of their own.
		for (std::vector<wire::ClassRef> seen; at; seen.push_back(*at)) {
			const wire::ClassRef::Script *script = at->if_is<wire::ClassRef::Script>();
			if (*at == p_class) {
				return Runs::Yes;
			}
			if (!script || std::find(seen.begin(), seen.end(), *at) != seen.end()) {
				return Runs::No;
			}
			const wire::ClassRef from = *at;
			at = above(script->decl, p_items, r_missing);
			if (!at) {
				return Runs::Unknown;
			}
			seen.push_back(from);
		}
		return Runs::No;
	}

	// The class of the engine that the objects of a script's class have.
	std::optional<std::string> native_of(wire::ClassRef p_class, const front::Items &p_items, std::optional<Missing> &r_missing) const {
		std::vector<wire::ClassRef> seen;
		while (const wire::ClassRef::Script *script = p_class.if_is<wire::ClassRef::Script>()) {
			if (std::find(seen.begin(), seen.end(), p_class) != seen.end()) {
				return std::nullopt;
			}
			seen.push_back(p_class);
			const std::optional<wire::ClassRef> next = above(script->decl, p_items, r_missing);
			if (!next) {
				return std::nullopt;
			}
			p_class = *next;
		}
		return std::string(tables->names.text(tables->names.at(p_class.if_is<wire::ClassRef::Engine>()->name)));
	}

	/* Who uses a file */

	// Whatever stands between two quotes in one line: a string, or something in a comment.
	// One too many keeps a scene from being called unused.
	static std::vector<std::string> paths_in(std::string_view p_text) {
		std::vector<std::string> found;
		const auto ends = [](std::string_view p_path, std::string_view p_end) { return p_path.size() > p_end.size() && p_path.substr(p_path.size() - p_end.size()) == p_end; };
		for (size_t at = p_text.find_first_of("\"'"); at != std::string_view::npos; at = p_text.find_first_of("\"'", at)) {
			const char quote = p_text[at++];
			const size_t end = p_text.find_first_of(quote == '"' ? "\"\n" : "'\n", at);
			if (end == std::string_view::npos) {
				break;
			}
			const std::string_view path = p_text.substr(at, end - at);
			if (p_text[end] == quote && (path.substr(0, 6) == "uid://" || ends(path, ".tscn") || ends(path, ".scn") || ends(path, ".tres") || ends(path, ".res"))) {
				found.emplace_back(path);
			}
			at = end + 1;
		}
		return found;
	}

	const std::set<uint32_t> &named_files() const {
		if (named) {
			return *named;
		}
		named.emplace();
		for (const base::FileId id : snapshot->files()) {
			const snapshot::FileEntry &entry = *snapshot->file(id);
			const uint32_t number = id.index();
			if (is_scene(entry.kind) || is_resource(entry.kind)) {
				const FilePtr self = file(number);
				named->insert(self->names.begin(), self->names.end());
				unread = unread || !self->model;
			} else if (names::is_script(entry.kind) && entry.text) {
				Strings &known = strings[number];
				if (!known.second || known.first != entry.text->fingerprint()) {
					known = { entry.text->fingerprint(), std::make_shared<const std::vector<std::string>>(paths_in(entry.text->text())) };
				}
				for (const std::string &path : *known.second) {
					// `preload` starts from the folder of the script, `load` from the project.
					for (const std::optional<uint32_t> within : { std::optional<uint32_t>(number), std::optional<uint32_t>() }) {
						if (const std::optional<uint32_t> found = names::find_file(*tables, *snapshot, within, path)) {
							named->insert(*found);
						}
					}
				}
			}
		}
		return *named;
	}

	bool is_entry(uint32_t p_file) const {
		const snapshot::ProjectSettings &settings = snapshot->settings();
		return (settings.main_scene.is_valid() && settings.main_scene.index() == p_file) ||
				std::any_of(settings.autoloads.begin(), settings.autoloads.end(), [&](const snapshot::Autoload &p_autoload) { return p_autoload.path.index() == p_file; });
	}

	wire::SavedRole role(uint32_t p_file) const {
		if (is_entry(p_file)) {
			return wire::SavedRole::Entry;
		}
		return named_files().count(p_file) || unread ? wire::SavedRole::Used : wire::SavedRole::Alone;
	}

	/* Resources in values */

	// What stands behind a value that is a resource with its properties at hand.
	Resource resource(const File &p_in, const Value &p_value, std::vector<FilePtr> &r_from) const {
		switch (p_value.kind) {
			case ValueKind::SubResource:
				return sub_resource(p_in, p_value.text);
			case ValueKind::Object:
				return inline_resource(p_in, p_value);
			case ValueKind::ExtResource: {
				const Target of = p_in.external_at(p_value.text);
				if (!of.file || !is_resource(of.kind)) {
					return {};
				}
				const FilePtr other = file(*of.file);
				r_from.push_back(other);
				return ready(*other) && other->model ? own_resource(*other) : Resource();
			}
			default:
				return {};
		}
	}

	std::optional<Identity> identity(const File &p_in, const Value &p_value, const Open &p_open, uint32_t p_scope) const {
		const auto scoped = [&](const Resource &p_resource) { return p_resource && p_resource.local() ? p_scope : NONE; };
		switch (p_value.kind) {
			case ValueKind::SubResource: {
				const Resource found = sub_resource(p_in, p_value.text);
				return found ? std::optional<Identity>({ &p_in, p_in.text(p_value.text).data(), 0, scoped(found) }) : std::nullopt;
			}
			case ValueKind::Object:
				return Identity{ &p_in, &p_value, 0, NONE };
			case ValueKind::ExtResource: {
				const Target of = p_in.external_at(p_value.text);
				if (!of.file) {
					return std::nullopt;
				}
				const FilePtr other = is_resource(of.kind) ? file(*of.file) : nullptr;
				return Identity{ nullptr, nullptr, *of.file, other && other->model && p_open.whole ? scoped(own_resource(*other)) : NONE };
			}
			default:
				return std::nullopt;
		}
	}

	std::shared_ptr<const Built> build(uint32_t p_file) const;
	std::shared_ptr<const Built> built_at(uint32_t p_file) const;
	Answer<wire::Nodes> nodes(const wire::ClassRef &p_class, const Path &p_path, const front::Items &p_items) const;
	Answer<std::vector<uint32_t>> sharers(const wire::DeclId &p_class, std::string_view p_leaf, const front::Items &p_items) const;

	// Everything of one question, or what it waits for.
	template <typename T, typename F>
	Answer<T> ask(F &&p_work) const {
		const std::lock_guard<std::mutex> lock(mutex);
		waits.reset();
		T found = p_work();
		if (waits) {
			return Missing(std::move(*waits));
		}
		return found;
	}
};

namespace {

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
		return reached.kind == Reached::Nowhere && open_->whole ? ConstVal{ ConstVal::None{} } : ConstVal{ ConstVal::Later{} };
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

/* saved */

std::shared_ptr<const Built> SceneFacts::Data::build(uint32_t p_file) const {
	const FilePtr self = file(p_file);
	if (!ready(*self) || !self->model) {
		return nullptr;
	}
	const bool is_scene = self->model->kind == ModelKind::Scene;
	const auto made = std::make_shared<Built>();
	const auto saved = std::make_shared<wire::Saved>();
	made->from.push_back(self);
	if (is_scene) {
		made->open = open(p_file);
		if (!made->open) {
			return nullptr;
		}
		made->from.insert(made->from.end(), made->open->from.begin(), made->open->from.end());
	}
	saved->partial_ = !self->whole() || (is_scene && !made->open->whole);
	saved->role = role(p_file);

	const Open *opened = made->open.get();
	Values values(tables->names, snapshot->engine(), opened);
	const auto name = [&](std::string_view p_text) { return tables->names.intern(p_text).index(); };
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
			object.cls.native = name(found.resource.type);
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
		const auto use = [&](const Reached &p_base, const File &p_in, const Value &p_path, const Value *p_method, const Value *p_args) {
			const Path path(p_in.text(p_path.text));
			if (!p_method && path.properties.empty()) {
				return;
			}
			Reached target = p_base;
			if (p_base.kind == Reached::Node && !path.empty()) {
				target = opened->walk(p_base.node, path);
			}
			if (target.kind == Reached::Above || target.kind == Reached::Unknown || path.absolute) {
				return; // Whatever stands around the scene.
			}
			wire::SavedUse written;
			written.target = target.kind == Reached::Node ? std::optional<uint32_t>(values.place(target.node)) : std::nullopt;
			written.kind = p_method ? wire::NameKind::Method : wire::NameKind::Property;
			written.name = p_method ? p_in.text(p_method->text) : path.properties;
			for (uint32_t i = p_args ? p_args->types : 0; p_args && i < p_args->child_count; i++) {
				written.args.push_back(values.value(p_in, p_in.model->children[p_args->first_child + i], 0));
			}
			written.own = &p_in == self.get();
			Span span = p_method ? p_method->span : p_path.span;
			if (!p_method && span.size() > path.properties.size()) {
				span.begin = span.end - uint32_t(path.properties.size());
			}
			made->uses.push_back(written.own ? span : Span());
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
		const auto animation = [&](const Reached &p_base, const Resource &p_animation) {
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
					use(p_base, in, *path, nullptr, nullptr);
				} else if (kind == "method") {
					const Value *keys = p_animation.find(prefix + "keys");
					const Value *list = keys ? entry(in, *keys, "values") : nullptr;
					for (uint32_t i = list ? list->types : 0; list && i < list->child_count; i++) {
						const Value &call = in.value(in.model->children[list->first_child + i]);
						const Value *method = entry(in, call, "method");
						if (method && method->text != NONE) {
							use(p_base, in, *path, method, entry(in, call, "args"));
						}
					}
				}
			}
		};
		const auto library = [&](const Reached &p_base, const Resource &p_library) {
			const Value *data = p_library ? p_library.find("_data") : nullptr;
			for (uint32_t i = data ? data->types : 0; data && i + 1 < data->child_count; i += 2) {
				animation(p_base, resource(*p_library.in, p_library.in->value(p_library.in->model->children[data->first_child + i + 1]), made->from));
			}
		};
		for (const uint32_t at : opened->order) {
			const Live &live = opened->nodes[at];
			const bool plays = engine_inherits(live.native, "AnimationMixer");
			if (!plays && !engine_inherits(live.native, "MultiplayerSynchronizer")) {
				continue;
			}
			const Reached start = base_of(at, plays ? "root_node" : "root_path");
			for (const Given &given : live.given) {
				const Value &value = given.in->value(given.value);
				if (plays && given.name == "libraries") {
					for (uint32_t i = value.types; value.kind == ValueKind::Dictionary && i + 1 < value.child_count; i += 2) {
						library(start, resource(*given.in, given.in->value(given.in->model->children[value.first_child + i + 1]), made->from));
					}
				} else if (plays && given.name.substr(0, 10) == "libraries/") {
					library(start, resource(*given.in, value, made->from));
				} else if (plays && given.name.substr(0, 6) == "anims/") {
					animation(start, resource(*given.in, value, made->from));
				} else if (!plays && given.name == "replication_config") {
					const Resource config = resource(*given.in, value, made->from);
					for (uint32_t i = 0; config; i++) {
						const Value *path = config.find("properties/" + std::to_string(i) + "/path");
						if (!path) {
							break;
						}
						if (path->text != NONE) {
							use(start, *config.in, *path, nullptr, nullptr);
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

std::shared_ptr<const Built> SceneFacts::Data::built_at(uint32_t p_file) const {
	if (const auto found = built.find(p_file); found != built.end()) {
		return found->second;
	}
	const snapshot::FileEntry *entry = snapshot->file(tables->paths.at(p_file));
	const auto before = built_before.find(p_file);
	const std::shared_ptr<const Built> then = before == built_before.end() ? nullptr : before->second;
	std::shared_ptr<const Built> now;
	if (entry && entry->state != FileState::Missing && (is_scene(entry->kind) || is_resource(entry->kind))) {
		if (then && then->saved && then->saved->role == role(p_file) && current(then->from)) {
			return built.emplace(p_file, then).first->second;
		}
		now = build(p_file);
		if (waits) {
			return nullptr;
		}
	}
	const auto made = now ? std::make_shared<Built>(*now) : std::make_shared<Built>();
	const bool same = then && (made->saved ? then->saved && *made->saved == *then->saved : !then->saved);
	made->since = same ? then->since : (then || made->saved ? revision : 1);
	return built.emplace(p_file, made).first->second;
}

/* nodes */

Answer<wire::Nodes> SceneFacts::Data::nodes(const wire::ClassRef &p_class, const Path &p_path, const front::Items &p_items) const {
	wire::Nodes answer;
	std::optional<Missing> missing;
	const auto hit = [&](wire::NodeClass p_cls) {
		if (std::find(answer.hits.begin(), answer.hits.end(), p_cls) == answer.hits.end()) {
			answer.hits.push_back(p_cls);
		}
	};
	const auto cls_of = [&](const Live &p_node) { return wire::NodeClass{ tables->names.intern(p_node.native).index(), p_node.script }; };
	const snapshot::ProjectSettings &settings = snapshot->settings();

	// From the root of the tree: the window with the autoloads and the main scene in it.
	const auto from_window = [&](size_t p_at) {
		const std::vector<std::string_view> &names = p_path.names;
		while (p_at < names.size() && names[p_at] == ".") {
			p_at++;
		}
		if (p_at == names.size()) {
			hit({ tables->names.intern("Window").index(), std::nullopt });
			return;
		}
		std::optional<uint32_t> scene;
		for (const snapshot::Autoload &autoload : settings.autoloads) {
			if (tables->names.text(autoload.name) != names[p_at]) {
				continue;
			}
			const Target of = target(0, tables->paths.text(autoload.path));
			if (!of.is_script()) {
				scene = of.file;
				break;
			}
			const std::optional<std::string> native = p_at + 1 == names.size() ? native_of(of.cls(), p_items, missing) : std::nullopt;
			if (native) {
				hit({ tables->names.intern(*native).index(), of.cls() });
			} else {
				answer.unknown = true;
			}
			return;
		}
		const OpenPtr main = !scene && settings.main_scene.is_valid() ? open(settings.main_scene.index()) : nullptr;
		if (main && !main->nodes.empty() && main->nodes[0].name == names[p_at]) {
			scene = settings.main_scene.index();
		}
		const OpenPtr opened = scene ? open(*scene) : nullptr;
		if (!opened || opened->nodes.empty()) {
			answer.unknown = true; // Whatever the game puts there.
			return;
		}
		Path rest("");
		rest.names.assign(names.begin() + p_at + 1, names.end());
		const Reached reached = rest.names.empty() ? Reached{ Reached::Node, 0 } : opened->walk(0, rest);
		if (reached.kind == Reached::Node) {
			hit(cls_of(opened->nodes[reached.node]));
		} else {
			answer.unknown = true;
		}
	};

	for (const base::FileId id : snapshot->files()) {
		if (!is_scene(snapshot->file(id)->kind) || snapshot->file(id)->state == FileState::Missing) {
			continue;
		}
		const OpenPtr opened = open(id.index());
		if (!opened) {
			answer.unknown = true;
			continue;
		}
		answer.unknown = answer.unknown || !opened->whole;
		bool nowhere = false;
		for (const uint32_t at : opened->order) {
			const Runs runs = this->runs(opened->nodes[at], p_class, p_items, missing);
			if (missing) {
				return *missing;
			}
			if (runs != Runs::Yes) {
				answer.unknown = answer.unknown || runs == Runs::Unknown;
				continue;
			}
			const Reached reached = opened->walk(at, p_path);
			switch (reached.kind) {
				case Reached::Node:
					hit(cls_of(opened->nodes[reached.node]));
					break;
				case Reached::Nowhere:
					nowhere = opened->whole;
					break;
				case Reached::Above:
					if (p_path.absolute) {
						const bool from_root = !p_path.names.empty() && p_path.names[0] == "root";
						from_root ? from_window(1) : void(answer.unknown = true);
					} else if (is_entry(id.index())) {
						from_window(reached.rest);
					} else {
						answer.unknown = true;
					}
					break;
				case Reached::Unknown:
					answer.unknown = true;
					break;
			}
			if (missing) {
				return *missing;
			}
		}
		if (nowhere) {
			answer.missing.push_back(id.index());
		}
	}
	// The engine makes a node for a script that is an autoload.
	for (const snapshot::Autoload &autoload : settings.autoloads) {
		const Target of = target(0, tables->paths.text(autoload.path));
		if (of.is_script()) {
			Live node;
			node.script = of.cls();
			answer.unknown = answer.unknown || runs(node, p_class, p_items, missing) != Runs::No;
			if (missing) {
				return *missing;
			}
		}
	}
	return answer;
}

/* sharers */

Answer<std::vector<uint32_t>> SceneFacts::Data::sharers(const wire::DeclId &p_class, std::string_view p_leaf, const front::Items &p_items) const {
	const wire::ClassRef cls{ wire::ClassRef::Script{ p_class } };
	std::optional<Missing> missing;
	std::set<uint32_t> shared; // Scenes.
	std::set<uint32_t> stored; // Resource files that such a leaf has.
	for (const base::FileId id : snapshot->files()) {
		if (!is_scene(snapshot->file(id)->kind) || snapshot->file(id)->state == FileState::Missing) {
			continue;
		}
		const OpenPtr opened = open(id.index());
		if (!opened) {
			continue;
		}
		std::set<Identity> wanted;
		for (const uint32_t at : opened->order) {
			const Given *given = opened->nodes[at].find(p_leaf);
			if (!given) {
				continue;
			}
			const std::optional<Identity> found = identity(*given->in, given->in->value(given->value), *opened, opened->scope(at));
			if (!found || runs(opened->nodes[at], cls, p_items, missing) != Runs::Yes) {
				if (missing) {
					return *missing;
				}
				continue;
			}
			wanted.insert(*found);
			if (!std::get<0>(*found)) {
				stored.insert(std::get<2>(*found));
			}
		}
		if (wanted.empty()) {
			continue;
		}
		// Every place in the scene, also inside resources, each of which is gone through once.
		std::map<Identity, uint32_t> places;
		std::vector<std::tuple<const File *, uint32_t, uint32_t>> left;
		for (const uint32_t at : opened->order) {
			for (const Given &given : opened->nodes[at].given) {
				left.emplace_back(given.in, given.value, opened->scope(at));
			}
		}
		while (!left.empty()) {
			const auto [in, index, scope] = left.back();
			left.pop_back();
			const Value &value = in->value(index);
			if (const std::optional<Identity> found = identity(*in, value, *opened, scope)) {
				if (places[*found]++ == 0 && value.kind == ValueKind::SubResource) {
					const File *holder = in;
					const uint32_t holder_scope = scope;
					sub_resource(*in, value.text).each([&](std::string_view, uint32_t p_value, Span) { left.emplace_back(holder, p_value, holder_scope); });
				}
			}
			for (uint32_t i = value.kind == ValueKind::Array || value.kind == ValueKind::Dictionary ? value.types : 0; i < value.child_count; i++) {
				left.emplace_back(in, in->model->children[value.first_child + i], scope);
			}
		}
		if (std::any_of(wanted.begin(), wanted.end(), [&](const Identity &p_one) { return places[p_one] > 1; })) {
			shared.insert(id.index());
		}
	}
	for (const uint32_t resource : stored) {
		std::vector<uint32_t> storing;
		for (const base::FileId id : snapshot->files()) {
			const FileKind kind = snapshot->file(id)->kind;
			if (is_scene(kind) || is_resource(kind)) {
				const FilePtr other = file(id.index());
				if (std::find(other->names.begin(), other->names.end(), resource) != other->names.end()) {
					storing.push_back(id.index());
				}
			}
		}
		if (storing.size() > 1) {
			shared.insert(storing.begin(), storing.end());
		}
	}
	std::vector<uint32_t> found(shared.begin(), shared.end());
	std::sort(found.begin(), found.end(), [&](uint32_t p_a, uint32_t p_b) { return path_of(p_a) < path_of(p_b); });
	return found;
}

/* SceneFacts */

SceneFacts::SceneFacts(base::ProjectTables &p_tables, std::shared_ptr<const snapshot::Snapshot> p_snapshot, const snapshot::InputStore &p_inputs, const SceneFacts *p_before, uint64_t p_revision) :
		data_(std::make_shared<Data>()) {
	data_->tables = &p_tables;
	data_->snapshot = std::move(p_snapshot);
	data_->inputs = &p_inputs;
	data_->revision = p_revision;
	if (p_before) {
		const Data &before = *p_before->data_;
		const std::lock_guard<std::mutex> lock(before.mutex);
		// What nobody asked the last state for is still that of the one before it.
		const auto keep = [](auto &r_now, const auto &p_last, const auto &p_older) {
			r_now = p_last;
			r_now.insert(p_older.begin(), p_older.end());
		};
		keep(data_->files_before, before.files, before.files_before);
		keep(data_->opens_before, before.opens, before.opens_before);
		keep(data_->built_before, before.built, before.built_before);
		keep(data_->roots_before, before.roots, before.roots_before);
		data_->strings = before.strings;
	}
}

SceneFacts::~SceneFacts() = default;

Answer<std::optional<wire::ClassRef>> SceneFacts::root(uint32_t p_file) const {
	return data_->ask<std::optional<wire::ClassRef>>([&] { return data_->root_class(p_file); });
}

uint64_t SceneFacts::since_root(uint32_t p_file) const {
	const std::lock_guard<std::mutex> lock(data_->mutex);
	if (const auto found = data_->roots.find(p_file); found != data_->roots.end()) {
		return found->second.since;
	}
	data_->waits.reset();
	const std::optional<wire::ClassRef> cls = data_->root_class(p_file);
	if (data_->waits) {
		return data_->revision;
	}
	const auto then = data_->roots_before.find(p_file);
	const bool same = then != data_->roots_before.end() && then->second.cls == cls;
	return data_->roots.emplace(p_file, Data::Root{ cls, same ? then->second.since : data_->revision }).first->second.since;
}

Answer<wire::Nodes> SceneFacts::nodes(const wire::ClassRef &p_class, std::string_view p_path, const front::Items &p_items) const {
	const std::lock_guard<std::mutex> lock(data_->mutex);
	data_->waits.reset();
	Answer<wire::Nodes> found = data_->nodes(p_class, Path(p_path), p_items);
	return data_->waits ? Answer<wire::Nodes>(Missing(*data_->waits)) : found;
}

Answer<std::vector<uint32_t>> SceneFacts::sharers(wire::DeclId p_class, std::string_view p_leaf, const front::Items &p_items) const {
	const std::lock_guard<std::mutex> lock(data_->mutex);
	data_->waits.reset();
	Answer<std::vector<uint32_t>> found = data_->sharers(p_class, p_leaf, p_items);
	return data_->waits ? Answer<std::vector<uint32_t>>(Missing(*data_->waits)) : found;
}

Answer<std::optional<wire::Saved>> SceneFacts::saved(uint32_t p_file) const {
	return data_->ask<std::optional<wire::Saved>>([&]() -> std::optional<wire::Saved> {
		const std::shared_ptr<const Built> found = data_->built_at(p_file);
		return found && found->saved ? std::optional<wire::Saved>(*found->saved) : std::nullopt;
	});
}

uint64_t SceneFacts::since_saved(uint32_t p_file) const {
	const std::lock_guard<std::mutex> lock(data_->mutex);
	data_->waits.reset();
	const std::shared_ptr<const Built> found = data_->built_at(p_file);
	return found ? found->since : data_->revision;
}

std::optional<base::Location> SceneFacts::place(uint32_t p_file, const wire::SavedSpot &p_spot) const {
	const std::lock_guard<std::mutex> lock(data_->mutex);
	data_->waits.reset();
	const std::shared_ptr<const Built> found = data_->built_at(p_file);
	const FilePtr self = data_->file(p_file);
	if (!found || !found->saved || self->model->origin != Origin::Text) {
		return std::nullopt;
	}
	Span span;
	using S = wire::SavedSpot;
	if (const S::Object *object = p_spot.if_is<S::Object>()) {
		span = object->i < found->objects.size() ? found->objects[object->i] : Span();
	} else if (const S::Given *given = p_spot.if_is<S::Given>()) {
		const auto at = found->given.find({ given->i, given->key });
		span = at == found->given.end() ? Span() : at->second;
	} else if (const S::Signal *signal = p_spot.if_is<S::Signal>()) {
		span = signal->i < found->connections.size() ? found->connections[signal->i].first : Span();
	} else if (const S::Method *method = p_spot.if_is<S::Method>()) {
		span = method->i < found->connections.size() ? found->connections[method->i].second : Span();
	} else if (const S::Use *use = p_spot.if_is<S::Use>()) {
		span = use->i < found->uses.size() ? found->uses[use->i] : Span();
	}
	return span == Span() ? std::nullopt : std::optional<base::Location>(base::Location{ self->model->key.path, self->model->content, span });
}

std::vector<uint32_t> SceneFacts::files() const {
	std::vector<uint32_t> found;
	for (const base::FileId id : data_->snapshot->files()) {
		const snapshot::FileEntry &entry = *data_->snapshot->file(id);
		if (entry.state != FileState::Missing && (Data::is_scene(entry.kind) || Data::is_resource(entry.kind))) {
			found.push_back(id.index());
		}
	}
	return found;
}

} // namespace petrichor::compiler::scene
