#include "compiler/scene/scene_facts.h"

#include "compiler/scene/old_classes.h"
#include "compiler/scene/open_scene.h"
#include "compiler/scene/saved_file.h"

#include <algorithm>
#include <map>
#include <mutex>
#include <set>
#include <string>
#include <tuple>
#include <unordered_map>
#include <utility>
#include <variant>

namespace petrichor::compiler::scene {

using front::Answer;
using front::Missing;
using snapshot::FileKind;
using snapshot::FileState;

namespace {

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
		const OpenPtr made = compose(self, snapshot->engine(), [&](uint32_t p_inner) { return open(p_inner); });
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
				return class_of(self->text(self->model->type));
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
			return node.type == NONE ? std::nullopt : class_of(self->text(node.type));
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

	// None of a class that the engine does not have.
	std::optional<wire::ClassRef> class_of(std::string_view p_type) const {
		const std::string_view today = class_today(p_type, snapshot->engine());
		return today.empty() ? std::nullopt : std::optional<wire::ClassRef>(engine_class(today));
	}

	wire::ClassRef engine_class(std::string_view p_name) const {
		return wire::ClassRef{ wire::ClassRef::Engine{ tables->names.intern(p_name).index() } };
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
			return engine_inherits(snapshot->engine(), p_node.native, tables->names.text(tables->names.at(engine->name))) ? Runs::Yes : Runs::No;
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

/* saved */

std::shared_ptr<const Built> SceneFacts::Data::built_at(uint32_t p_file) const {
	if (const auto found = built.find(p_file); found != built.end()) {
		return found->second;
	}
	const snapshot::FileEntry *entry = snapshot->file(tables->paths.at(p_file));
	const auto before = built_before.find(p_file);
	const std::shared_ptr<const Built> then = before == built_before.end() ? nullptr : before->second;
	std::shared_ptr<Built> now;
	if (entry && entry->state != FileState::Missing && (is_scene(entry->kind) || is_resource(entry->kind))) {
		if (then && then->saved && then->saved->role == role(p_file) && current(then->from)) {
			return built.emplace(p_file, then).first->second;
		}
		const FilePtr self = file(p_file);
		if (ready(*self) && self->model) {
			const OpenPtr opened = self->model->kind == ModelKind::Scene ? open(p_file) : nullptr;
			const Around around{ tables->names, snapshot->engine(), [&](uint32_t p_other) {
									const FilePtr other = file(p_other);
									return ready(*other) ? other : nullptr;
								} };
			if (opened || self->model->kind == ModelKind::Resource) {
				now = build(self, opened, role(p_file), around);
			}
		}
		if (waits) {
			return nullptr;
		}
	}
	const std::shared_ptr<Built> made = now ? now : std::make_shared<Built>();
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

	std::unordered_map<uint32_t, Runs> known; // By the script.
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
			const Live &live = opened->nodes[at];
			const uint32_t script = live.script ? live.script->if_is<wire::ClassRef::Script>()->decl.file : NONE;
			// Many nodes have the same script, and an engine's class is quick to tell.
			const bool by_script = p_class.if_is<wire::ClassRef::Script>();
			const auto before = by_script ? known.find(script) : known.end();
			const Runs runs = before != known.end() ? before->second : this->runs(live, p_class, p_items, missing);
			if (by_script) {
				known.emplace(script, runs);
			}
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
				case Reached::OfOwner:
					// A scene that the project opens by itself has no owner.
					nowhere = nowhere || (is_entry(id.index()) && opened->whole);
					answer.unknown = answer.unknown || !is_entry(id.index());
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
	if (!found || !found->saved) {
		return std::nullopt;
	}
	FilePtr in = data_->file(p_file);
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
		if (use->i < found->uses.size()) {
			std::tie(in, span) = found->uses[use->i];
		}
	}
	if (span == Span() || in->model->origin != Origin::Text) {
		return std::nullopt;
	}
	return base::Location{ in->model->key.path, in->model->content, span };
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
