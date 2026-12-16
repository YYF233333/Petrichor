#include "compiler/checker_internal.h"

namespace petrichor::compiler {

bool plain_path(const std::string &p_path) {
	for (const std::string &part : path_parts(p_path)) {
		const size_t name = !part.empty() && part[0] == '%' ? 1 : 0;
		if (part.size() == name || std::isdigit((unsigned char)part[name]) || !std::all_of(part.begin() + name, part.end(), [](char p_char) { return std::isalnum((unsigned char)p_char) || p_char == '_'; })) {
			return false;
		}
	}
	return true;
}

std::string quoted(const std::string &p_path, char p_quote) {
	std::string made(1, p_quote);
	for (const char c : p_path) {
		made += c == '\\' || c == p_quote ? std::string("\\") + c : std::string(1, c);
	}
	return made + p_quote;
}

std::vector<std::string> path_parts(const std::string &p_path) {
	std::vector<std::string> parts;
	for (size_t start = 0;;) {
		const size_t slash = p_path.find('/', start);
		parts.push_back(p_path.substr(start, slash - start));
		if (slash == std::string::npos) {
			return parts;
		}
		start = slash + 1;
	}
}

std::string parent_path(const std::string &p_path) {
	const size_t slash = p_path.rfind('/');
	return slash == std::string::npos ? std::string(".") : p_path.substr(0, slash);
}

bool is_scene_file(const std::string &p_path, const ProjectApi *p_project) {
	if (checking::Checker::has_extension(p_path, { ".tscn", ".scn" })) {
		return true;
	}
	const std::optional<ResourceInfo> resource = p_project && !p_path.empty() ? p_project->resource(p_path) : std::nullopt;
	return resource && resource->type == "PackedScene";
}

} // namespace petrichor::compiler

namespace petrichor::compiler::checking {

/* Node paths and scene views (spec §7.1) */

// A node path as written: $Head/Camera, %Name or $"../Level".
std::string Checker::shown_path(const std::string &p_path) {
	if (p_path[0] == '%') {
		return p_path;
	}
	return plain_path(p_path) ? "$" + p_path : "$\"" + p_path + "\"";
}

// The nodes of a scene as the engine builds it (spec §7.1): its own, with
// the nodes of each scene it instances under the instance, whose root owns
// them, and the changes it stores for those
// (scene/resources/packed_scene.cpp:282-300, 567-573; ed1daf0). One for the
// pass, alike from the scene or its structure.
const std::vector<Checker::ViewNode> &Checker::view_of(const Scene &p_scene, int p_depth) {
	const auto known = classes.views.find(p_scene.path);
	if (known != classes.views.end()) {
		return known->second.nodes;
	}
	std::vector<ViewNode> nodes;
	for (const SceneNode &node : p_scene.nodes) {
		if (node.type.empty() && !node.is_instance) {
			continue; // A change of an instanced scene's node, applied below.
		}
		nodes.push_back({ node.path, node, p_scene.path, node.path == "." ? std::string() : std::string(".") });
		nodes.back().node.properties.clear();
		// A scene cannot instance itself; the depth stops a project that says so.
		const std::optional<Scene> inner = node.instance.empty() || p_depth > 32 ? std::nullopt : classes.scene_structure(node.instance);
		for (const ViewNode &each : inner ? view_of(*inner, p_depth + 1) : std::vector<ViewNode>()) {
			if (each.path != ".") {
				nodes.push_back({ node.path + "/" + each.path, each.node, each.scene, each.owner == "." ? node.path : node.path + "/" + each.owner });
			}
		}
	}
	for (const SceneNode &change : p_scene.nodes) {
		const auto changed = std::find_if(nodes.begin(), nodes.end(), [&](const ViewNode &p_node) { return p_node.path == change.path; });
		if (change.type.empty() && !change.is_instance && !change.script.empty() && changed != nodes.end()) {
			changed->node.script = change.script;
			changed->node.instance_script.clear();
		}
	}
	SceneView &view = classes.views.emplace(p_scene.path, SceneView{ std::move(nodes), {} }).first->second;
	for (size_t i = 0; i < view.nodes.size(); i++) {
		view.at.emplace(view.nodes[i].path, i);
	}
	return view.nodes;
}

const Checker::ViewNode *Checker::view_node(const Scene &p_scene, const std::function<bool(const ViewNode &)> &p_is) {
	const std::vector<ViewNode> &view = view_of(p_scene);
	const auto found = std::find_if(view.begin(), view.end(), p_is);
	return found == view.end() ? nullptr : &*found;
}

Checker::NodeWalk Checker::walk_node_path(const Scene &p_scene, const std::string &p_from, const std::string &p_path) {
	const auto find = [&](const std::function<bool(const ViewNode &)> &p_is) { return view_node(p_scene, p_is); };
	const auto at_path = [&](const std::string &p_at) { return view_node(p_scene, p_at); };
	NodeWalk walk;
	walk.scene = p_scene.path;
	walk.missing = p_scene.path + ": " + (p_from == "." ? std::string("the root") : p_from) + " has no node at \"" + p_path + "\".";
	const ViewNode *at = at_path(p_from);
	walk.from = at;
	for (const std::string &part : path_parts(p_path)) {
		if (!at) {
			return walk;
		}
		if (part == "..") {
			if (at->path == ".") {
				walk.leaves = true;
				return walk;
			}
			at = at_path(parent_path(at->path));
		} else if (!part.empty() && part[0] == '%') {
			const std::string name = part.substr(1);
			const auto owned_by = [&](const std::string &p_owner) {
				return find([&](const ViewNode &p_node) { return p_node.node.unique && p_node.owner == p_owner && p_node.path.substr(p_node.path.rfind('/') + 1) == name; });
			};
			const ViewNode *unique = owned_by(at->path);
			if (!unique && at->owner.empty()) {
				walk.leaves = true;
				return walk;
			}
			at = unique ? unique : owned_by(at->owner);
			if (!at) {
				walk.missing = p_scene.path + ": no node has the unique name " + part + ".";
			}
		} else if (!part.empty() && part != ".") {
			at = at_path(at->path == "." ? part : at->path + "/" + part);
		}
		walk.reached.push_back(at);
	}
	walk.node = at;
	return walk;
}

// Each node that `p_path`, written at `p_at`, leads to from a node of a
// scene that has the class (spec §7.1): in that scene, or, past its root, in
// each scene that instances it, as it is there. A scene that lacks the node
// has the error marked on it, at `p_marked`, unless the path is optional or
// the scene is used only as the base of inherited scenes (spec §7.2).
void Checker::walk_from(const std::string &p_path, const TokenRange &p_at, const Scene &p_scene, const std::string &p_from, const std::string &p_marked, const std::string &p_shown, bool p_optional, std::vector<NodeWalk> &r_found, int p_depth) {
	NodeWalk walk = walk_node_path(p_scene, p_from, p_path);
	if (walk.node) {
		r_found.push_back(std::move(walk));
		return;
	}
	std::string missing = walk.missing;
	const std::vector<Scene> outers = p_depth > 32 ? std::vector<Scene>() : classes.scenes_instancing(p_scene.path);
	bool instanced = false;
	for (const Scene &outer : walk.leaves ? outers : std::vector<Scene>()) {
		for (const SceneNode &node : outer.nodes) {
			if (node.instance == p_scene.path) {
				instanced = true;
				walk_from(p_path, p_at, outer, p_from == "." ? node.path : node.path + "/" + p_from, node.path, p_shown, p_optional, r_found, p_depth + 1);
			}
		}
	}
	if (walk.leaves) {
		missing = p_scene.path + ": " + p_shown + " leads out of the scene, and no scene instances it.";
	}
	// Such as $"../Music" for an autoload beside the main scene (spec §7.3).
	std::string named = p_path;
	while (named.rfind("../", 0) == 0 || named.rfind("./", 0) == 0) {
		named = named.substr(named.find('/') + 1);
	}
	const std::string way = autoload_way(named);
	if (!way.empty()) {
		missing += " " + way.substr(0, way.find('.')) + " is an autoload; write " + way + ".";
	}
	const bool only_inherited = !outers.empty() && p_scene.path != options.project->main_scene() && std::all_of(outers.begin(), outers.end(), [&](const Scene &p_outer) {
		return p_outer.base == p_scene.path && std::none_of(p_outer.nodes.begin(), p_outer.nodes.end(), [&](const SceneNode &p_node) { return p_node.instance == p_scene.path; });
	});
	if (!instanced && !p_optional && !only_inherited) {
		error_in_scene(p_at, p_scene, p_marked, missing);
	}
}

// A literal path from the root to an autoload, `r_expr` written as
// `p_written`, gives the autoload's class, which the code checks the node
// for as it does for $X, and a path into it Node (spec §7.3): an absolute
// path starts at the topmost ancestor, named root (scene/main/node.cpp:1936-1939,
// 1956; scene/main/scene_tree.cpp:2099; 6b1d992), which every autoload is
// added to by its name (main/main.cpp:4608-4610; 6b1d992). Where the name
// reaches the autoload, a hint has the way there by it, which a rename or a
// replacement of the node does not change; with `p_fixed`, for $ and
// get_node() on this node, its fix writes the way, as GDScript's $ calls
// get_node() on the node (modules/gdscript/gdscript_compiler.cpp:748-760;
// 6b1d992). Out of the tree get_node() fails (scene/main/node.cpp:1928;
// 6b1d992), which real code does not meet: tanks-of-freedom-ii's 125 such
// paths are all @onready initializers. Nullopt for another path.
std::optional<Type> Checker::through_autoload(Expr &r_expr, const std::string &p_path, const std::string &p_written, bool p_fixed) {
	const std::string root = "/root/";
	const std::string way = p_path.rfind(root, 0) == 0 ? autoload_way(p_path.substr(root.size())) : std::string();
	if (way.empty()) {
		return std::nullopt;
	}
	const std::string name = way.substr(0, way.find('.'));
	bool reaches = false;
	{
		const std::unique_ptr<Expr> named = synthetic(ExprKind::Name, name, r_expr.range);
		const Tentative tried(*this);
		check_value(*named);
		reaches = named->target == Target::Autoload && tried.clean();
	}
	if (reaches) {
		const std::string message = p_written + (way == name ? " finds the autoload " : " finds a node in the autoload ") + name + " by the place it has in the tree, which a rename or a replacement of the autoload changes; write " + way + ".";
		warn(r_expr.range, "autoload_by_path", message, Severity::Hint, p_fixed ? std::optional<Fix>(writing({ { r_expr.range, way } }, FixKind::Autoload)) : std::nullopt);
	}
	return way == name ? autoload_class(name, r_expr.range).value_or(Type::of(TypeKind::Error)) : Type::object("Node");
}

// How to reach what a path names when its first name is an autoload's:
// the autoload, or get_node() of the rest on it. Empty for another path.
std::string Checker::autoload_way(const std::string &p_path) const {
	const size_t end = p_path.find('/');
	const std::string name = p_path.substr(0, end);
	if (name.empty() || !options.project || options.project->autoload_path(name).empty()) {
		return std::string();
	}
	return end == std::string::npos ? name : name + ".get_node(\"" + p_path.substr(end + 1) + "\")";
}

// `$X` (spec §7.1): the node at the path from every node that has this
// script, in every scene; they must agree on its class. `$".."` is any
// Node, or what @parent(T) requires (spec §7.3).
Type Checker::check_get_node(Expr &r_expr) {
	if (loading()) {
		return set(r_expr, Type::of(TypeKind::Error)); // Scenes are not read while loading.
	}
	const std::string &path = r_expr.text;
	if (refuse_in_static(r_expr, shown_path(path))) {
		return set(r_expr, Type::of(TypeKind::Error));
	}
	// Through the MethodBind, as GDScript calls it (modules/gdscript/gdscript_compiler.cpp:742-753).
	if (const std::optional<EngineMethod> get_node = engine.find_method("Node", "get_node")) {
		r_expr.hash = get_node->hash;
	}
	if (path == "..") {
		const Type parent = cls.parent_ref ? cls.parent_type : Type::object("Node");
		r_expr.owner = parent.engine_class();
		return set(r_expr, parent);
	}
	if (const std::optional<Type> autoload = through_autoload(r_expr, path, shown_path(path), true)) {
		r_expr.owner = autoload->engine_class();
		return set(r_expr, *autoload);
	}
	if (path.empty()) {
		return fail(r_expr, "Only paths from this node, such as $Head/Camera, are supported yet.");
	}
	// A node that code put under the root, as get_node() types it (spec §7.3).
	if (path[0] == '/') {
		r_expr.owner = "Node";
		return set(r_expr, Type::object("Node"));
	}
	const Type type = scene_node_at(r_expr, path, shown_path(path), false);
	r_expr.owner = type.engine_class();
	return set(r_expr, type);
}

// Walks `p_path`, written at `p_at`, from each node of the scenes with the
// class at `p_class`; whether there is one.
bool Checker::walk_placements(const std::vector<Scene> &p_scenes, const std::string &p_class, const std::string &p_path, const TokenRange &p_at, const std::string &p_shown, bool p_optional, std::vector<NodeWalk> &r_found) {
	bool attached = false;
	for (const Scene &scene : p_scenes) {
		for (const SceneNode &node : scene.nodes) {
			if (extends_script(node.script, p_class)) {
				attached = true;
				walk_from(p_path, p_at, scene, node.path, node.path, p_shown, p_optional, r_found);
			}
		}
	}
	return attached;
}

// Each literal node path of the class leads to a node from the nodes of
// this scene with the class (spec §7.1). Where no scene that places it has
// the node, the script's check reports them instead, as `$X` has no type.
// Where one has it, it is optional here, and the fix gets it with
// get_node_or_null() (§7.2), but in a scene that nothing references. Under
// an `if` that tests has_node() of the path, that is what GDScript's get_node()
// gave, which a migration applies.
void Checker::check_node_paths() {
	for_each_node_path(cls, [&](const Expr &p_expr, const std::string &p_path, bool p_guarded) {
		const bool call = p_expr.kind == ExprKind::Call;
		const Expr &written = call ? *p_expr.args[0] : p_expr;
		if (p_path.empty() || p_path[0] == '/' || p_path == "..") {
			return;
		}
		const std::string shown = call ? p_expr.text + "(\"" + written.text + "\")" : shown_path(p_path);
		const bool optional = p_expr.text == "get_node_or_null";
		std::vector<NodeWalk> found;
		const size_t first = errors.size();
		{
			Tentative lacking(*this);
			walk_placements(scenes, options.path, p_path, written.range, shown, optional, found);
			if (found.empty() && !lacking.clean()) {
				const Tentative elsewhere(*this);
				walk_placements(classes.scenes_with_script(options.path), options.path, p_path, written.range, shown, optional, found);
			}
			lacking.keep = !found.empty();
		}
		// A scene that nothing references may lack it (spec §7.2); its warning
		// waits with the other warnings of the scenes (BACKLOG).
		const auto unreferenced = [&](const Diagnostic &p_error) { return classes.root_use(p_error.scene).empty() && classes.scenes_instancing(p_error.scene).empty(); };
		errors.erase(std::remove_if(errors.begin() + first, errors.end(), unreferenced), errors.end());
		const TokenRange at = unparenthesized(p_expr.range);
		for (size_t i = first; i < errors.size(); i++) {
			errors[i].fixes.push_back(writing({ { { call ? p_expr.name_token : at.first, at.last }, "get_node_or_null(" + quoted(written.text, '"') + ")" } }, p_guarded ? FixKind::GuardedNode : FixKind::GetNodeOrNull));
		}
	});
}

// The node at a literal path from this node, `p_path`, whose last parts
// `p_written` holds, as `$X` and get_node() name it (spec §7.1, §7.2): its
// type in every scene that gives this script a node, which must agree. With
// `p_optional`, for get_node_or_null(), a scene may lack it and the type is
// T?, or Node? when no scene has it. Where some scene has it, the checks of
// those that lack it report them; completion still offers only
// the paths every scene has. Error after reporting.
Type Checker::scene_node_at(const Expr &p_written, const std::string &p_path, const std::string &p_shown, bool p_optional) {
	std::vector<NodeWalk> found;
	bool attached;
	{
		Tentative lacking(*this);
		attached = walk_placements(scenes, options.path, p_path, p_written.range, p_shown, p_optional, found);
		lacking.keep = found.empty() || completion;
	}
	std::optional<Type> type;
	std::string type_scene;
	for (const NodeWalk &walk : found) {
		refer_node_path(p_written, walk);
		record_walk(p_written, walk);
		const Type found_type = scene_node_type(p_written.range, walk.node->node, p_shown);
		if (found_type.is_error()) {
			return found_type;
		}
		if (!type) {
			type = found_type;
			type_scene = walk.scene;
		} else if (found_type != *type) {
			error(p_written.range, p_shown + " is a " + type->error_text() + " in " + type_scene + " but a " + found_type.error_text() + " in " + walk.scene + "; assign it to a variable typed with a class both extend.");
			return Type::of(TypeKind::Error);
		}
	}
	if (!type && p_optional) {
		return Type::object("Node", true);
	}
	if (!attached) {
		error(p_written.range, p_shown + " is typed from the scenes that use this script, and no scene does.");
	}
	if (!type) {
		return Type::of(TypeKind::Error); // Reported for each scene above.
	}
	Type result = *type;
	result.nullable = p_optional;
	return result;
}

// get_node() and get_node_or_null() of a literal path (spec §7.1, §7.2):
// on this node, or on a node path on this node, by the path from this node,
// typed as `$X`; get_node("..") on self as `$".."`, and get_node_or_null("..")
// on self as the engine types it (§7.3). On another object of a class that
// scenes have, by those scenes. nullopt for any other call, and for a path
// from the root.
std::optional<Type> Checker::literal_node_type(const Expr &p_call, const EngineMethod &p_method) {
	const bool optional = p_method.name == "get_node_or_null";
	if (p_method.owner != "Node" || (p_method.name != "get_node" && !optional) || p_call.args.size() != 1 || p_call.args[0]->kind != ExprKind::StringLiteral) {
		return std::nullopt;
	}
	const Expr &written = *p_call.args[0];
	if (written.text.empty() || written.text[0] == '/') {
		return std::nullopt;
	}
	const bool on_self = !p_call.base || p_call.base->kind == ExprKind::Self;
	const std::optional<std::string> base = on_self ? std::nullopt : self_path(*p_call.base);
	if (on_self && optional && written.text == "..") {
		return std::nullopt;
	}
	const Type *receiver = on_self || base ? nullptr : &p_call.base->type;
	// Only a file's class is set on nodes (spec §4.1).
	if (receiver && (receiver->kind != TypeKind::Object || receiver->is_interface || receiver->script.empty() || script_file(receiver->script) != receiver->script)) {
		return std::nullopt;
	}
	if (loading()) {
		return Type::of(TypeKind::Error); // Scenes are not read while loading.
	}
	if (receiver) {
		return class_node_type(written, receiver->script, optional);
	}
	if (on_self && written.text == "..") {
		return cls.parent_ref ? cls.parent_type : Type::object("Node");
	}
	return scene_node_at(written, base ? *base + "/" + written.text : written.text, p_call.text + "(\"" + written.text + "\")", optional);
}

// A literal path on an object of the class at `p_class` that is not this
// node (spec §7.1): the class of the node at the path from the nodes with
// the class in its scenes, where those that have it agree; a scene may lack
// it. nullopt, the engine's type, where none has it, where they differ and
// where no scene has the class. Reports nothing.
std::optional<Type> Checker::class_node_type(const Expr &p_written, const std::string &p_class, bool p_optional) {
	std::vector<NodeWalk> found;
	std::optional<Type> type;
	bool agree = true;
	{
		const Tentative quiet(*this);
		walk_placements(classes.scenes_with_script(p_class), p_class, p_written.text, p_written.range, std::string(), true, found);
		for (const NodeWalk &walk : found) {
			const Type found_type = scene_node_type(p_written.range, walk.node->node, std::string());
			agree = agree && !found_type.is_error() && (!type || found_type == *type);
			type = found_type;
		}
	}
	for (const NodeWalk &walk : found) {
		refer_node_path(p_written, walk);
		record_walk(p_written, walk);
	}
	if (!type || !agree) {
		return std::nullopt;
	}
	type->nullable = p_optional;
	return type;
}

// Each name in the path of `$X` refers to the node it reaches in a scene;
// the name of `%Name` without the "%". Not the parts of a string written
// with escapes.
void Checker::refer_node_path(const Expr &p_get_node, const NodeWalk &p_walk) {
	const std::vector<Token> &tokens = cls.source->tokens;
	using Bytes = std::optional<std::pair<uint32_t, uint32_t>>;
	std::vector<Bytes> parts;
	const TokenRange range = unparenthesized(p_get_node.range);
	for (uint32_t i = range.first; i <= range.last && i < tokens.size(); i++) {
		const Token &token = tokens[i];
		if (token.kind == TokenKind::Dollar || token.kind == TokenKind::Percent || token.kind == TokenKind::Slash) {
			continue;
		}
		if (token.kind != TokenKind::String) {
			parts.push_back(Bytes({ token.offset, token.end() }));
			continue;
		}
		const bool plain = token.length == token.text.size() + 2;
		uint32_t first = 0; // Of the part in the string.
		for (uint32_t c = 0; c <= token.text.size(); c++) {
			if (c < token.text.size() && token.text[c] != '/') {
				continue;
			}
			const uint32_t unique = c > first && token.text[first] == '%';
			parts.push_back(plain ? Bytes({ token.offset + 1 + first + unique, token.offset + 1 + c }) : Bytes());
			first = c + 1;
		}
	}
	// The parts before are those of the node path it is on.
	const std::vector<std::string> names = path_parts(p_get_node.text);
	if (parts.size() != names.size() || p_walk.reached.size() < names.size()) {
		return;
	}
	const size_t on = p_walk.reached.size() - names.size();
	for (size_t i = 0; i < names.size(); i++) {
		if (parts[i] && !names[i].empty() && names[i] != "." && names[i] != "..") {
			refer_bytes(parts[i]->first, parts[i]->second, { DeclId::Kind::Node, p_walk.reached[on + i]->scene, p_walk.reached[on + i]->node.path });
		}
	}
}

void Checker::record_walk(const Expr &p_get_node, const NodeWalk &p_walk) {
	const TokenRange range = unparenthesized(p_get_node.range);
	if (!outputs.node_paths || range.last >= cls.source->tokens.size()) {
		return;
	}
	const std::vector<ViewNode> &view = classes.views.at(p_walk.scene).nodes;
	const auto walked = [&](const ViewNode *p_node) {
		NodePathWalk::Node made{ p_node->path, {} };
		while (p_node) {
			const std::string root = p_node->owner.empty() ? std::string(".") : p_node->owner;
			made.scenes.emplace_back(root, p_node->scene);
			const auto owner = std::find_if(view.begin(), view.end(), [&](const ViewNode &p_each) { return root != "." && p_each.path == root; });
			p_node = owner == view.end() ? nullptr : &*owner;
		}
		return made;
	};
	// From the node that the node path it is on reaches, or else the walk's
	// start, as far as a `%Name` in it.
	const std::vector<std::string> parts = path_parts(p_get_node.text);
	if (p_walk.reached.size() < parts.size()) {
		return;
	}
	const size_t on = p_walk.reached.size() - parts.size();
	const ViewNode *from = on > 0 ? p_walk.reached[on - 1] : p_walk.from;
	for (size_t i = 0; i < parts.size(); i++) {
		from = parts[i][0] == '%' ? p_walk.reached[on + i] : from;
	}
	const std::vector<Token> &tokens = cls.source->tokens;
	outputs.node_paths->push_back({ tokens[range.first].offset, tokens[range.last].end(), p_get_node.text, p_walk.scene, walked(from), walked(p_walk.node) });
}

// The type of a node of a scene (spec §7.1, §7.4): the class of its script
// when that is a script of this language, or else its engine class; Error
// after reporting. `p_what` names the node in messages.
Type Checker::scene_node_type(const TokenRange &p_at, const SceneNode &p_node, const std::string &p_what) {
	const std::string &script = p_node.script.empty() ? p_node.instance_script : p_node.script;
	if (is_script_path(script)) {
		const ClassDecl *header = script_header(script);
		if (!header) {
			error(p_at, p_what + " has the script " + script + ", which cannot be read.");
			return Type::of(TypeKind::Error);
		}
		return script_class_type(*header, script);
	}
	// A script of another language, by its class as reflection shows it
	// (spec §11.1), also while its members are not read; by the engine class
	// when it cannot be read.
	const ForeignClass *foreign = script.empty() ? nullptr : foreign_class(script);
	if (foreign && !foreign->native.empty()) {
		return foreign_class_type(script, *foreign);
	}
	if (!engine.class_exists(p_node.type)) {
		error(p_at, p_what + " is a " + p_node.type + ", which is not supported yet.");
		return Type::of(TypeKind::Error);
	}
	return Type::object(p_node.type);
}

/* load() and preload() */

bool Checker::has_extension(const std::string &p_path, std::initializer_list<const char *> p_extensions) {
	const size_t dot = p_path.find_last_of("./");
	const std::string extension = dot != std::string::npos && p_path[dot] == '.' ? p_path.substr(dot) : std::string();
	return std::any_of(p_extensions.begin(), p_extensions.end(), [&](const char *p_extension) { return extension == p_extension; });
}

// The path that a preload() of one literal String names, from this
// script's directory when it is relative, as in GDScript; a uid:// path as
// written. Empty for any other preload().
std::string Checker::preload_path(const Expr &p_call) const {
	// As in GDScript, not a StringName or a NodePath
	// (modules/gdscript/gdscript_analyzer.cpp:4735-4736).
	if (p_call.args.size() != 1 || p_call.args[0]->kind != ExprKind::StringLiteral || p_call.args[0]->op != TokenKind::String) {
		return std::string();
	}
	return resolved_path(p_call.args[0]->text, options.path);
}

// A file that the class loads as it loads and that loads this script again
// is a compile error: that file would wait for it (spec §7.6).
void Checker::check_load_cycles() {
	if (!options.project || loading()) {
		return;
	}
	std::set<std::string> no_way_back; // The files from which no load leads back to this script.
	for (const LoadEdge &edge : classes.load_edges(cls, options.path)) {
		std::vector<std::string> chain;
		if (edge.file.empty() || !loads_this_script(edge.file, no_way_back, chain)) {
			continue;
		}
		std::string cycle;
		for (const std::string &file : chain) {
			cycle += file + " -> ";
		}
		cycle += script_file(options.path);
		if (edge.container) {
			const std::string where = edge.through.empty() ? "A container of this class is built as the class loads" : "This builds a container of " + edge.evaluated + " as the class loads, at " + edge.through + ",";
			error(edge.at, where + ", which loads this script again (" + cycle + "); build it where it is used.");
		} else if (!edge.evaluated.empty()) {
			const std::string where = edge.through.empty() ? edge.evaluated + " is evaluated as the class loads" : "This evaluates " + edge.evaluated + " as the class loads, at " + edge.through + ",";
			error(edge.at, where + " and its script loads this script again (" + cycle + "); evaluate it once the class has loaded, or migrate a GDScript file of the cycle too.");
		} else {
			error(edge.at, "This preload loads this script again (" + cycle + "); load one of them with load() where it is used.");
			// In code that runs after the class loads, load() of the path gives
			// what the preload gave, the resource loaded with the class, of the
			// same type (spec §7.6, §10.2).
			if (edge.later) {
				fix({ { TokenRange{ edge.at.first, edge.at.first }, "load" } }, FixKind::RuntimeLoad);
			}
		}
	}
}

// The shortest chain of loads from `p_file` back to this script, found
// breadth first, without its first file; false when there is none, and then
// none of the files reached leads back either.
bool Checker::loads_this_script(const std::string &p_file, std::set<std::string> &r_no_way_back, std::vector<std::string> &r_chain) {
	const std::string self = script_file(options.path);
	std::map<std::string, std::string> from{ { p_file, std::string() } }; // Each file reached, by the one that loads it.
	for (std::deque<std::string> next{ p_file }; !next.empty(); next.pop_front()) {
		const std::string &file = next.front();
		if (file == self) {
			for (std::string at = from[file]; !at.empty(); at = from[at]) {
				r_chain.insert(r_chain.begin(), at);
			}
			return true;
		}
		if (r_no_way_back.count(file)) {
			continue;
		}
		for (const std::string &loaded : classes.loaded_with(file)) {
			if (!loaded.empty() && from.emplace(loaded, file).second) {
				next.push_back(loaded);
			}
		}
	}
	for (const auto &[file, _] : from) {
		r_no_way_back.insert(file);
	}
	return false;
}

// The file at a preload's path: the file a uid names; empty when there is none.
std::string Checker::preload_file(const std::string &p_path) const {
	if (p_path.rfind("uid://", 0) == 0) {
		return options.project ? options.project->uid_path(p_path) : std::string();
	}
	return p_path;
}

// The type of the resource in a file other than a script, by what it holds
// (spec §7.4): a scene is PackedScene[T], T its root's type; any other
// resource the class its file loads as, or its script's class. nullopt
// when the project has no such file. An imported scene that the project
// does not show, as one not imported yet, is a PackedScene of unknown root.
std::optional<Type> Checker::content_type(const Expr &p_at, const std::string &p_file) {
	if (is_scene_file(p_file, options.project)) {
		const std::optional<Scene> scene = options.project ? options.project->scene(p_file) : std::nullopt;
		if (const SceneNode *root = scene ? scene->find_node(".") : nullptr) {
			const Type root_type = scene_node_type(p_at.range, *root, "The root of " + p_file);
			return root_type.is_error() ? root_type : Type::scene(root_type);
		}
		if (has_extension(p_file, { ".tscn", ".scn" })) {
			return std::nullopt;
		}
	}
	const std::optional<ResourceInfo> resource = options.project ? options.project->resource(p_file) : std::nullopt;
	if (!resource) {
		return std::nullopt;
	}
	return resource_type(p_at, p_file, *resource);
}

// The file that load() of one literal path names; "" for another path.
std::string Checker::literal_load_file(const Expr &p_call) const {
	if (p_call.args.size() != 1 || p_call.args[0]->kind != ExprKind::StringLiteral || p_call.args[0]->op != TokenKind::String) {
		return std::string();
	}
	const std::string &written = p_call.args[0]->text;
	if (written.find("://") != std::string::npos && written.rfind("res://", 0) != 0 && written.rfind("uid://", 0) != 0) {
		return std::string(); // Such as user://.
	}
	return preload_file(resolved_path(written, "res://"));
}

// The scene that a PackedScene[T] is statically known to be (spec §7.4):
// that of preload(), of load() of a literal path, or of a constant one of
// them initializes; nullopt for another.
std::optional<Scene> Checker::known_scene(const Expr &p_value) {
	std::string file;
	if (p_value.constant && p_value.constant->kind == ConstValue::Kind::Preload) {
		file = preload_file(p_value.constant->text);
	} else if (p_value.kind == ExprKind::Call && p_value.text == "load" && p_value.base && p_value.base->text == "ResourceLoader") {
		file = literal_load_file(p_value); // load(), checked as ResourceLoader.load().
	}
	return options.project && !loading() && is_scene_file(file, options.project) ? options.project->scene(file) : std::nullopt;
}

// load() of one literal path in the project, typed as preload() types it
// (spec §7.4), but a script as the resource it is, not its class (§2.1).
// A relative path is from res://, as the engine resolves it
// (core/io/resource_loader.cpp:693-694, ed1daf0). nullopt for any other
// path, and for a file the project does not have, which the engine's
// Resource? types.
std::optional<Type> Checker::literal_load(const Expr &p_call) {
	const std::string file = literal_load_file(p_call);
	if (file.empty()) {
		return std::nullopt;
	}
	if (is_script_file(file)) {
		return options.project && options.project->resource(file) ? std::optional<Type>(script_value_type(file)) : std::nullopt;
	}
	if (loading()) {
		return Type::of(TypeKind::Error); // Resources are not read while loading.
	}
	return content_type(p_call, file);
}

// preload() of a resource (spec §7.4): a scene is PackedScene[T], T its
// root's type; a script its class (§2.1); any other resource the class its
// file loads as, or its script's class. It is a constant, which the class
// loads as it loads, as GDScript loads it as it compiles the script
// (modules/gdscript/gdscript_analyzer.cpp:4723-4780).
Type Checker::check_preload(Expr &r_expr) {
	if (completion && r_expr.args.size() == 1 && r_expr.args[0]->kind == ExprKind::StringLiteral && at_cursor(r_expr.args[0]->text)) {
		complete_string(nullptr, 0, false);
		return set(r_expr, Type::of(TypeKind::Error));
	}
	const std::string path = preload_path(r_expr);
	if (path.empty()) {
		return fail_call(r_expr, "preload() takes one literal path, a String.");
	}
	r_expr.args[0]->text = path;
	// A constant expression (spec §4.5, §7.4).
	const auto loaded = [&](const Type &p_type) {
		auto value = std::make_shared<ConstValue>();
		value->kind = ConstValue::Kind::Preload;
		value->type = p_type;
		value->text = path;
		return value;
	};
	// A uid stays what is loaded, so that the file can move.
	const std::string file = preload_file(path);
	if (file.empty() && !loading()) {
		return fail(r_expr, "There is no resource with the uid " + path + ".");
	}
	Type type;
	Type script_class;
	if (is_script_file(file)) {
		// Read without loading, also while only the declarations are
		// checked, so that other classes see the types it names.
		script_class = preloaded_class(r_expr, file);
		if (script_class.is_error() && !loading()) {
			return set(r_expr, script_class);
		}
		type = script_value_type(file);
	} else if (loading()) {
		// Resources are not read while loading, so its type is unknown here;
		// a constant still holds it, for GDScript to read (spec §11.3).
		r_expr.constant = loaded(Type::object("Resource"));
		return set(r_expr, Type::of(TypeKind::Error));
	} else {
		const std::optional<Type> content = content_type(r_expr, file);
		if (!content) {
			return fail(r_expr, std::string(is_scene_file(file, options.project) ? "There is no scene at " : "There is no resource at ") + file + ".");
		}
		if (content->is_error()) {
			return set(r_expr, *content);
		}
		type = *content;
	}
	refer(r_expr.name_token, language_id("@GlobalScope", "preload"));
	check_value(*r_expr.args[0]);
	const auto value = loaded(type);
	if (is_script_file(file)) {
		value->script = file;
		value->script_class = script_class;
	}
	r_expr.constant = value;
	return set(r_expr, type);
}

// The class of a preloaded script (spec §2.1), from its header, or from
// reflection for another language; Error after reporting one that cannot
// be read, and also without reporting one of another language without a
// global name while only the declarations are checked, which load no
// script.
Type Checker::preloaded_class(const Expr &p_preload, const std::string &p_file) {
	if (is_script_path(p_file)) {
		const ClassDecl *header = script_header(p_file);
		if (!header) {
			error(p_preload.range, "There is no script of this language at " + p_file + ".");
			return Type::of(TypeKind::Error);
		}
		return script_class_type(*header, p_file);
	}
	const ForeignClass *foreign = foreign_class(p_file);
	if (!foreign || foreign->native.empty()) {
		if (!loading()) {
			error(p_preload.range, "There is no script at " + p_file + ", or it cannot be loaded.");
		}
		return Type::of(TypeKind::Error);
	}
	return foreign_class_type(p_file, *foreign);
}

// A script used as a value (spec §2.1): of the class of its resource, such
// as GDScript, as the project knows it.
Type Checker::script_value_type(const std::string &p_file) const {
	const std::optional<ResourceInfo> resource = options.project ? options.project->resource(p_file) : std::nullopt;
	if (resource && engine.class_exists(resource->type) && engine.inherits(resource->type, "Script")) {
		return Type::object(resource->type);
	}
	return Type::object("Script");
}

// The class of a preloaded resource: its script's, or the engine class its
// file loads as, as GDScript types it by the resource it loads
// (modules/gdscript/gdscript_analyzer.cpp:4757-4780).
Type Checker::resource_type(const Expr &p_preload, const std::string &p_path, const ResourceInfo &p_resource) {
	if (!p_resource.script_class.empty()) {
		TypeRef ref;
		ref.name = p_resource.script_class;
		ref.range = p_preload.range;
		ref.name_token = NO_TOKEN;
		return resolve(ref, false);
	}
	if (!engine.class_exists(p_resource.type) || !(p_resource.type == "Resource" || engine.inherits(p_resource.type, "Resource"))) {
		error(p_preload.range, "The file at " + p_path + " is not a resource the engine knows" + (p_resource.type.empty() ? std::string(".") : ": " + p_resource.type + "."));
		return Type::of(TypeKind::Error);
	}
	return Type::object(p_resource.type);
}

/* Connections and attached scripts (spec §7.7) */

// The members of this class that the scene's animation tracks and
// synchronized properties name (spec §7.7), each resolved as $X is. The
// class must have them, and the engine finds them by name, so they must be
// pub (§10.5). An engine class may take names that it does not list: those
// with a slash, as metadata/ (core/object/object.cpp:279; ed1daf0), and any
// where the class has _set() or _get(). A path that leads to no node is
// left to the engine at run time.
void Checker::check_named_members() {
	const TokenRange header{ cls.extends_token, cls.extends_token };
	const Type self = script_class_type(cls, options.path);
	const bool takes_any = function_index.count("_set") || function_index.count("_get");
	for (const Scene &scene : scenes) {
		view_of(scene);
		// The same for each script the scene places.
		std::optional<std::vector<const ViewNode *>> &named_on = classes.views.at(scene.path).named;
		if (!named_on || named_on->size() != scene.named_members.size()) {
			named_on.emplace();
			for (const SceneNamedMember &named : scene.named_members) {
				named_on->push_back(walk_node_path(scene, named.from, named.node).node);
			}
		}
		for (size_t i = 0; i < scene.named_members.size(); i++) {
			const SceneNamedMember &named = scene.named_members[i];
			const ViewNode *node = (*named_on)[i];
			if (!node || (node->node.script.empty() ? node->node.instance_script : node->node.script) != options.path) {
				continue;
			}
			const auto shown = [](const std::string &p_path) { return p_path == "." ? std::string("the root") : p_path; };
			const std::string what = named.method ? "calls " + named.name + "() on " + shown(node->path) : (named.animation.empty() ? "synchronizes \"" : "animates \"") + named.name + "\" of " + shown(node->path);
			const std::string where = scene.path + ": " + (named.animation.empty() ? shown(named.from) : "the animation \"" + named.animation + "\" of " + shown(named.from)) + " " + what;
			const auto refer_named = [&](const DeclId &p_target) {
				if (outputs.references) {
					Reference reference;
					reference.target = p_target;
					reference.scene = scene.path;
					reference.node = node->path;
					reference.named = named;
					outputs.references->push_back(std::move(reference));
				}
			};
			const NamedMember member = named_member(self, named.method ? builtin::MemberName::Kind::Method : builtin::MemberName::Kind::Property, named.name);
			const bool declared = member.id.kind == DeclId::Kind::Script;
			const VarDecl *static_var = named.method || declared ? nullptr : find_named(cls.all_static_vars, named.name);
			if (declared) {
				refer_named(member.id);
			} else if (static_var) {
				refer_named(script_id(declaring(cls, *static_var, &ClassDecl::static_vars).path, static_var->name));
			}
			const bool lacking = named.method ? !member.found || member.is_virtual : !member.found && !static_var && !takes_any && named.name.find('/') == std::string::npos;
			if (member.hidden) {
				error_in_scene(own_name(member, header), scene, node->path, where + not_pub(named.method));
				fix(pub_fix(member.id.scope, member.name_token));
			} else if (lacking) {
				error_in_scene(header, scene, node->path, where + ", which this class does not declare.");
			}
		}
	}
}

// Connections saved in scenes to methods of this class (spec §7.7), on a
// node with it or on an instance of a scene whose root has it, and from such
// a node to one without a script; either end may be inside a scene it
// instances. The method must exist and take what
// the signal passes. The engine finds the method and the signal by name,
// so both must be pub, unless the method overrides an engine virtual
// (§10.5). A method of the engine class that is not virtual is found so too.
void Checker::check_connections() {
	using Kind = builtin::MemberName::Kind;
	const TokenRange header{ cls.extends_token, cls.extends_token };
	const Type self = script_class_type(cls, options.path);
	for (const Scene &scene : scenes) {
		for (const SceneConnection &connection : scene.connections) {
			const ViewNode *source = view_node(scene, connection.source);
			const bool sends = source && (source->node.script.empty() ? source->node.instance_script : source->node.script) == options.path;
			const NamedMember sent = sends ? named_member(self, Kind::Signal, connection.signal) : NamedMember();
			if (sent.id.kind == DeclId::Kind::Script && outputs.references) {
				Reference reference;
				reference.target = sent.id;
				reference.scene = scene.path;
				reference.node = connection.source;
				reference.connection = connection;
				outputs.references->push_back(std::move(reference));
			}
			const ViewNode *target = view_node(scene, connection.target);
			const std::string target_script = !target ? std::string() : (target->node.script.empty() ? target->node.instance_script : target->node.script);
			// A node without a script takes the call on its engine class, which
			// the check of the sender's class sees.
			const bool engine_target = target && target_script.empty() && sends && engine.class_exists(target->node.type);
			if (!target || (target_script != options.path && !engine_target)) {
				continue;
			}
			const std::string where = scene.path + ": the signal \"" + connection.signal + "\" of " + connection.source + " is connected to " + connection.method + "()";
			const NamedMember method = named_member(engine_target ? Type::object(target->node.type) : self, Kind::Method, connection.method);
			const TokenRange at = engine_target ? own_name(sent, header) : own_name(method, header);
			if (!method.found || method.is_virtual) {
				error_in_scene(engine_target ? at : header, scene, connection.target, where + (engine_target ? ", but " + target->node.type + " has no such method." : ", which this class does not declare."));
				continue;
			}
			const FuncDecl *function = method.function;
			if (method.hidden) {
				error_in_scene(at, scene, connection.target, where + not_pub(true));
				fix(pub_fix(method.id.scope, method.name_token));
			}
			if (function && outputs.references) {
				Reference reference;
				reference.target = method.id;
				reference.scene = scene.path;
				reference.node = connection.target;
				reference.connection = connection;
				outputs.references->push_back(std::move(reference));
			}
			const NamedMember signal = source ? node_signal(source->node, connection.signal) : NamedMember();
			if (source && !signal.found && engine.class_exists(source->node.type)) {
				error_in_scene(header, scene, connection.target, where + ", but " + connection.source + " has no such signal.");
			} else if (signal.hidden) {
				error_in_scene(header, scene, connection.target, where + ", but that signal is not pub; the engine connects only pub signals by name.");
				fix(pub_fix(signal.id.scope, signal.name_token));
			}
			if (!signal.found || signal.unknown) {
				continue;
			}
			// The signal's arguments that the connection keeps, then the values it
			// binds, as the engine connects them (scene/resources/packed_scene.cpp:668-679;
			// ed1daf0).
			const std::vector<Type> &arguments = signal.signature.params;
			const size_t kept = size_t(std::max(0, int(arguments.size()) - connection.unbinds));
			Signature passed;
			passed.params.assign(arguments.begin(), arguments.begin() + kept);
			for (const SceneValue &bound : connection.binds) {
				passed.params.push_back(stored_type(bound));
			}
			const Misfit misfit = compiler::misfit(method.signature, passed, [&](const Type &p_from, const Type &p_to) { return !p_to.is_storable() || assignable(p_from, p_to); });
			if (misfit.counts) {
				error_in_scene(at, scene, connection.target, where + ", which passes " + std::to_string(passed.params.size()) + " argument(s); " + connection.method + "() takes " + argument_count(method.signature) + ".");
				continue;
			}
			// What the connection passes flows into a parameter without a type, as
			// from its place in the scene.
			for (size_t i = 0; function && options.inflows && i < passed.params.size() && i < function->params.size(); i++) {
				if (function->params[i].slot >= 0) {
					options.inflows->records.flows.push_back({ function->params[i].slot, passed.params[i], { scene.path, uint32_t(&connection - scene.connections.data()) } });
				}
			}
			for (const size_t i : misfit.arguments) {
				const ParamDecl *named = function && method.id.scope == options.path ? &function->params[std::min(i, function->params.size() - 1)] : nullptr;
				error_in_scene(named ? TokenRange{ named->name_token, named->name_token } : at, scene, connection.target, where + ", which passes " + passed.params[i].error_text() + " here.");
				fix_taking_none(passed.params[i], function && i < function->params.size() ? &function->params[i] : nullptr, method.id.scope);
			}
		}
	}
}

// Each node of the scene and each resource it holds that has the class
// set, with its name in messages and the node it marks.
void Checker::for_each_attached(const std::function<void(const std::string &, const std::string &)> &p_check) {
	for (const SceneNode &node : scenes[0].nodes) {
		if (node.script == options.path) {
			p_check(node.path == "." ? std::string("the root") : node.path, node.path);
		}
	}
	for (const SceneResource &resource : scenes[0].resources) {
		if (resource.script == options.path) {
			p_check(resource.shown(), std::string());
		}
	}
}

// No node or resource has an abstract class (spec §4.1), which the engine
// refuses to set (core/object/object.cpp:976; ed1daf0); nor one whose
// _init() has required parameters, which the engine does not pass (§6.2).
void Checker::check_attached() {
	const TokenRange header{ cls.extends_token, cls.extends_token };
	const FuncDecl *init = init_of(cls);
	const bool takes = init && init->required() > 0;
	for_each_attached([&](const std::string &p_shown, const std::string &p_node) {
		const std::string has = scenes[0].path + ": " + p_shown + " has " + error_name(cls, options.path);
		if (cls.is_abstract) {
			error_in_scene(header, scenes[0], p_node, has + ", which is abstract and cannot be set on a " + (p_node.empty() ? "resource." : "node."));
		}
		if (takes) {
			error_in_scene(own_name(*init, cls.functions, header), scenes[0], p_node, has + ", whose _init() has required parameters, which the engine does not pass.");
		}
	});
}

// A signal of a node in a scene: one its script of this language declares
// (spec §4.7), or one of its engine class. Unknown for a script of another
// language, or one with errors.
Checker::NamedMember Checker::node_signal(const SceneNode &p_node, const std::string &p_signal) {
	const std::string &script = p_node.script.empty() ? p_node.instance_script : p_node.script;
	if (!script.empty() && (!is_script_path(script) || !script_decl(script))) {
		NamedMember unknown;
		unknown.found = unknown.unknown = true;
		return unknown;
	}
	return named_member(script.empty() ? Type::object(p_node.type) : Type::script_class(script, script, p_node.type), builtin::MemberName::Kind::Signal, p_signal);
}

/* Scene requirements and stored exports (spec §7) */

// @owner(T) and @parent(T): a class of this language, an interface or an
// engine class, on a class that extends Node (spec §7.3).
void Checker::declare_requirement(const std::optional<TypeRef> &p_ref, Type &r_type, const std::string &p_annotation) {
	if (!p_ref) {
		return;
	}
	r_type = resolve(*p_ref, false);
	if (r_type.is_error()) {
		return;
	}
	if (r_type.kind != TypeKind::Object || r_type.nullable) {
		error(p_ref->range, p_annotation + " takes a class or an interface, not " + r_type.error_text() + ".");
		r_type = Type::of(TypeKind::Error);
	} else if (!engine.inherits(cls.native_base, "Node")) {
		error(p_ref->range, p_annotation + " is for classes that extend Node.");
		r_type = Type::of(TypeKind::Error);
	}
}

// Each node of the scene whose check this is that has the class or a
// subclass: attached, or as the root of a scene it instances.
void Checker::for_each_placement(const std::function<void(const Scene &, const SceneNode &)> &p_check) {
	for (const Scene &scene : scenes) {
		for (const SceneNode &node : scene.nodes) {
			if (extends_script(node.script.empty() ? node.instance_script : node.script, options.path)) {
				p_check(scene, node);
			}
		}
	}
}

// That a node of a scene is what @owner(T) or @parent(T) requires; a class
// of another language is left to the check at run time.
void Checker::check_required(const TokenRange &p_at, const Scene &p_scene, const SceneNode &p_placed, const SceneNode &p_node, const Type &p_required, const std::string &p_what, const std::string &p_annotation) {
	const std::string &script = p_node.script.empty() ? p_node.instance_script : p_node.script;
	if (!script.empty() && !is_script_path(script) && !p_required.is_interface && !p_required.script.empty()) {
		return;
	}
	check_required_type(p_at, p_scene, p_placed, scene_node_type(p_at, p_node, p_scene.path + ": " + p_what), p_required, p_what, p_annotation);
}

void Checker::check_required_type(const TokenRange &p_at, const Scene &p_scene, const SceneNode &p_placed, const Type &p_found, const Type &p_required, const std::string &p_what, const std::string &p_annotation) {
	if (!p_found.is_error() && !assignable(p_found, p_required)) {
		error_in_scene(p_at, p_scene, p_placed.path, p_scene.path + ": " + p_what + " is " + p_found.error_text() + ", not " + p_required.error_text() + " (" + p_annotation + ").");
	}
}

// Where scenes place the script, its owner satisfies @owner(T) (spec §7.3):
// that of a node is the root of the scene that stores it, and that of a
// scene's root the root of each scene that instances it. The root of a
// scene used as a root has none.
void Checker::check_owner_scenes() {
	if (!cls.owner_ref || cls.owner_type.is_error()) {
		return;
	}
	for_each_placement([&](const Scene &p_scene, const SceneNode &p_node) {
		const ViewNode *placed = view_node(p_scene, p_node.path);
		const ViewNode *owner = placed && !placed->owner.empty() ? view_node(p_scene, placed->owner) : nullptr;
		const std::string use = placed && !owner ? classes.root_use(p_scene.path) : std::string();
		if (owner) {
			check_required(cls.owner_ref->range, p_scene, p_node, owner->node, cls.owner_type, "the owner of " + p_node.path, "@owner");
		} else if (!use.empty()) {
			const bool main = p_scene.path == options.project->main_scene();
			error_in_scene(cls.owner_ref->range, p_scene, p_node.path, p_scene.path + (main ? ": the main scene's root has no owner (@owner)." : ": the root has no owner where " + use + " (@owner)."));
		}
	});
}

// Where scenes place the script, its parent satisfies @parent(T) (spec
// §7.3): the parent in the scene, that of a scene's root in each scene that
// instances it, and the root viewport, a Window, for the main scene's root
// (scene/main/scene_tree.cpp:1762-1765, 2068; ed1daf0). The root of a scene
// used otherwise is checked at run time.
void Checker::check_parent_scenes() {
	if (!cls.parent_ref || cls.parent_type.is_error()) {
		return;
	}
	const TokenRange &at = cls.parent_ref->range;
	for_each_placement([&](const Scene &p_scene, const SceneNode &p_node) {
		const NodeWalk walk = walk_node_path(p_scene, p_node.path, "..");
		if (walk.node) {
			check_required(at, p_scene, p_node, walk.node->node, cls.parent_type, "the parent of " + p_node.path, "@parent");
		} else if (walk.leaves && p_scene.path == options.project->main_scene()) {
			check_required_type(at, p_scene, p_node, Type::object("Window"), cls.parent_type, "the parent of the main scene's root", "@parent");
		}
	});
}

// The keys and values that the scene stores for this class's exports: each
// key as a reference, each value as the engine writes it
// into the member (spec §4.3), and the scenes it holds for a PackedScene[T],
// which may leave to instantiate(...) only what that asks for (§7.4). On the nodes
// with the class, on the instances of scenes whose root has it, on the nodes
// with it inside instanced scenes that the scene changes, and on the
// resources with it that the scene or resource file holds.
void Checker::check_stored_exports() {
	std::vector<const VarDecl *> exports;
	for (const VarDecl &member : cls.members) {
		if (member.is_export) {
			exports.push_back(&member);
		}
	}
	const auto check = [&](const Scene &p_scene, const std::vector<std::pair<std::string, SceneValue>> &p_properties, const std::string &p_shown, const std::string &p_node, const std::string &p_resource) {
		const auto refer_property = [&](const std::string &p_property, const DeclId &p_target, const std::vector<int> &p_path) {
			if (!outputs.references) {
				return;
			}
			Reference reference;
			reference.target = p_target;
			reference.scene = p_scene.path;
			reference.node = p_node;
			reference.resource = p_resource;
			reference.property = p_property;
			reference.value_path = p_path;
			if (std::none_of(outputs.references->begin(), outputs.references->end(), [&](const Reference &p_existing) {
					return p_existing.target == reference.target && p_existing.scene == reference.scene && p_existing.node == reference.node &&
							p_existing.resource == reference.resource && p_existing.property == reference.property && p_existing.value_path == reference.value_path;
				})) {
				outputs.references->push_back(std::move(reference));
			}
		};
		for (const VarDecl *member : exports) {
			for (const auto &[name, stored] : p_properties) {
				// A value saved for a member without a type flows into it, from its
				// place in the scene; into an exported Array of scenes, its
				// elements.
				if (name == member->name && member->slot >= 0 && options.inflows) {
					const bool elements = is_wide(member->slot) && !options.inflows->slots[size_t(member->slot)].container.empty();
					const std::string place = p_node + "\n" + p_resource;
					for (size_t i = 0; i < (elements ? stored.items.size() : 1); i++) {
						const uint32_t at = uint32_t(std::hash<std::string>()(elements ? place + "\n" + std::to_string(i) : place));
						options.inflows->records.flows.push_back({ member->slot, stored_type(elements ? stored.items[i] : stored), { p_scene.path, at }, elements ? Inflows::Part::Element : Inflows::Part::Whole });
					}
				}
				if (name != member->name || member->type.is_error()) {
					continue;
				}
				refer_property(name, script_id(options.path, member->name), {});
				const TokenRange at{ member->name_token, member->name_token };
				// The check of a missing value reports it (spec §7.5); an @late
				// member stays unassigned (§6.3).
				if (stored.type == "Nil" && (member->must_assign || member->is_late)) {
					continue;
				}
				const std::optional<SceneValue> value = stored.to_nodes ? with_nodes(stored, member->type, p_scene, p_node) : stored;
				// The engine converts a container to the type of the one the
				// member holds, which a T? does only while it is not None.
				const bool converted = member->type.kind != TypeKind::Option || (member->initializer && member->initializer->kind != ExprKind::NoneLiteral);
				const std::string why = value ? unwritable(member->type, *value, converted, std::string(), [&](const DeclId &p_target, const std::vector<int> &p_path) { refer_property(name, p_target, p_path); }) : std::string();
				if (!why.empty()) {
					error_in_scene(at, p_scene, p_node, p_scene.path + ": the value stored for \"" + name + "\" of " + p_shown + " does not fit its type: " + why + ".");
					// A missing object, after which the game runs (spec §7.5).
					errors.back().runs = value->type == "Nil" && member->type.kind == TypeKind::Object;
				} else if (value) {
					each_stored_scene(member->type, *value, [&](const Scene &p_stored, const Type &p_to) {
						report_unfit_scene(&p_stored, Type::of(TypeKind::Error), p_to, [&](const std::string &p_why) { error_in_scene(at, p_scene, p_node, p_scene.path + ": \"" + name + "\" of " + p_shown + " holds " + p_stored.path + ", which " + p_why); });
					});
				}
			}
		}
	};
	if (exports.empty()) {
		return;
	}
	for_each_placement([&](const Scene &p_scene, const SceneNode &p_node) {
		if (placed_class(p_node.script.empty() ? p_node.instance_script : p_node.script)) {
			check(p_scene, p_node.properties, p_node.path, p_node.path, std::string());
		}
	});
	for (const SceneNode &change : scenes[0].nodes) {
		const ViewNode *changed = change.type.empty() && !change.is_instance && change.script.empty() ? view_node(scenes[0], change.path) : nullptr;
		const std::string script = changed ? (changed->node.script.empty() ? changed->node.instance_script : changed->node.script) : std::string();
		if (extends_script(script, options.path) && placed_class(script)) {
			check(scenes[0], change.properties, change.path, change.path, std::string());
		}
	}
	for (const SceneResource &resource : scenes[0].resources) {
		if (extends_script(resource.script, options.path) && !resource.unread && placed_class(resource.script)) {
			check(scenes[0], resource.properties, resource.shown(), std::string(), resource.path);
		}
	}
}

// Calls `p_f` with each scene that a value stored for the type holds where a
// PackedScene[T] goes, with that type: the value, or what a container holds
// (spec §7.4).
void Checker::each_stored_scene(const Type &p_type, const SceneValue &p_value, const std::function<void(const Scene &, const Type &)> &p_f) {
	const Type type = p_type.unwrapped();
	if (const std::optional<Scene> scene = is_typed_scene(type) && is_scene_file(p_value.path, options.project) ? options.project->scene(p_value.path) : std::nullopt) {
		p_f(*scene, type);
	}
	for (size_t i = 0; is_typed_container(type) && i < p_value.items.size(); i++) {
		each_stored_scene(type.args.size() == 1 || i % 2 == 0 ? type.args[0] : type.args[1], p_value.items[i], p_f);
	}
}

// A resource has no ready phase, so the file gives each member of a
// resource with the class that must be assigned and that the _init it
// runs does not assign (spec §6.2). Only exports are stored. The game runs
// all the same: reading one without a value fails the check at run time.
void Checker::check_resource_values() {
	for (const SceneResource &resource : scenes[0].resources) {
		const ClassDecl *placed = extends_script(resource.script, options.path) && !resource.unread ? placed_class(resource.script) : nullptr;
		if (!placed) {
			continue;
		}
		for (const VarDecl &member : cls.members) {
			const bool given = std::any_of(resource.properties.begin(), resource.properties.end(), [&](const auto &p_property) { return p_property.first == member.name && p_property.second.type != "Nil"; });
			if (member.must_assign && !given && !init_assigns(*placed, member.name)) {
				const std::string why = member.is_export ? ", an export that must be assigned." : ", which must be assigned and is not exported.";
				error_in_scene(TokenRange{ member.name_token, member.name_token }, scenes[0], std::string(), scenes[0].path + ": " + resource.shown() + " has no value for \"" + member.name + "\"" + why);
				errors.back().runs = true;
				if (member.is_export && member.declared_type) {
					fix_optional(*member.declared_type);
				}
			}
		}
	}
}

// A node below a scene's root has no creator either, a placed instance of
// another scene among them, so its _init assigns each member that must be
// assigned and is not exported (spec §6.2); the check of the scene's use
// reports the exports (§7.5). The game runs all the same: the node fails the
// check as it becomes ready.
void Checker::check_node_members() {
	for_each_placement([&](const Scene &p_scene, const SceneNode &p_node) {
		const ClassDecl *placed = p_node.path == "." ? nullptr : placed_class(p_node.script.empty() ? p_node.instance_script : p_node.script);
		if (!placed) {
			return;
		}
		for (const VarDecl &member : cls.members) {
			if (member.must_assign && !member.is_export && !init_assigns(*placed, member.name)) {
				error_in_scene(TokenRange{ member.name_token, member.name_token }, p_scene, p_node.path, p_scene.path + ": " + p_node.path + " has no value for \"" + member.name + "\", which must be assigned and is not exported. Mark it @late if later code assigns it.");
				errors.back().runs = true;
			}
		}
	});
}

// Where the scene is used as a root, each node of its view with the class
// gets a value for each of its exports that must be assigned and that the
// _init it runs does not assign, from any of the scenes it is built from
// (spec §7.5); the root only in the main scene,
// since whoever instantiates another may give its root the rest (§7.4). One
// that nothing references only warns. The game runs all the same: a node
// without one fails the check as it becomes ready.
void Checker::check_scene_exports() {
	const Scene &scene = scenes[0];
	const bool main = scene.path == options.project->main_scene();
	const bool any = std::any_of(cls.members.begin(), cls.members.end(), [](const VarDecl &p_member) { return p_member.is_export && p_member.must_assign; });
	if (!any || (!main && classes.root_use(scene.path).empty())) {
		return;
	}
	for (const ViewNode &node : view_of(scene)) {
		const std::string &script = node.node.script.empty() ? node.node.instance_script : node.node.script;
		const ClassDecl *placed = (main || node.path != ".") && extends_script(script, options.path) ? placed_class(script) : nullptr;
		if (!placed) {
			continue;
		}
		for (const VarDecl &member : cls.members) {
			if (member.is_export && member.must_assign && !init_assigns(*placed, member.name) && !stored_value(scene, node.path, member.name).value_or(false)) {
				error_in_scene(TokenRange{ member.name_token, member.name_token }, scene, node.path, scene.path + ": " + (node.path == "." ? std::string("the root") : node.path) + " has no value for \"" + member.name + "\", an export that must be assigned.");
				errors.back().runs = true;
				if (member.declared_type) {
					fix_optional(*member.declared_type);
				}
			}
		}
	}
}

// Whether the node at `p_path` of a scene has a value other than null for
// a member, as the last scene to set one gives it; nullopt if none does.
// The engine sets an instanced or inherited scene's values first, then the
// outer scene's (scene/resources/packed_scene.cpp:263-266, 494; ed1daf0).
std::optional<bool> Checker::stored_value(const Scene &p_scene, const std::string &p_path, const std::string &p_name, int p_depth) {
	const SceneNode *node = p_scene.find_node(p_path);
	for (const auto &[name, value] : node ? node->properties : std::vector<std::pair<std::string, SceneValue>>()) {
		if (name == p_name) {
			return value.type != "Nil";
		}
	}
	const std::optional<Scene> base = p_scene.base.empty() || p_depth > 32 ? std::nullopt : options.project->scene(p_scene.base);
	const std::optional<bool> inherited = base ? stored_value(*base, p_path, p_name, p_depth + 1) : std::nullopt;
	if (inherited) {
		return inherited;
	}
	// The innermost instance on the path.
	const SceneNode *instance = nullptr;
	for (const SceneNode &each : p_scene.nodes) {
		if (!each.instance.empty() && (each.path == p_path || p_path.rfind(each.path + "/", 0) == 0) && (!instance || each.path.size() > instance->path.size())) {
			instance = &each;
		}
	}
	const std::optional<Scene> inner = !instance || p_depth > 32 ? std::nullopt : options.project->scene(instance->instance);
	return inner ? stored_value(*inner, instance->path == p_path ? std::string(".") : p_path.substr(instance->path.size() + 1), p_name, p_depth + 1) : std::nullopt;
}

// Why a value that a scene stores is not written into a member of the type,
// as the entry check refuses it (spec §4.3, §10.1), after `p_at`, the path
// to where it lies; "" when it is. A struct and an enum with payloads decode
// as undecodable() says. With `p_converted`, the engine has converted a
// container to the type first, as where the member holds one
// (scene/resources/packed_scene.cpp:450-482; core/variant/array.cpp:217-280;
// ed1daf0). An element then fits as the container's engine type takes it
// (spec §3.8): an object may be null, and an int may be a whole float, which
// converts without loss. An inner container is not converted.
std::string Checker::unwritable(const Type &p_type, const SceneValue &p_value, bool p_converted, const std::string &p_at, const ReferStored &p_refer) {
	if (p_type.kind == TypeKind::Option && p_value.type != "Nil") {
		return unwritable(p_type.args[0], p_value, p_converted, p_at, p_refer);
	}
	if (p_type.kind == TypeKind::Struct || p_type.kind == TypeKind::PayloadEnum) {
		return undecodable(p_type, p_value, p_at, {}, p_refer);
	}
	if (p_type.kind == TypeKind::Variant) {
		return std::string();
	}
	const std::string at = p_at.empty() ? std::string() : p_at + ": ";
	const std::string mismatch = at + "expected " + p_type.error_text() + ", found " + (p_value.type == "Nil" ? std::string("null") : stored_type(p_value).error_text());
	if (is_typed_container(p_type)) {
		const bool array = p_type.args.size() == 1;
		if (p_value.type != (array ? "Array" : "Dictionary") || (!p_converted && !typed_as(p_value, p_type))) {
			return mismatch;
		}
		const std::string where = p_at.empty() ? p_type.error_text() : p_at;
		for (size_t i = 0; i < p_value.items.size(); i++) {
			const bool key = !array && i % 2 == 0;
			const Type &type = p_type.args[key || array ? 0 : 1];
			const SceneValue &item = p_value.items[i];
			const bool integer = item.type == "int" || (item.type == "float" && item.whole);
			if ((type.kind == TypeKind::Object && item.type == "Nil") || ((type.kind == TypeKind::Int || type.kind == TypeKind::Enum) && integer)) {
				continue;
			}
			const std::string why = unwritable(type, item, false, where + (key ? " (a key)" : "[" + std::to_string(array ? i : i / 2) + "]"), p_refer);
			if (!why.empty()) {
				return why;
			}
		}
		return std::string();
	}
	if (p_type.kind == TypeKind::Enum && p_value.type == "int") {
		const bool closed = p_type.values && !p_type.values->is_engine;
		return closed && !p_type.values->has(p_value.integer) ? at + "expected " + p_type.error_text() + ", found " + std::to_string(p_value.integer) + ", which is none of its values" : std::string();
	}
	// A scene whose root the project does not show, as an imported model's,
	// is checked as instantiate() gives the root.
	const Type stored = stored_type(p_value);
	return assignable(stored, p_type) || (is_typed_scene(p_type) && stored == Type::object("PackedScene")) ? std::string() : mismatch;
}

// Whether a stored container is typed as the engine types the container
// type: by the engine's type of the elements, or of the keys and the
// values, and an object's class and script (spec §3.8, §10.1).
bool Checker::typed_as(const SceneValue &p_value, const Type &p_type) const {
	for (size_t i = 0; i < p_type.args.size(); i++) {
		const Type &arg = p_type.args[i];
		const SceneValue typing = i < p_value.typed.size() ? p_value.typed[i] : SceneValue{ "Nil" };
		const bool object = arg.kind == TypeKind::Object;
		std::string name = arg.builtin_name();
		if (object) {
			name = "Object";
		} else if (arg.kind == TypeKind::Enum) {
			name = "int";
		} else if (arg.kind == TypeKind::Variant) {
			name = "Nil";
		}
		if (typing.type != name || (object && (typing.class_name != arg.engine_class() || (!arg.is_interface && !arg.script.empty() && !extends_script(typing.script, arg.script))))) {
			return false;
		}
	}
	return true;
}

// A value stored for nodes, a NodePath for each, as the engine sets it once
// the scene is built: each the node it leads to from `p_from`, as a value
// of the node's class, or null where there is none. Those of an Array, and
// of a Dictionary the keys or the values where the member's type has nodes
// (scene/resources/packed_scene.cpp:597-640; ed1daf0). Nullopt for one path
// that leads out of the scene, which an element then fits as a null.
std::optional<SceneValue> Checker::with_nodes(const SceneValue &p_value, const Type &p_type, const Scene &p_scene, const std::string &p_from) {
	const auto node_at = [&](const std::string &p_path) -> std::optional<SceneValue> {
		const NodeWalk walk = p_path.empty() ? NodeWalk() : walk_node_path(p_scene, p_from, p_path);
		if (walk.leaves || (!p_path.empty() && p_path[0] == '/')) {
			return std::nullopt;
		}
		if (!walk.node) {
			return SceneValue{ "Nil" };
		}
		const SceneNode &node = walk.node->node;
		return SceneValue{ "Object", node.type, node.script.empty() ? node.instance_script : node.script };
	};
	if (p_value.type == "NodePath") {
		return node_at(p_value.text);
	}
	const Type type = p_type.unwrapped();
	SceneValue made = p_value;
	for (size_t i = 0; i < made.items.size(); i++) {
		const Type *held = is_typed_container(type) && type.args.size() == 2 ? &type.args[i % 2] : nullptr;
		const bool nodes = p_value.type == "Array" || (held && held->kind == TypeKind::Object && engine.inherits(held->engine_class(), "Node"));
		if (nodes && made.items[i].type == "NodePath") {
			made.items[i] = node_at(made.items[i].text).value_or(SceneValue{ "Nil" });
		}
	}
	return made;
}

// Why a value that a scene stores does not decode as the type, as the
// entry check says (spec §3.6, §10.1), after `p_at`, the path to where it
// lies, such as "Combat.Hit.damage"; "" when it decodes.
std::string Checker::undecodable(const Type &p_type, const SceneValue &p_value, const std::string &p_at, const std::vector<int> &p_path, const ReferStored &p_refer) {
	const std::string at = p_at.empty() ? std::string() : p_at + ": ";
	const auto mismatch = [&]() {
		const std::string found = p_value.type == "Nil" ? std::string("null") : stored_type(p_value).error_text();
		return at + "expected " + p_type.error_text() + ", found " + found;
	};
	if (p_type.kind == TypeKind::Option && p_value.type != "Nil") {
		return undecodable(p_type.args[0], p_value, p_at, p_path, p_refer);
	}
	if (p_type.kind == TypeKind::Struct || p_type.kind == TypeKind::PayloadEnum) {
		return p_value.type == "Dictionary" ? undecodable_fields(p_type, p_value, p_at.empty() ? p_type.error_text() : p_at, p_path, p_refer) : mismatch();
	}
	// A container by its elements, as decoding builds a new one of them.
	if (is_typed_container(p_type)) {
		const bool array = p_type.args.size() == 1;
		if (p_value.type != (array ? "Array" : "Dictionary")) {
			return mismatch();
		}
		const std::string where = p_at.empty() ? p_type.error_text() : p_at;
		std::string first_error;
		for (size_t i = 0; i < p_value.items.size(); i++) {
			const bool key = !array && i % 2 == 0;
			std::vector<int> path = p_path;
			path.push_back(int(i));
			const std::string why = undecodable(p_type.args[key || array ? 0 : 1], p_value.items[i], where + (key ? " (a key)" : "[" + std::to_string(array ? i : i / 2) + "]"), path, p_refer);
			if (first_error.empty() && !why.empty()) {
				first_error = why;
			}
		}
		return first_error;
	}
	// An int also from a whole float, and an enum of this language only one
	// of its values (spec §3.7, §10.8).
	const bool integer = p_value.type == "int" || (p_value.type == "float" && p_value.whole);
	if (p_type.kind == TypeKind::Enum && integer) {
		const bool closed = p_type.values && !p_type.values->is_engine;
		return closed && !p_type.values->has(p_value.integer) ? at + "expected " + p_type.error_text() + ", found " + std::to_string(p_value.integer) + ", which is none of its values" : std::string();
	}
	if (p_type.kind == TypeKind::Int && integer) {
		return std::string();
	}
	return assignable(stored_type(p_value), p_type) ? std::string() : mismatch();
}

// The fields of a stored struct, or of the variant that "$variant" names,
// each by its name as a key; a struct's field with a default and a T?
// field may be left out (spec §3.6, §3.7, §10.1).
std::string Checker::undecodable_fields(const Type &p_type, const SceneValue &p_value, const std::string &p_at, const std::vector<int> &p_path, const ReferStored &p_refer) {
	// The index of the key's item, or -1.
	const auto entry = [&](const std::string &p_key) {
		for (size_t i = 0; i + 1 < p_value.items.size(); i += 2) {
			const SceneValue &key = p_value.items[i];
			if ((key.type == "String" || key.type == "StringName") && key.text == p_key) {
				return int(i);
			}
		}
		return -1;
	};
	const auto refer_at = [&](const std::string &p_id, int p_item) {
		if (!p_type.script.empty() && p_item >= 0) {
			std::vector<int> path = p_path;
			path.push_back(p_item);
			p_refer(script_id(p_type.script, p_id), path);
		}
	};
	std::vector<std::pair<std::string, Type>> fields;
	std::vector<bool> defaults;
	std::string at = p_at;
	if (p_type.kind == TypeKind::Struct) {
		const StructDecl *decl = struct_decl(p_type);
		for (size_t f = 0; decl && f < decl->fields.size(); f++) {
			refer_at(decl->name + "." + decl->fields[f].name, entry(decl->fields[f].name));
			fields.emplace_back(decl->fields[f].name, decl->fields[f].type);
			defaults.push_back(bool(decl->fields[f].initializer));
		}
	} else if (p_type.values) {
		const int key = entry("$variant");
		const SceneValue *name = key < 0 ? nullptr : &p_value.items[key + 1];
		const auto &variants = p_type.values->list;
		const auto named = std::find_if(variants.begin(), variants.end(), [&](const auto &p_variant) { return name && (name->type == "String" || name->type == "StringName") && name->text == p_variant.first; });
		if (named == variants.end()) {
			return p_at + ": expected " + p_type.error_text() + ", found a Dictionary whose \"$variant\" names none of its variants";
		}
		const std::string variant_id = p_type.interface_name() + "." + named->first;
		refer_at(variant_id, key + 1);
		at += "." + named->first;
		fields = variant_fields(p_type, named - variants.begin());
		defaults.resize(fields.size(), false);
		for (size_t f = 0; f < fields.size(); f++) {
			refer_at(variant_id + "." + fields[f].first, entry(fields[f].first));
		}
	}
	std::string first_error;
	for (size_t f = 0; f < fields.size(); f++) {
		const int key = entry(fields[f].first);
		const SceneValue *value = key < 0 ? nullptr : &p_value.items[key + 1];
		std::vector<int> path = p_path;
		path.push_back(key + 1);
		const std::string why = value ? undecodable(fields[f].second, *value, at + "." + fields[f].first, path, p_refer) : std::string();
		if (first_error.empty() && !value && !defaults[f] && !fields[f].second.is_optional()) {
			first_error = at + "." + fields[f].first + " is missing";
		} else if (first_error.empty() && !why.empty()) {
			first_error = why;
		}
	}
	return first_error;
}

// The type of a value that a scene stores: an object of the class of its
// script, as a node's (spec §7.1, §11.1), a scene of its root's (§7.4), and
// a typed container of the types of its elements.
Type Checker::stored_type(const SceneValue &p_value) {
	if (p_value.type == "Nil") {
		return Type::of(TypeKind::None);
	}
	const std::optional<Scene> scene = p_value.class_name == "PackedScene" && is_scene_file(p_value.path, options.project) && options.project ? options.project->scene(p_value.path) : std::nullopt;
	if (const SceneNode *root = scene ? scene->find_node(".") : nullptr) {
		return Type::scene(stored_type(SceneValue{ "Object", root->type, root->script.empty() ? root->instance_script : root->script }));
	}
	if (!p_value.typed.empty()) {
		std::vector<Type> args;
		for (const SceneValue &typing : p_value.typed) {
			args.push_back(typing.type == "Nil" ? Type::of(TypeKind::Variant) : stored_type(typing));
		}
		return args.size() == 1 ? Type::array(args[0]) : Type::dictionary(args[0], args[1]);
	}
	if (p_value.type != "Object") {
		return api_type(p_value.type, false);
	}
	if (is_script_path(p_value.script)) {
		const ClassDecl *header = script_header(p_value.script);
		return header ? script_class_type(*header, p_value.script) : Type::object(p_value.class_name);
	}
	const ForeignClass *foreign = p_value.script.empty() ? nullptr : foreign_class(p_value.script);
	return foreign && !foreign->native.empty() ? foreign_class_type(p_value.script, *foreign) : Type::object(p_value.class_name);
}

} // namespace petrichor::compiler::checking
