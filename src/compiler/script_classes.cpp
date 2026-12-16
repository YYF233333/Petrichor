#include "compiler/script_classes.h"

#include "bytecode/module.h"
#include "compiler/checker.h"
#include "compiler/lexer.h"
#include "compiler/parser.h"

#include <algorithm>
#include <iterator>
#include <tuple>
#include <type_traits>

namespace petrichor::compiler {

// The inner class of a file's class that the names after its file in
// `p_path` lead to; the class itself for a file's path.
const ClassDecl *class_at_path(const ClassDecl *p_decl, const std::string &p_path) {
	for (size_t at = p_path.find("::"); p_decl && at != std::string::npos;) {
		const size_t next = p_path.find("::", at + 2);
		p_decl = p_decl->find_class(p_path.substr(at + 2, next == std::string::npos ? next : next - at - 2));
		at = next;
	}
	return p_decl;
}

namespace {

// FNV-1a, as bytecode::hash_source().
struct Hash {
	uint64_t value = 14695981039346656037ull;

	void add(const void *p_data, size_t p_size) {
		const unsigned char *data = static_cast<const unsigned char *>(p_data);
		for (size_t i = 0; i < p_size; i++) {
			value ^= data[i];
			value *= 1099511628211ull;
		}
	}
	template <typename T>
	void add(const T &p_value) {
		add(&p_value, sizeof(p_value));
	}
	void add(const std::string &p_text) {
		add(uint64_t(p_text.size()));
		add(p_text.data(), p_text.size());
	}
};

// The tokens of a function's body, which other scripts do not see: from the
// Indent that opens a body on lines of its own to the Dedent that closes it,
// or the statements on the function's line.
std::optional<TokenRange> body_of(const FuncDecl &p_function, const std::vector<Token> &p_tokens) {
	if (!p_function.has_body || p_function.body.empty()) {
		return std::nullopt;
	}
	TokenRange body = { p_function.body.front()->range.first, p_function.body.back()->range.last };
	if (body.first > 0 && p_tokens[body.first - 1].kind == TokenKind::Indent) {
		int depth = 0;
		for (uint32_t i = --body.first; i < p_tokens.size(); i++) {
			if (p_tokens[i].kind == TokenKind::Indent) {
				depth++;
			} else if (p_tokens[i].kind == TokenKind::Dedent && --depth == 0) {
				body.last = i;
				break;
			}
		}
	}
	return body;
}

// Calls `p_fn` on each function the class declares, its structs' methods
// included.
template <typename Fn>
void for_each_function(const ClassDecl &p_decl, Fn &&p_fn) {
	for (const FuncDecl &fn : p_decl.functions) {
		p_fn(fn);
	}
	for (const StructDecl &decl : p_decl.structs) {
		for (const FuncDecl &method : decl.methods) {
			p_fn(method);
		}
	}
}

void mark_bodies(const ClassDecl &p_decl, std::vector<bool> &r_body) {
	for_each_function(p_decl, [&](const FuncDecl &p_fn) {
		if (const std::optional<TokenRange> body = p_fn.name == "_init" ? std::nullopt : body_of(p_fn, p_decl.source->tokens)) {
			for (uint32_t i = body->first; i <= body->last; i++) {
				r_body[i] = true;
			}
		}
	});
	for (const std::unique_ptr<ClassDecl> &inner : p_decl.classes) {
		mark_bodies(*inner, r_body);
	}
}

// Notes in `r_marked` the declarations of `p_decl` and its inner classes on
// whose lines `p_errors` fall, with `p_key` and the line of the first; a
// class itself by the line of its extends. Errors in function bodies, those
// of inline setters and getters included, mark none.
void mark_errors(const ClassDecl &p_decl, const std::vector<Diagnostic> &p_errors, const std::string &p_key, std::map<const void *, std::pair<std::string, int>> &r_marked) {
	const SourceFile &source = *p_decl.source;
	std::vector<TokenRange> bodies;
	for_each_function(p_decl, [&](const FuncDecl &p_fn) {
		if (const std::optional<TokenRange> body = body_of(p_fn, source.tokens)) {
			bodies.push_back(*body);
		}
	});
	const auto in_body = [&](uint32_t p_offset) {
		return std::any_of(bodies.begin(), bodies.end(), [&](const TokenRange &p_body) {
			return p_offset >= source.begin(p_body) && p_offset < source.end(p_body);
		});
	};
	const auto mark = [&](const void *p_node, const TokenRange &p_range) {
		const uint32_t begin = source.begin(p_range);
		const uint32_t end = source.end(p_range);
		const int first = source.position(begin).line;
		const int last = source.position(end > begin ? end - 1 : begin).line;
		for (const Diagnostic &error : p_errors) {
			const int line = source.position(error.begin).line;
			if (line < first || line > last || in_body(error.begin)) {
				continue;
			}
			const auto [entry, added] = r_marked.emplace(p_node, std::make_pair(p_key, line));
			if (!added) {
				entry->second.second = std::min(entry->second.second, line);
			}
		}
	};
	if (p_decl.extends_token != NO_TOKEN) {
		mark(&p_decl, TokenRange{ p_decl.extends_token, p_decl.extends_token });
	}
	for_each_child(p_decl, [&](const auto &p_child) {
		if constexpr (std::is_same_v<std::decay_t<decltype(p_child)>, ClassDecl>) {
			mark_errors(p_child, p_errors, p_key, r_marked);
		} else {
			mark(&p_child, p_child.range);
		}
	});
}

// A scene as a script check reads it: its nodes, their classes, scripts and
// instances, without what it stores, connects or names.
Scene structure(Scene p_scene) {
	for (SceneNode &node : p_scene.nodes) {
		node.properties.clear();
	}
	p_scene.connections.clear();
	p_scene.named_members.clear();
	p_scene.resources.clear();
	return p_scene;
}

} // namespace

std::vector<std::pair<bool, std::string>> ProjectApi::literal_loads(const std::string &p_path) const {
	std::vector<Diagnostic> ignored;
	const std::shared_ptr<const SourceFile> source = tokenize(script_source(p_path).value_or(std::string()), ignored);
	const std::vector<Token> &tokens = source->tokens;
	std::vector<std::pair<bool, std::string>> found;
	for (size_t i = 0; i + 3 < tokens.size(); i++) {
		if (tokens[i].kind == TokenKind::Identifier && (tokens[i].text == "preload" || tokens[i].text == "load") && tokens[i + 1].kind == TokenKind::ParenOpen && tokens[i + 2].kind == TokenKind::String && tokens[i + 3].kind == TokenKind::ParenClose) {
			found.emplace_back(tokens[i].text == "preload", tokens[i + 2].text);
		}
	}
	return found;
}

// A function at the top level begins a line outside brackets and blocks,
// after `static` and annotations if any, as GDScript parses a class's members
// (modules/gdscript/gdscript_parser.cpp:1128-1167; 6b1d992). A `func`
// elsewhere on a line is a lambda's or an inner class's, or follows a
// semicolon, which is rare enough to leave out.
std::vector<std::string> ProjectApi::declared_functions(const std::string &p_path) const {
	std::vector<Diagnostic> ignored;
	const std::shared_ptr<const SourceFile> source = tokenize(script_source(p_path).value_or(std::string()), ignored);
	const std::vector<Token> &tokens = source->tokens;
	int blocks = 0;
	int brackets = 0;
	bool begins = true; // Whether a member may begin at the next token.
	std::vector<std::string> names;
	for (size_t i = 0; i < tokens.size(); i++) {
		const TokenKind kind = tokens[i].kind;
		if (kind >= TokenKind::Comment) {
			continue;
		}
		if (kind == TokenKind::Newline) {
			begins = true;
		} else if (kind == TokenKind::Indent) {
			blocks++;
		} else if (kind == TokenKind::Dedent) {
			blocks--;
		} else if (kind == TokenKind::At && begins && i + 1 < tokens.size() && tokens[i + 1].kind == TokenKind::Identifier) {
			// An annotation, with its arguments if any.
			i++;
			if (i + 1 < tokens.size() && tokens[i + 1].kind == TokenKind::ParenOpen) {
				int open = 0;
				do {
					i++;
					if (is_opening(tokens[i].kind)) {
						open++;
					} else if (is_closing(tokens[i].kind)) {
						open--;
					}
				} while (open > 0 && i + 1 < tokens.size());
			}
		} else if (kind != TokenKind::Static) {
			if (kind == TokenKind::Func && begins && blocks == 0 && brackets == 0 && i + 1 < tokens.size() && tokens[i + 1].kind == TokenKind::Identifier) {
				names.push_back(tokens[i + 1].text);
			}
			begins = false;
			if (is_opening(kind)) {
				brackets++;
			} else if (is_closing(kind) && brackets > 0) {
				brackets--;
			}
		}
	}
	return names;
}

uint64_t declaration_hash(const std::optional<std::string> &p_source) {
	if (!p_source) {
		return 0;
	}
	std::vector<Diagnostic> errors;
	const ClassDecl decl = parse(*p_source, errors);
	Hash hash;
	if (!errors.empty()) {
		hash.add(uint8_t(1));
		hash.add(*p_source);
		return hash.value;
	}
	const std::vector<Token> &tokens = decl.source->tokens;
	std::vector<bool> body(tokens.size());
	mark_bodies(decl, body);
	for (size_t i = 0; i < tokens.size(); i++) {
		if (!body[i]) {
			hash.add(tokens[i].kind);
			hash.add(tokens[i].text);
			hash.add(tokens[i].int_value);
			hash.add(tokens[i].float_value);
			hash.add(tokens[i].int_overflows);
		}
	}
	return hash.value;
}

void Reads::merge(const Reads &p_other) {
	scripts.insert(p_other.scripts.begin(), p_other.scripts.end());
	sources.insert(p_other.sources.begin(), p_other.sources.end());
	answers.insert(p_other.answers.begin(), p_other.answers.end());
	partial = partial || p_other.partial;
}

template <typename T>
std::shared_ptr<const T> ScriptClasses::asked(const std::string &p_key, const std::function<T(ScriptClasses &)> &p_question, const std::shared_ptr<const T> &p_earlier) {
	auto found = answered.find(p_key);
	if (found == answered.end()) {
		std::vector<std::pair<std::string, Reads>> asking;
		asking.swap(frames);
		std::shared_ptr<const T> given = std::make_shared<const T>(p_question(*this));
		frames.swap(asking);
		found = answered.emplace(p_key, p_earlier && *p_earlier == *given ? p_earlier : std::move(given)).first;
	}
	return std::static_pointer_cast<const T>(found->second);
}

template <typename T>
const T &ScriptClasses::answer(const std::string &p_key, std::function<T(ScriptClasses &)> p_question) {
	const std::shared_ptr<const T> given = asked(p_key, p_question);
	if (!frames.empty() && !frames.back().second.answers.count(p_key)) {
		frames.back().second.answers.emplace(p_key, std::make_shared<const std::function<bool(ScriptClasses &)>>([p_key, given, p_question](ScriptClasses &r_classes) {
			const std::shared_ptr<const T> now = r_classes.asked(p_key, p_question, given);
			return now == given || *now == *given;
		}));
	}
	return *given;
}

template <typename T>
T ScriptClasses::RecordedProject::ask(const std::string &p_key, std::function<T(const ProjectApi &)> p_question) const {
	return classes.answer<T>(p_key, [p_question](ScriptClasses &r_classes) {
		return p_question(*r_classes.sources);
	});
}

std::vector<std::string> ScriptClasses::RecordedProject::scene_paths() const {
	return ask<std::vector<std::string>>("scene paths", [](const ProjectApi &p_project) {
		return p_project.scene_paths();
	});
}

std::optional<Scene> ScriptClasses::RecordedProject::scene(const std::string &p_path) const {
	return classes.scene(p_path);
}

std::string ScriptClasses::RecordedProject::main_scene() const {
	return ask<std::string>("main scene", [](const ProjectApi &p_project) {
		return p_project.main_scene();
	});
}

std::optional<ResourceInfo> ScriptClasses::RecordedProject::resource(const std::string &p_path) const {
	return ask<std::optional<ResourceInfo>>("resource " + p_path, [p_path](const ProjectApi &p_project) {
		return p_project.resource(p_path);
	});
}

std::string ScriptClasses::RecordedProject::uid_path(const std::string &p_uid) const {
	return ask<std::string>("uid " + p_uid, [p_uid](const ProjectApi &p_project) {
		return p_project.uid_path(p_uid);
	});
}

std::vector<std::string> ScriptClasses::RecordedProject::dependencies(const std::string &p_path) const {
	return ask<std::vector<std::string>>("dependencies " + p_path, [p_path](const ProjectApi &p_project) {
		return p_project.dependencies(p_path);
	});
}

std::string ScriptClasses::RecordedProject::global_class_path(const std::string &p_name) const {
	return ask<std::string>("global class " + p_name, [p_name](const ProjectApi &p_project) {
		return p_project.global_class_path(p_name);
	});
}

std::string ScriptClasses::RecordedProject::autoload_path(const std::string &p_name) const {
	return ask<std::string>("autoload " + p_name, [p_name](const ProjectApi &p_project) {
		return p_project.autoload_path(p_name);
	});
}

std::map<std::string, std::string> ScriptClasses::RecordedProject::global_class_paths() const {
	return ask<std::map<std::string, std::string>>("global classes", [](const ProjectApi &p_project) {
		return p_project.global_class_paths();
	});
}

std::vector<std::string> ScriptClasses::RecordedProject::autoload_names() const {
	return ask<std::vector<std::string>>("autoload names", [](const ProjectApi &p_project) {
		return p_project.autoload_names();
	});
}

std::vector<std::string> ScriptClasses::RecordedProject::resource_files() const {
	return ask<std::vector<std::string>>("resource files", [](const ProjectApi &p_project) {
		return p_project.resource_files();
	});
}

std::vector<std::string> ScriptClasses::RecordedProject::input_actions() const {
	return ask<std::vector<std::string>>("input actions", [](const ProjectApi &p_project) {
		return p_project.input_actions();
	});
}

std::vector<std::string> ScriptClasses::RecordedProject::script_paths() const {
	return ask<std::vector<std::string>>("script paths", [](const ProjectApi &p_project) {
		return p_project.script_paths();
	});
}

std::optional<std::string> ScriptClasses::RecordedProject::script_source(const std::string &p_path) const {
	return classes.sources->script_source(p_path);
}

std::vector<std::string> ScriptClasses::RecordedProject::declared_functions(const std::string &p_path) const {
	return ask<std::vector<std::string>>("functions declared in " + p_path, [p_path](const ProjectApi &p_project) {
		return p_project.declared_functions(p_path);
	});
}

std::optional<ForeignClass> ScriptClasses::RecordedProject::foreign_class(const std::string &p_path, bool p_members) const {
	return ask<std::optional<ForeignClass>>(std::string(p_members ? "foreign class with members " : "foreign class ") + p_path, [p_path, p_members](const ProjectApi &p_project) {
		return p_project.foreign_class(p_path, p_members);
	});
}

std::string ScriptClasses::base_path(const ClassDecl &p_decl, const std::string &p_path) {
	if (!p_decl.extends_path) {
		const size_t dot = p_decl.extends.find('.');
		const std::string head = p_decl.extends.substr(0, dot);
		if (dot == std::string::npos && engine.class_exists(head)) {
			return std::string();
		}
		std::string path;
		// An inner class names the inner classes of the classes around it
		// (spec §4.1), nearest first.
		for (std::string scope = p_path; path.empty() && scope.size() > script_file(scope).size();) {
			scope = scope.substr(0, scope.rfind("::"));
			const ClassDecl *decl = header(scope);
			if (decl && decl->find_class(head)) {
				path = scope + "::" + head;
			}
		}
		// The class of its own file, by its class_name, also before the project
		// lists the class.
		const ClassDecl *file = path.empty() ? header(script_file(p_path)) : nullptr;
		if (file && !file->class_name.empty() && file->class_name == head) {
			path = script_file(p_path);
		}
		if (path.empty() && project) {
			path = project->global_class_path(head);
		}
		if (path.empty()) {
			return path;
		}
		// `Other.Inner`.
		for (size_t at = dot; at != std::string::npos;) {
			const size_t next = p_decl.extends.find('.', at + 1);
			path += "::" + p_decl.extends.substr(at + 1, next == std::string::npos ? next : next - at - 1);
			at = next;
		}
		return path;
	}
	std::string path = p_decl.extends;
	if (path.rfind("res://", 0) != 0) {
		path = p_path.substr(0, p_path.find_last_of('/') + 1) + path;
	}
	return simplify_path(path);
}

std::string ScriptClasses::native_base(const ClassDecl &p_decl, const std::string &p_path) {
	const ClassDecl *decl = &p_decl;
	std::string path = p_path;
	std::set<std::string> seen;
	while (seen.insert(path).second) {
		if (!decl->extends_path && engine.class_exists(decl->extends)) {
			return decl->extends;
		}
		path = base_path(*decl, path);
		const ClassDecl *parent = path.empty() ? nullptr : header(path);
		if (!parent) {
			return std::string();
		}
		decl = parent;
	}
	return std::string();
}

std::unique_ptr<ScriptClasses::File> ScriptClasses::parse_file(const std::string &p_file, const std::string &p_key) {
	const std::optional<std::string> source = sources ? sources->script_source(p_file) : std::nullopt;
	if (!source) {
		return nullptr;
	}
	std::vector<Diagnostic> errors;
	ClassDecl decl = parse(*source, errors);
	std::unique_ptr<File> file = std::make_unique<File>();
	if (!errors.empty()) {
		const auto first = std::min_element(errors.begin(), errors.end(), [](const Diagnostic &a, const Diagnostic &b) { return a.begin < b.begin; });
		file->syntax_error_line = decl.source->position(first->begin).line;
	}
	file->decl = std::move(decl);
	if (!p_key.empty()) {
		mark_errors(file->decl, errors, p_key, erring);
	}
	return file;
}

const ClassDecl *ScriptClasses::file_header(const std::string &p_file) {
	const auto local = checking.find(p_file);
	if (local != checking.end()) {
		return local->second.decl;
	}
	const auto found = files.find(p_file);
	if (found != files.end()) {
		return found->second ? &found->second->decl : nullptr;
	}
	std::unique_ptr<File> &file = files[p_file];
	file = parse_file(p_file, p_file);
	return file ? &file->decl : nullptr;
}

void ScriptClasses::read_script(const std::string &p_file) {
	if (frames.empty() || frames.back().first == p_file) {
		return;
	}
	Reads &reads = frames.back().second;
	reads.partial = reads.partial || checking.count(p_file);
	reads.scripts.emplace(p_file, p_file == compiled.first ? compiled.second : script_hash(p_file));
}

const ClassDecl *ScriptClasses::header(const std::string &p_path) {
	const std::string file = script_file(p_path);
	read_script(file);
	return class_at_path(file_header(file), p_path);
}

const ClassDecl *ScriptClasses::declarations(const std::string &p_path, bool p_with_scenes) {
	const std::string file = script_file(p_path);
	read_script(file);
	const auto local = checking.find(file);
	if (local != checking.end()) {
		// Null while its declarations are being checked, as when a script it
		// uses uses it in turn.
		return local->second.declarations ? local->second.declarations(p_path) : class_at_path(local->second.decl, p_path);
	}
	if (!file_header(file)) {
		return nullptr;
	}
	const bool with_scenes = !declarations_only && p_with_scenes;
	std::string key = file;
	std::unique_ptr<File> *slot = &files[key];
	if (((*slot)->checked || (*slot)->failed) && (*slot)->with_scenes != with_scenes) {
		key += with_scenes ? "\nwith scenes" : "\nwithout scenes";
		slot = &files[key];
		if (!*slot && !(*slot = parse_file(file, key))) {
			return nullptr;
		}
	}
	File &entry = **slot;
	if (!entry.checked && !entry.failed) {
		CompileOptions options;
		options.path = file;
		options.project = project;
		options.mode = with_scenes ? CheckMode::ForOthersWithScenes : CheckMode::ForOthers;
		options.inflows = inflows;
		std::vector<Diagnostic> errors;
		const bool recording = !frames.empty();
		if (recording) {
			frames.emplace_back(file, Reads());
		}
		check(entry.decl, engine, options, errors, *this);
		checking.erase(file);
		if (recording) {
			entry.reads = std::move(frames.back().second);
			frames.pop_back();
			for (const auto &[read, hash] : entry.reads.scripts) {
				readers[read].insert(key);
			}
			if (entry.reads.partial) {
				partial.push_back(key);
			}
		}
		entry.with_scenes = with_scenes;
		entry.failed = !entry.decl.declared;
		entry.checked = !entry.failed;
		// The inference of a migration takes them as the loop of fixes after
		// it leaves them (spec §13.4).
		if (inflows) {
			errors.erase(std::remove_if(errors.begin(), errors.end(), [](const Diagnostic &p_error) { return std::any_of(p_error.fixes.begin(), p_error.fixes.end(), [](const Fix &p_fix) { return p_fix.assumed(); }); }), errors.end());
		}
		mark_errors(entry.decl, errors, key, erring);
	}
	if (!frames.empty() && frames.back().first != file) {
		frames.back().second.merge(entry.reads);
	}
	const ClassDecl *decl = entry.failed ? nullptr : class_at_path(&entry.decl, p_path);
	return decl && decl->declared ? decl : nullptr;
}

std::optional<std::pair<std::string, int>> ScriptClasses::errors_in(const void *p_decl) const {
	const auto found = erring.find(p_decl);
	if (found == erring.end()) {
		return std::nullopt;
	}
	const std::string &key = found->second.first;
	return std::make_pair(key.substr(0, key.find('\n')), found->second.second);
}

std::optional<int> ScriptClasses::first_error(const std::string &p_path) const {
	const std::string file = script_file(p_path);
	std::optional<int> first;
	for (const auto &[decl, mark] : erring) {
		if (mark.first.substr(0, mark.first.find('\n')) == file) {
			first = first ? std::min(*first, mark.second) : mark.second;
		}
	}
	return first;
}

std::optional<std::pair<std::string, int>> ScriptClasses::syntax_error(const std::string &p_path) {
	std::set<std::string> seen;
	for (std::string path = p_path; !path.empty() && seen.insert(path).second;) {
		const std::string file = script_file(path);
		const auto found = files.find(file);
		if (found != files.end() && found->second && found->second->syntax_error_line) {
			return std::make_pair(file, found->second->syntax_error_line);
		}
		const ClassDecl *decl = header(path);
		path = decl ? base_path(*decl, path) : std::string();
	}
	return std::nullopt;
}

void ScriptClasses::enter(const std::string &p_file, ClassDecl &r_decl, std::function<const ClassDecl *(const std::string &)> p_declarations) {
	checking[p_file] = { &r_decl, std::move(p_declarations) };
}

void ScriptClasses::leave(const std::string &p_file) {
	// The file being compiled stays as checked, for what is done with it next;
	// declarations() keeps a file read for its declarations with the others.
	checking[p_file].declarations = nullptr;
}

uint64_t ScriptClasses::script_hash(const std::string &p_file) {
	const auto found = hashes.find(p_file);
	if (found != hashes.end()) {
		return found->second.first;
	}
	const std::optional<std::string> source = sources ? sources->script_source(p_file) : std::nullopt;
	return (hashes[p_file] = { declaration_hash(source), source ? bytecode::hash_source(*source) : 0 }).first;
}

uint64_t ScriptClasses::source_hash(const std::string &p_file) {
	script_hash(p_file);
	return hashes[p_file].second;
}

std::string file_at(const std::string &p_path, const std::string &p_from, const ProjectApi &p_project) {
	const std::string path = resolved_path(p_path, p_from);
	return path.rfind("uid://", 0) == 0 ? p_project.uid_path(path) : path;
}

namespace {

bool ends_with(const std::string &p_text, const std::string &p_end) {
	return p_text.size() > p_end.size() && p_text.compare(p_text.size() - p_end.size(), p_end.size(), p_end) == 0;
}

bool is_script_file(const std::string &p_file) {
	return ends_with(p_file, ".pet") || ends_with(p_file, ".gd") || ends_with(p_file, ".cs");
}

// Whether each token of a GDScript file is a name that GDScript looks up, as
// it does a global class's (modules/gdscript/gdscript_analyzer.cpp:3962-3987;
// 6b1d992). These are not: a member after "."; an annotation after "@"; a node
// path after "$", or after a "%" where an operand begins, which GDScript
// takes as a node's name and looks up nothing for
// (modules/gdscript/gdscript_parser.cpp:3568-3580, 4288, 4350;
// gdscript_analyzer.cpp:3938-3960); a name that "var", "const", "func",
// "signal", "class", "class_name", "enum" or "for" declares, a parameter and
// an enum's member; a key of a dictionary written as `{key = value}`
// (gdscript_parser.cpp:3289-3320; gdscript_analyzer.cpp:3913-3917). A name
// that a declaration of the file hides still counts.
std::vector<bool> looked_up_names(const std::vector<Token> &p_tokens) {
	enum class Bracket {
		Other,
		Parameters,
		Enum,
		Dictionary,
	};
	const auto trivia = [](TokenKind p_kind) {
		return p_kind == TokenKind::Indent || p_kind == TokenKind::Dedent || p_kind == TokenKind::EndOfFile || p_kind >= TokenKind::Comment;
	};
	std::vector<bool> names(p_tokens.size());
	std::vector<Bracket> open;
	Bracket opens = Bracket::Other; // By the next "(" or "{".
	TokenKind last = TokenKind::Newline; // Skipping indents and trivia.
	TokenKind last_inside = TokenKind::Newline; // Skipping line breaks too.
	bool operand = false; // Whether an operator after `last` is binary.
	for (size_t i = 0; i < p_tokens.size(); i++) {
		const TokenKind kind = p_tokens[i].kind;
		if (trivia(kind)) {
			continue;
		}
		if (kind == TokenKind::Newline) {
			last = kind;
			operand = false;
			opens = Bracket::Other;
			continue;
		}
		if (kind == TokenKind::Dollar || (kind == TokenKind::Percent && !operand)) {
			bool complete = false;
			i = node_path_end(p_tokens, i, complete) - 1;
			last = last_inside = p_tokens[i].kind;
			operand = true;
			opens = Bracket::Other;
			continue;
		}
		if (kind == TokenKind::Identifier) {
			const Bracket inside = open.empty() ? Bracket::Other : open.back();
			const bool listed = last_inside == TokenKind::ParenOpen || last_inside == TokenKind::BraceOpen || last_inside == TokenKind::Comma || (inside == Bracket::Parameters && last_inside == TokenKind::Ellipsis);
			size_t next = i + 1;
			while (next < p_tokens.size() && (trivia(p_tokens[next].kind) || p_tokens[next].kind == TokenKind::Newline)) {
				next++;
			}
			const bool key = inside == Bracket::Dictionary && next < p_tokens.size() && p_tokens[next].kind == TokenKind::Equal;
			const bool declared = last == TokenKind::Var || last == TokenKind::Const || last == TokenKind::Func || last == TokenKind::Signal || last == TokenKind::Class || last == TokenKind::ClassName || last == TokenKind::Enum || last == TokenKind::For || (listed && (inside == Bracket::Parameters || inside == Bracket::Enum || key));
			names[i] = !declared && last != TokenKind::Period && last != TokenKind::At;
		}
		const Bracket pending = opens;
		opens = Bracket::Other;
		if (kind == TokenKind::Func || kind == TokenKind::Signal) {
			opens = Bracket::Parameters;
		} else if (kind == TokenKind::Enum) {
			opens = Bracket::Enum;
		} else if (kind == TokenKind::Identifier && (last == TokenKind::Func || last == TokenKind::Signal || last == TokenKind::Enum)) {
			opens = pending; // After the name that it declares.
		} else if (kind == TokenKind::ParenOpen) {
			open.push_back(pending == Bracket::Parameters ? Bracket::Parameters : Bracket::Other);
		} else if (kind == TokenKind::BraceOpen) {
			open.push_back(pending == Bracket::Enum ? Bracket::Enum : Bracket::Dictionary);
		} else if (kind == TokenKind::BracketOpen) {
			open.push_back(Bracket::Other);
		} else if (is_closing(kind) && !open.empty()) {
			open.pop_back();
		}
		last = last_inside = kind;
		operand = ends_operand(kind);
	}
	return names;
}

// preload() of one literal String, as the checker takes it, but one that
// stands for a global name; "" for another.
const std::string *preload_written(const Expr &p_expr) {
	const bool literal = p_expr.kind == ExprKind::Call && !p_expr.base && p_expr.text == "preload" && p_expr.target != Target::ScriptOfClass && p_expr.args.size() == 1 && p_expr.args[0]->kind == ExprKind::StringLiteral && p_expr.args[0]->op == TokenKind::String;
	return literal ? &p_expr.args[0]->text : nullptr;
}

// The names that a function's code declares: its parameters, locals, loop
// variables and match bindings, also those of its lambdas.
std::set<std::string> local_names(const FuncDecl &p_function) {
	std::set<std::string> names;
	for (const ParamDecl &param : p_function.params) {
		names.insert(param.name);
	}
	for_each_in<Stmt>(p_function, [&](const Stmt &p_stmt) {
		if (p_stmt.kind == StmtKind::Var || p_stmt.kind == StmtKind::Const || p_stmt.kind == StmtKind::For) {
			names.insert(p_stmt.name);
		}
	});
	for_each_in<Pattern>(p_function, [&](const Pattern &p_pattern) {
		if (p_pattern.kind == PatternKind::Bind) {
			names.insert(p_pattern.name);
		}
	});
	return names;
}

// Whether the class declares a member of the name that is no class and no
// constant, which hides a class of that name elsewhere (spec §4.1).
bool declares_value(const ClassDecl &p_class, const std::string &p_name) {
	const auto named = [&](const auto &p_decls) {
		return std::any_of(p_decls.begin(), p_decls.end(), [&](const auto &p_decl) { return p_decl.name == p_name; });
	};
	const bool enum_value = std::any_of(p_class.enums.begin(), p_class.enums.end(), [&](const EnumDecl &p_enum) { return p_enum.name.empty() && named(p_enum.values); });
	return named(p_class.members) || named(p_class.static_vars) || named(p_class.functions) || named(p_class.signals) || named(p_class.enums) || named(p_class.structs) || named(p_class.interfaces) || enum_value;
}

// Code of this language that a class's static initialization runs as the
// class loads (spec §7.6), walked by its text: a file's static
// initialization, the static functions that it calls by a class's name or by
// a bare name, and what new() of a class of this language runs, each once.
// The static initialization of a class of this language that the code names
// in another file runs too, as the name loads its script. Lambdas run later.
// A check walks the code of its file from the declarations it holds, and asks
// static_loads() for each unit of another file, whose answer it records.
class StaticWalk {
	// Where code is: its file, and the path of its class.
	struct Scope {
		std::string file;
		std::string path;
	};
	// A class that a name names, of this language by its path, or the script
	// of one of another language; a constant's preload is either.
	struct Named {
		std::string path;
		bool foreign = false;
		bool constant = false;
	};

	ScriptClasses &classes;
	const ProjectApi &project;
	std::string origin; // The file whose declarations are `origin_decl`; empty in a question.
	const ClassDecl *origin_decl;
	std::set<std::string> walked;

	const ClassDecl *decl_at(const std::string &p_path) {
		return origin_decl && script_file(p_path) == origin ? class_at_path(origin_decl, p_path) : classes.header(p_path);
	}

	// The base of the class at `p_path` when it is of this language.
	std::string base_of(const ClassDecl &p_decl, const std::string &p_path) {
		const std::string base = classes.base_path(p_decl, p_path);
		return is_script_path(base) ? base : std::string();
	}

	Named named(const Scope &p_scope, const std::string &p_name) {
		// The class and those around it, each with the classes it extends,
		// nearest first (spec §4.1).
		for (std::string around = p_scope.path;;) {
			std::set<std::string> seen;
			for (std::string path = around; !path.empty() && seen.insert(path).second;) {
				const ClassDecl *decl = decl_at(path);
				if (!decl) {
					break;
				}
				if (decl->find_class(p_name)) {
					return { path + "::" + p_name };
				}
				if (const ConstDecl *constant = find_named(decl->constants, p_name)) {
					const std::string *preloaded = constant->initializer ? preload_written(*constant->initializer) : nullptr;
					const std::string file = preloaded ? file_at(*preloaded, script_file(path), project) : std::string();
					return { file, !file.empty() && !is_script_path(file), true };
				}
				if (declares_value(*decl, p_name)) {
					return {};
				}
				path = base_of(*decl, path);
			}
			const size_t outer = around.rfind("::");
			if (outer == std::string::npos) {
				break;
			}
			around = around.substr(0, outer);
		}
		const ClassDecl *file = decl_at(p_scope.file);
		if (file && file->class_name == p_name) {
			return { p_scope.file };
		}
		const std::string global = project.global_class_path(p_name);
		return { global, !global.empty() && !is_script_path(global) };
	}

	// The class of this language that an expression names, by its path; ""
	// for none.
	std::string class_of(const Scope &p_scope, const Expr &p_expr, const std::set<std::string> &p_locals) {
		if (p_expr.kind == ExprKind::Name) {
			if (p_expr.target == Target::Local || p_locals.count(p_expr.text)) {
				return std::string();
			}
			const Named class_named = named(p_scope, p_expr.text);
			return class_named.foreign ? std::string() : class_named.path;
		}
		if (p_expr.kind == ExprKind::Member && p_expr.base) {
			std::set<std::string> seen;
			for (std::string path = class_of(p_scope, *p_expr.base, p_locals); !path.empty() && seen.insert(path).second;) {
				const ClassDecl *decl = decl_at(path);
				if (!decl) {
					break;
				}
				if (decl->find_class(p_expr.text)) {
					return path + "::" + p_expr.text;
				}
				path = base_of(*decl, path);
			}
			return std::string();
		}
		const std::string *preloaded = preload_written(p_expr);
		const std::string file = preloaded ? file_at(*preloaded, p_scope.file, project) : std::string();
		return is_script_path(file) ? file : std::string();
	}

	// The unit of the function `p_name` of the class at `p_path` or of the
	// nearest class it extends that declares one, when it is static.
	std::string static_function(const std::string &p_path, const std::string &p_name, bool &r_declared) {
		std::set<std::string> seen;
		for (std::string path = p_path; !path.empty() && seen.insert(path).second;) {
			const ClassDecl *decl = decl_at(path);
			if (!decl) {
				break;
			}
			if (const FuncDecl *function = find_named(decl->functions, p_name)) {
				r_declared = true;
				return function->is_static ? path + "#" + p_name : std::string();
			}
			path = base_of(*decl, path);
		}
		return std::string();
	}

	void evaluated(const Scope &p_scope, const std::string &p_file, const std::string &p_name, const TokenRange &p_range, bool p_container, const std::optional<TokenRange> &p_at) {
		const ClassDecl *file = decl_at(p_scope.file);
		const std::string where = file && file->source ? p_scope.file + ":" + std::to_string(file->source->line(p_range.first)) : p_scope.file;
		found({ p_file, p_name, where, p_container }, p_range, p_at);
	}

	void expression(const Scope &p_scope, const Expr &p_expr, const std::set<std::string> &p_locals, const std::optional<TokenRange> &p_at) {
		const TokenRange &here = p_at ? *p_at : p_expr.range;
		// What the checker made of a global name of a class of another language
		// whose member is used (Checker::script_base()).
		if (p_expr.kind == ExprKind::Call && p_expr.target == Target::ScriptOfClass && p_expr.args.size() == 1) {
			const ClassDecl *file = decl_at(p_scope.file);
			const std::string name = file && file->source && p_expr.range.first < file->source->tokens.size() ? file->source->tokens[p_expr.range.first].text : p_expr.args[0]->text;
			evaluated(p_scope, script_file(p_expr.args[0]->text), name, p_expr.range, false, p_at);
			return;
		}
		if (p_expr.kind == ExprKind::Name) {
			if (p_expr.target == Target::Local || p_locals.count(p_expr.text)) {
				return;
			}
			const Named class_named = named(p_scope, p_expr.text);
			if (class_named.constant) {
				return; // Loaded with the class (load_edges()).
			}
			if (class_named.foreign) {
				evaluated(p_scope, class_named.path, p_expr.text, p_expr.range, false, p_at);
			} else if (!class_named.path.empty() && script_file(class_named.path) != p_scope.file) {
				follow(script_file(class_named.path), here);
			}
			return;
		}
		if (p_expr.kind != ExprKind::Call) {
			return;
		}
		std::string unit;
		if (!p_expr.base) {
			// A bare name finds a function of the class, of a class it extends or
			// of a class around it (spec §4.1).
			bool declared = false;
			for (std::string around = p_scope.path; unit.empty() && !declared;) {
				unit = static_function(around, p_expr.text, declared);
				const size_t outer = around.rfind("::");
				if (outer == std::string::npos) {
					break;
				}
				around = around.substr(0, outer);
			}
		} else if (const std::string named_class = class_of(p_scope, *p_expr.base, p_locals); !named_class.empty()) {
			bool declared = false;
			unit = p_expr.text == "new" ? named_class + "#new" : static_function(named_class, p_expr.text, declared);
		}
		if (!unit.empty()) {
			follow(unit, here);
		}
	}

	// A container that the code builds of a class of a script (spec §7.6), not
	// of an enum.
	void container(const Scope &p_scope, const TypeRef &p_type, const std::optional<TokenRange> &p_at) {
		if (p_type.name != "Array" && p_type.name != "Dictionary") {
			return;
		}
		for (const TypeRef &item : p_type.args) {
			const size_t dot = item.name.find('.');
			const Named class_named = named(p_scope, item.name.substr(0, dot));
			const std::string file = script_file(class_named.path);
			const bool of_class = dot == std::string::npos || (!class_named.foreign && is_script_path(class_named.path) && !classes.inner_class_named(class_named.path, item.name.substr(dot + 1)).empty());
			if (is_script_file(file) && of_class) {
				evaluated(p_scope, file, item.name, item.range, true, p_at);
			}
		}
	}

	template <typename Node>
	void code(const Scope &p_scope, const Node &p_node, const std::set<std::string> &p_locals, const std::optional<TokenRange> &p_at) {
		if constexpr (std::is_same_v<Node, Expr>) {
			if (p_node.kind == ExprKind::Lambda) {
				return;
			}
			expression(p_scope, p_node, p_locals, p_at);
		} else if constexpr (std::is_same_v<Node, TypeRef>) {
			container(p_scope, p_node, p_at);
		}
		for_each_child(p_node, [&](const auto &p_child) { code(p_scope, p_child, p_locals, p_at); });
	}

	void walk(const std::string &p_unit, const std::optional<TokenRange> &p_at) {
		const size_t mark = p_unit.find('#');
		if (mark == std::string::npos) {
			const auto initialize = [&](const auto &p_self, const ClassDecl &p_class, const std::string &p_path) -> void {
				// Its base's file loads first, unless it is the file a check
				// holds, whose base is an edge of its own (load_edges()).
				const std::string base = base_of(p_class, p_path);
				if (!base.empty() && script_file(base) != p_unit && p_unit != origin) {
					follow(script_file(base), p_at);
				}
				const Scope scope{ p_unit, p_path };
				for (const VarDecl &variable : p_class.static_vars) {
					code(scope, variable, {}, p_at);
				}
				for (const FuncDecl &function : p_class.functions) {
					if (function.name == "_static_init") {
						code(scope, function, local_names(function), p_at);
					}
				}
				for (const std::unique_ptr<ClassDecl> &inner : p_class.classes) {
					p_self(p_self, *inner, p_path + "::" + inner->name);
				}
			};
			if (const ClassDecl *file = decl_at(p_unit)) {
				initialize(initialize, *file, p_unit);
			}
			return;
		}
		const std::string path = p_unit.substr(0, mark);
		const std::string name = p_unit.substr(mark + 1);
		if (name != "new") {
			const ClassDecl *decl = decl_at(path);
			const FuncDecl *function = decl ? find_named(decl->functions, name) : nullptr;
			if (function) {
				code(Scope{ script_file(path), path }, *function, local_names(*function), p_at);
			}
			return;
		}
		// The members' initializers and _init(), of the class and of each it
		// extends.
		std::set<std::string> seen;
		for (std::string at = path; !at.empty() && seen.insert(at).second;) {
			const ClassDecl *decl = decl_at(at);
			if (!decl) {
				break;
			}
			const Scope scope{ script_file(at), at };
			for (const VarDecl &member : decl->members) {
				code(scope, member, {}, p_at);
			}
			if (const FuncDecl *init = find_named(decl->functions, std::string("_init"))) {
				code(scope, *init, local_names(*init), p_at);
			}
			at = base_of(*decl, at);
		}
	}

public:
	StaticWalk(ScriptClasses &r_classes, const std::string &p_origin, const ClassDecl *p_origin_decl) :
			classes(r_classes), project(*r_classes.get_project()), origin(p_origin), origin_decl(p_origin_decl) {}

	// What the code evaluates of another file, where, and where the walk
	// entered it from the origin's static initialization, unless it started
	// there.
	std::function<void(const StaticLoad &, const TokenRange &, const std::optional<TokenRange> &)> found;
	// A unit of another file than the origin's, which a check asks
	// static_loads() for; null to walk it.
	std::function<void(const std::string &, const std::optional<TokenRange> &)> elsewhere;

	void follow(const std::string &p_unit, const std::optional<TokenRange> &p_at) {
		if (!walked.insert(p_unit).second) {
			return;
		}
		if (elsewhere && script_file(p_unit.substr(0, p_unit.find('#'))) != origin) {
			elsewhere(p_unit, p_at);
			return;
		}
		walk(p_unit, p_at);
	}
};

} // namespace

std::vector<LoadEdge> ScriptClasses::load_edges(const ClassDecl &p_file, const std::string &p_path) {
	const std::string file = script_file(p_path);
	const std::set<std::string> read = names_read(p_file);
	std::map<std::string, const ConstDecl *> constants; // Those of inner classes too, the outer first.
	std::set<std::string> classes;
	if (!p_file.class_name.empty()) {
		classes.insert(p_file.class_name);
	}
	std::vector<const ClassDecl *> all;
	const auto collect = [&](const auto &p_self, const ClassDecl &p_class) -> void {
		all.push_back(&p_class);
		for (const ConstDecl &constant : p_class.constants) {
			constants.emplace(constant.name, &constant);
		}
		for (const std::unique_ptr<ClassDecl> &inner : p_class.classes) {
			classes.insert(inner->name);
			p_self(p_self, *inner);
		}
	};
	collect(collect, p_file);
	// The file of the class a type or a value names by its first name.
	const auto named_file = [&](const std::string &p_name) -> std::string {
		const std::string head = p_name.substr(0, p_name.find('.'));
		if (head.empty()) {
			return std::string();
		}
		const auto constant = constants.find(head);
		const std::string *preloaded = constant != constants.end() && constant->second->initializer ? preload_written(*constant->second->initializer) : nullptr;
		if (preloaded) {
			return file_at(*preloaded, p_path, *project);
		}
		return classes.count(head) ? file : script_file(project->global_class_path(head));
	};
	// The file of the preload that a constant holds: its own, or that of a
	// constant or an inner class of another file that it copies, as
	// `const P = Board.Piece` does.
	const auto held = [&](const Expr &p_value) -> std::string {
		if (const std::string *preloaded = preload_written(p_value)) {
			return file_at(*preloaded, p_path, *project);
		}
		if (p_value.kind != ExprKind::Member || !p_value.base || p_value.base->kind != ExprKind::Name) {
			return std::string();
		}
		const std::string from = named_file(p_value.base->text);
		const std::optional<std::string> source = from.empty() || from == file || !is_script_path(from) ? std::nullopt : project->script_source(from);
		if (!source) {
			return std::string();
		}
		std::vector<Diagnostic> ignored;
		const ClassDecl other = parse(*source, ignored);
		for (const ConstDecl &constant : other.constants) {
			const std::string *preloaded = constant.name == p_value.text && constant.initializer ? preload_written(*constant.initializer) : nullptr;
			if (preloaded) {
				return file_at(*preloaded, from, *project);
			}
		}
		return other.find_class(p_value.text) ? from : std::string();
	};
	std::vector<LoadEdge> edges;
	std::set<const Expr *> held_by_constants;
	for (const ClassDecl *cls : all) {
		for (const ConstDecl &constant : cls->constants) {
			if (!constant.initializer) {
				continue;
			}
			held_by_constants.insert(constant.initializer.get());
			const std::string target = held(*constant.initializer);
			if (!target.empty() && !type_only(constant, read, is_script_file(target))) {
				edges.push_back({ target, constant.initializer->range, false });
				edges.back().constant = true;
			}
		}
	}
	// What runs as the class loads: the static variables' initializers and
	// _static_init().
	std::set<const Expr *> static_code;
	for (const ClassDecl *cls : all) {
		const auto add = [&](const Expr &p_expr) { static_code.insert(&p_expr); };
		for (const VarDecl &variable : cls->static_vars) {
			for_each_in<Expr>(variable, add);
		}
		for (const FuncDecl &function : cls->functions) {
			if (function.name == "_static_init") {
				for_each_in<Expr>(function, add);
			}
		}
	}
	for_each_in<Expr>(p_file, [&](const Expr &p_expr) {
		const std::string *preloaded = held_by_constants.count(&p_expr) ? nullptr : preload_written(p_expr);
		if (preloaded) {
			edges.push_back({ file_at(*preloaded, p_path, *project), p_expr.range, false, !static_code.count(&p_expr) });
		}
	});
	// The containers that a constant builds, but of the file's own classes,
	// whose scripts the loading file gives them, of a class (spec §7.6).
	for (const ClassDecl *cls : all) {
		for (const ConstDecl &constant : cls->constants) {
			for_each_in<TypeRef>(constant, [&](const TypeRef &p_type) {
				if (p_type.name != "Array" && p_type.name != "Dictionary") {
					return;
				}
				for (const TypeRef &item : p_type.args) {
					const std::string target = named_file(item.name);
					const size_t dot = item.name.find('.');
					const bool of_class = dot == std::string::npos || (is_script_path(target) && !inner_class_named(target, item.name.substr(dot + 1)).empty());
					if (is_script_file(target) && target != file && of_class) {
						edges.push_back({ target, item.range, true });
						edges.back().constant = true;
					}
				}
			});
		}
	}
	// What the static initialization evaluates and builds of other files:
	// classes of other languages, and containers, but of the file's classes.
	std::set<std::tuple<std::string, uint32_t, uint32_t, bool>> added;
	const auto add = [&](const StaticLoad &p_load, const TokenRange &p_range, const std::optional<TokenRange> &p_at, const std::string &p_through) {
		const TokenRange at = p_at ? *p_at : p_range;
		if (p_load.file != file && added.emplace(p_load.file, at.first, at.last, p_load.container).second) {
			edges.push_back({ p_load.file, at, p_load.container, false, p_load.name, p_through });
		}
	};
	StaticWalk walk(*this, file, &p_file);
	walk.found = [&](const StaticLoad &p_load, const TokenRange &p_range, const std::optional<TokenRange> &p_at) {
		add(p_load, p_range, p_at, p_at ? p_load.where : std::string());
	};
	walk.elsewhere = [&](const std::string &p_unit, const std::optional<TokenRange> &p_at) {
		for (const StaticLoad &load : static_loads(p_unit)) {
			add(load, p_at ? *p_at : TokenRange{}, p_at, load.where);
		}
	};
	walk.follow(file, std::nullopt);
	return edges;
}

std::string ScriptClasses::inner_class_named(const std::string &p_path, const std::string &p_names) {
	std::string path = p_path;
	for (size_t at = 0; at < p_names.size();) {
		const size_t dot = p_names.find('.', at);
		const std::string name = p_names.substr(at, dot == std::string::npos ? std::string::npos : dot - at);
		at = dot == std::string::npos ? p_names.size() : dot + 1;
		std::string found;
		std::set<std::string> seen;
		for (std::string scope = path; found.empty() && is_script_path(scope) && seen.insert(scope).second;) {
			const ClassDecl *decl = header(scope);
			if (!decl) {
				break;
			}
			if (decl->find_class(name)) {
				found = scope + "::" + name;
			} else {
				scope = base_path(*decl, scope);
			}
		}
		if (found.empty()) {
			return std::string();
		}
		path = found;
	}
	return path;
}

const std::vector<StaticLoad> &ScriptClasses::static_loads(const std::string &p_unit) {
	return answer<std::vector<StaticLoad>>("static loads of " + p_unit, [p_unit](ScriptClasses &r_classes) {
		std::vector<StaticLoad> loads;
		StaticWalk walk(r_classes, std::string(), nullptr);
		walk.found = [&](const StaticLoad &p_load, const TokenRange &, const std::optional<TokenRange> &) {
			if (std::none_of(loads.begin(), loads.end(), [&](const StaticLoad &p_other) { return p_other.file == p_load.file && p_other.container == p_load.container; })) {
				loads.push_back(p_load);
			}
		};
		walk.follow(p_unit, std::nullopt);
		return loads;
	});
}

std::vector<std::string> ScriptClasses::loaded_files(const std::string &p_file) {
	return answer<std::vector<std::string>>("files loaded with " + p_file, [p_file](ScriptClasses &r_classes) {
		const ProjectApi &project = *r_classes.sources;
		std::vector<std::string> files;
		if (is_script_path(p_file)) {
			std::vector<Diagnostic> ignored;
			for (const LoadEdge &edge : r_classes.load_edges(parse(project.script_source(p_file).value_or(std::string()), ignored), p_file)) {
				files.push_back(edge.file);
			}
			return files;
		}
		for (const auto &[preload, path] : project.literal_loads(p_file)) {
			if (preload) {
				files.push_back(file_at(path, p_file, project));
			}
		}
		std::vector<Diagnostic> ignored;
		const std::shared_ptr<const SourceFile> source = tokenize(project.script_source(p_file).value_or(std::string()), ignored);
		const std::vector<Token> &tokens = source->tokens;
		// Asked once for every file.
		const std::map<std::string, std::string> globals = r_classes.get_project()->global_class_paths();
		const std::vector<std::string> autoloads = r_classes.get_project()->autoload_names();
		const std::vector<bool> names = looked_up_names(tokens);
		for (size_t i = 0; i < tokens.size(); i++) {
			if (!names[i]) {
				continue;
			}
			const auto global = globals.find(tokens[i].text);
			std::string named = global != globals.end() && is_script_file(global->second) ? global->second : std::string();
			if (named.empty() && std::find(autoloads.begin(), autoloads.end(), tokens[i].text) != autoloads.end()) {
				const std::string script = r_classes.get_project()->autoload_path(tokens[i].text);
				named = ends_with(script, ".gd") ? script : std::string();
			}
			if (!named.empty() && named != p_file && std::find(files.begin(), files.end(), named) == files.end()) {
				files.push_back(named);
			}
		}
		return files;
	});
}

std::vector<std::string> ScriptClasses::loaded_with(const std::string &p_file) {
	if (!is_script_file(p_file)) {
		return project->dependencies(p_file);
	}
	std::vector<std::string> files;
	if (is_script_path(p_file)) {
		if (const ClassDecl *decl = header(p_file)) {
			files.push_back(script_file(base_path(*decl, p_file)));
		}
	} else if (const std::optional<ForeignClass> foreign = project->foreign_class(p_file, false)) {
		files.push_back(foreign->base);
	}
	const std::vector<std::string> loaded = loaded_files(p_file);
	files.insert(files.end(), loaded.begin(), loaded.end());
	return files;
}

std::vector<std::string> ScriptClasses::loaded_by_loader(const std::string &p_file) {
	std::vector<std::string> files;
	const std::optional<std::string> source = project->script_source(p_file);
	if (!source) {
		return files;
	}
	std::vector<Diagnostic> ignored;
	const ClassDecl decl = parse(*source, ignored);
	const std::string base = script_file(base_path(decl, p_file));
	if (is_script_file(base)) {
		files.push_back(base);
	}
	for (const LoadEdge &edge : load_edges(decl, p_file)) {
		if (edge.constant && std::find(files.begin(), files.end(), edge.file) == files.end()) {
			files.push_back(edge.file);
		}
	}
	return files;
}

std::map<std::string, std::vector<std::string>> ScriptClasses::engine_loads() {
	std::map<std::string, std::vector<std::string>> loads;
	for (const std::string &path : project->script_paths()) {
		loads[path] = is_script_path(path) ? loaded_by_loader(path) : loaded_with(path);
	}
	// Every scene and resource of the engine's formats, whatever scripts it
	// holds; scene_paths() leaves out those that no check reads.
	for (const std::string &path : project->resource_files()) {
		if (ends_with(path, ".tscn") || ends_with(path, ".scn") || ends_with(path, ".tres") || ends_with(path, ".res")) {
			loads[path] = loaded_with(path);
		}
	}
	std::set<std::string> reaching;
	for (bool added = true; added;) {
		added = false;
		for (const auto &[path, files] : loads) {
			if (!reaching.count(path) && std::any_of(files.begin(), files.end(), [&](const std::string &p_file) { return is_script_path(p_file) || reaching.count(p_file); })) {
				reaching.insert(path);
				added = true;
			}
		}
	}
	std::map<std::string, std::vector<std::string>> found;
	for (const std::string &path : reaching) {
		std::vector<std::string> &files = found[path];
		for (const std::string &file : loads[path]) {
			if ((is_script_path(file) || reaching.count(file)) && std::find(files.begin(), files.end(), file) == files.end()) {
				files.push_back(file);
			}
		}
	}
	return found;
}

const std::optional<Scene> &ScriptClasses::scene(const std::string &p_path) {
	return answer<std::optional<Scene>>("scene " + p_path, [p_path](ScriptClasses &r_classes) {
		return r_classes.sources->scene(p_path);
	});
}

std::optional<Scene> ScriptClasses::scene_structure(const std::string &p_path) {
	return recorded.ask<std::optional<Scene>>("structure of the scene " + p_path, [p_path](const ProjectApi &p_project) {
		const std::optional<Scene> scene = p_project.scene(p_path);
		return scene ? std::optional<Scene>(structure(*scene)) : scene;
	});
}

std::vector<Scene> ScriptClasses::scenes_where(const std::function<bool(const Scene &)> &p_uses) {
	if (!listed) {
		listed.emplace();
		for (const std::string &path : sources->scene_paths()) {
			if (const std::optional<Scene> scene = sources->scene(path)) {
				listed->push_back(structure(*scene));
			}
		}
	}
	std::vector<Scene> found;
	std::copy_if(listed->begin(), listed->end(), std::back_inserter(found), p_uses);
	return found;
}

bool ScriptClasses::is_or_extends(std::string p_script, const std::string &p_base) {
	std::set<std::string> seen;
	while (!p_script.empty() && p_script != p_base && seen.insert(p_script).second) {
		const auto [base, added] = bases.try_emplace(p_script);
		if (added && is_script_path(p_script)) {
			// As saved, as the project indexes it, also while it is being compiled.
			const std::string file = script_file(p_script);
			const std::unique_ptr<File> saved = file == compiled.first ? parse_file(file, std::string()) : nullptr;
			const ClassDecl *decl = class_at_path(file == compiled.first ? (saved ? &saved->decl : nullptr) : file_header(file), p_script);
			base->second = decl ? base_path(*decl, p_script) : std::string();
		}
		p_script = base->second;
	}
	return p_script == p_base;
}

const ClassDecl *ScriptClasses::nearest(std::string p_path, const std::function<bool(const ClassDecl &)> &p_has) {
	for (std::set<std::string> seen; !p_path.empty() && seen.insert(p_path).second;) {
		const ClassDecl *decl = header(p_path);
		if (!decl || p_has(*decl)) {
			return decl;
		}
		p_path = base_path(*decl, p_path);
	}
	return nullptr;
}

bool ScriptClasses::has_static(const std::string &p_path, const std::string &p_name) {
	return nearest(p_path, [&](const ClassDecl &p_decl) { return std::any_of(p_decl.functions.begin(), p_decl.functions.end(), [&](const FuncDecl &p_function) { return p_function.name == p_name && p_function.is_static; }); }) != nullptr;
}

const ClassDecl *ScriptClasses::declaring(const std::string &p_path, const std::string &p_name) {
	const ClassDecl *found = nearest(p_path, [&](const ClassDecl &p_decl) { return find_named(p_decl.enums, p_name) || find_named(p_decl.constants, p_name) || p_decl.find_class(p_name); });
	return found ? found : header(p_path);
}

std::vector<Scene> ScriptClasses::scenes_with_script(const std::string &p_script) {
	return answer<std::vector<Scene>>("scenes with " + p_script, [p_script](ScriptClasses &r_classes) {
		return r_classes.scenes_where([&](const Scene &p_scene) {
			return std::any_of(p_scene.nodes.begin(), p_scene.nodes.end(), [&](const SceneNode &p_node) { return r_classes.is_or_extends(p_node.script, p_script); });
		});
	});
}

std::vector<Scene> ScriptClasses::scenes_placing(const std::string &p_script) {
	return answer<std::vector<Scene>>("scenes placing " + p_script, [p_script](ScriptClasses &r_classes) {
		return r_classes.scenes_where([&](const Scene &p_scene) {
			return std::any_of(p_scene.nodes.begin(), p_scene.nodes.end(), [&](const SceneNode &p_node) { return r_classes.is_or_extends(p_node.script.empty() ? p_node.instance_script : p_node.script, p_script); });
		});
	});
}

std::vector<Scene> ScriptClasses::scenes_instancing(const std::string &p_scene) {
	return answer<std::vector<Scene>>("scenes instancing the scene " + p_scene, [p_scene](ScriptClasses &r_classes) {
		return r_classes.scenes_where([&](const Scene &p_each) {
			return p_each.base == p_scene || std::any_of(p_each.nodes.begin(), p_each.nodes.end(), [&](const SceneNode &p_node) { return p_node.instance == p_scene; });
		});
	});
}

// From the whole project, read once in a pass; the first use found is given.
// A relative path of load() is from res:// (core/io/resource_loader.cpp:693-694; ed1daf0).
std::string ScriptClasses::root_use(const std::string &p_scene) {
	return answer<std::string>("use of the scene " + p_scene + " as a root", [p_scene](ScriptClasses &r_classes) {
		const ProjectApi &project = *r_classes.sources;
		std::optional<std::map<std::string, std::string>> &uses = r_classes.roots;
		if (!uses) {
			uses.emplace();
			uses->emplace(project.main_scene(), "the scene is the main scene");
			for (const std::string &script : project.script_paths()) {
				for (const auto &[preload, written] : project.literal_loads(script)) {
					const std::string path = resolved_path(written, preload ? script : std::string("res://"));
					uses->emplace(path.rfind("uid://", 0) == 0 ? project.uid_path(path) : path, script + (preload ? " preloads the scene" : " loads the scene"));
				}
			}
			const auto stored = [&](const std::string &p_path, const std::vector<std::pair<std::string, SceneValue>> &p_properties, const std::string &p_holder) {
				for (const auto &[name, value] : p_properties) {
					std::vector<std::string> held;
					value.add_scenes(held);
					for (const std::string &each : held) {
						uses->emplace(each, p_path + " stores the scene in \"" + name + "\" of " + p_holder);
					}
				}
			};
			for (const std::string &path : project.scene_paths()) {
				const std::optional<Scene> scene = project.scene(path);
				for (const SceneNode &node : scene ? scene->nodes : std::vector<SceneNode>()) {
					stored(path, node.properties, node.path == "." ? std::string("the root") : node.path);
				}
				for (const SceneResource &resource : scene ? scene->resources : std::vector<SceneResource>()) {
					stored(path, resource.properties, resource.shown());
				}
			}
		}
		const auto found = uses->find(p_scene);
		return found == uses->end() ? std::string() : found->second;
	});
}

void ScriptClasses::begin_compile(const std::string &p_file, const std::string &p_source) {
	compiled = { p_file, declaration_hash(p_source) };
	frames.emplace_back(p_file, Reads());
	compiles++;
}

Reads ScriptClasses::end_compile() {
	Reads reads = std::move(frames.back().second);
	frames.clear();
	checking.erase(compiled.first);
	// Checks that saw a file in progress, such as the compiled one, may refer
	// to its classes, and so may checks that read theirs; they are done again
	// when needed.
	while (!partial.empty()) {
		const std::string key = std::move(partial.back());
		partial.pop_back();
		const auto entry = files.find(key);
		if (entry == files.end() || !entry->second) {
			continue;
		}
		for (const auto &[read, hash] : entry->second->reads.scripts) {
			readers[read].erase(key);
		}
		files.erase(entry);
		for (auto mark = erring.begin(); mark != erring.end();) {
			mark = mark->second.first == key ? erring.erase(mark) : std::next(mark);
		}
		const std::set<std::string> &read_by = readers[key.substr(0, key.find('\n'))];
		partial.insert(partial.end(), read_by.begin(), read_by.end());
	}
	compiled = {};
	compiles--;
	return reads;
}

void ScriptClasses::begin_part() {
	frames.emplace_back(compiled.first, Reads());
}

Reads ScriptClasses::end_part() {
	Reads reads = std::move(frames.back().second);
	frames.pop_back();
	return reads;
}

} // namespace petrichor::compiler
