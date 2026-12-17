#pragma once

#include "compiler/ast.h"
#include "compiler/engine_api.h"
#include "compiler/project_api.h"

#include <cstdint>
#include <functional>
#include <map>
#include <memory>
#include <optional>
#include <set>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

namespace petrichor::compiler {

// What other scripts can see of a script: its syntax tokens outside function
// bodies but _init's, whose assignments they see; all its text if it has
// syntax errors, whose recovery may read any line as a declaration; 0 for
// none.
uint64_t declaration_hash(const std::optional<std::string> &p_source);

class ScriptClasses;
struct Inflows;

const ClassDecl *class_at_path(const ClassDecl *p_decl, const std::string &p_path);

// A node of a scene as the engine builds the scene (spec §7.1), with those
// of the scenes it instances.
struct ViewNode {
	std::string path; // From the root of the scene built.
	// As the scene that stores it has it, with the changes of the scenes that
	// instance that one; without the values it stores, as in the structure.
	SceneNode node;
	std::string scene; // The scene that stores it.
	std::string owner; // The path of its owner; "" for the root.
};
// The nodes of a scene as built, with where each path is first among them,
// and the node that each member the scene names is on, once looked for.
struct SceneView {
	std::vector<ViewNode> nodes;
	std::unordered_map<std::string, size_t> at;
	std::optional<std::vector<const ViewNode *>> named;
};

// The file of a path that a script at `p_from` writes: from its directory
// when relative, the file of a uid.
std::string file_at(const std::string &p_path, const std::string &p_from, const ProjectApi &p_project);
// Whether each token of a GDScript file is a name that GDScript looks up,
// as a global class's: not a member after ".", a node's path after "$" or
// "%", nor a name a declaration declares (script_classes.cpp).
std::vector<bool> looked_up_names(const std::vector<Token> &p_tokens);

// A file that loading a script of this language loads with it (spec §7.6),
// and where the script names it: a preload, unless a constant that names a
// script only in types holds it (§2.1); a class of another file whose typed
// container the class builds as it loads, in a constant or in its static
// initialization; and the script of a class of another language whose name
// the static initialization evaluates. A container of a class of the file is
// built once the file's script is registered, except in a constant. Elsewhere
// a class of another language named by its global name loads where the name
// is evaluated, not with the class (spec §11.1).
struct LoadEdge {
	std::string file;
	TokenRange at;
	bool container = false;
	// A preload in code that runs after the class has loaded: in a function,
	// or in an instance member's initializer.
	bool later = false;
	// What the static initialization evaluates, as written: the name of a
	// class of another language, or the type of the elements of a container;
	// empty for a preload, or a container that a constant builds.
	std::string evaluated;
	// Where the static initialization evaluates the name or builds the
	// container when not at `at`, but in code that it calls there or in the
	// static initialization of a class that it loads there, as
	// "res://util.pet:12".
	std::string through;
	// Made by a constant, which the loader computes before the class's code
	// runs: its preload, or a container that it builds.
	bool constant = false;
};

// What code that the static initialization of a class runs as the class
// loads (spec §7.6) evaluates of another file: the script of a class of
// another language by its name, or a container that it builds of a class of
// a script, with where, as "res://util.pet:12".
struct StaticLoad {
	std::string file;
	std::string name; // As written: the class's name, or the container's element type.
	std::string where;
	bool container = false;

	bool operator==(const StaticLoad &p_other) const {
		return file == p_other.file && name == p_other.name && where == p_other.where && container == p_other.container;
	}
};

// What a check read: other scripts, by declaration_hash(),
// and each question asked of the project, with a test of whether a later pass
// still gets the same answer. The reads that merge a test share it, and the
// tests of a pass share its answers.
struct Reads {
	std::map<std::string, uint64_t> scripts;
	// By their whole text: the scripts in whose lines a resource check reports.
	std::map<std::string, uint64_t> sources;
	std::map<std::string, std::shared_ptr<const std::function<bool(ScriptClasses &)>>> answers;
	// It read a file whose check was in progress, so no later check reuses it.
	bool partial = false;

	void merge(const Reads &p_other);
};

// The other scripts that one compile looks at, each read once, as their
// classes: a file's, or an inner class's, whose path is its
// file's followed by "::" and the names down to it (spec §2.1). A class's
// header is enough to name it as a type; its declarations are checked when a
// member is used, so that two classes can refer to each other. One that
// records reads is shared by the compiles of a pass of Analysis.
class ScriptClasses {
	struct File {
		ClassDecl decl; // Recovered from syntax errors, if any.
		int syntax_error_line = 0; // The first one's; 0 for none.
		bool checked = false; // The checker's fields of its classes are filled in.
		bool failed = false; // Its class could not be declared, as when its base cannot be read.
		bool with_scenes = false; // How they were checked.
		Reads reads; // Of its declarations' check.
	};
	// A file being checked, whose classes come from its checkers.
	struct Checking {
		ClassDecl *decl;
		std::function<const ClassDecl *(const std::string &)> declarations; // Null while they are not known yet.
	};
	// The project as checks see it: each answer goes to the reads of the check
	// that asked; sources are read as scripts.
	class RecordedProject : public ProjectApi {
		ScriptClasses &classes;

	public:
		explicit RecordedProject(ScriptClasses &r_classes) :
				classes(r_classes) {}

		template <typename T>
		T ask(const std::string &p_key, std::function<T(const ProjectApi &)> p_question) const;

		std::vector<std::string> scene_paths() const override;
		std::optional<Scene> scene(const std::string &p_path) const override;
		std::string main_scene() const override;
		std::optional<ResourceInfo> resource(const std::string &p_path) const override;
		std::string uid_path(const std::string &p_uid) const override;
		std::vector<std::string> dependencies(const std::string &p_path) const override;
		std::string global_class_path(const std::string &p_name) const override;
		std::string autoload_path(const std::string &p_name) const override;
		std::map<std::string, std::string> global_class_paths() const override;
		std::vector<std::string> autoload_names() const override;
		std::vector<std::string> resource_files() const override;
		std::vector<std::string> input_actions() const override;
		std::vector<std::string> script_paths() const override;
		std::optional<std::string> script_source(const std::string &p_path) const override;
		bool declares_functions(const std::string &p_path) const override;
		std::optional<ForeignClass> foreign_class(const std::string &p_path, bool p_members) const override;
	};

	const EngineApi &engine;
	const ProjectApi *sources;
	RecordedProject recorded;
	const ProjectApi *project; // `recorded` while reads are recorded.
	bool declarations_only;
	// Null: it cannot be read. A file whose declarations are wanted
	// both with and without scenes has a second entry, its path followed by a
	// line break and the way.
	std::map<std::string, std::unique_ptr<File>> files;
	// The declarations of `files` with syntax errors or errors of their check,
	// each with its entry's key and the line of its first.
	std::map<const void *, std::pair<std::string, int>> erring;
	// The entries whose checks read each file, and those that read a file
	// whose check was in progress.
	std::map<std::string, std::set<std::string>> readers;
	std::vector<std::string> partial;
	std::map<std::string, Checking> checking;
	std::map<std::string, std::shared_ptr<const void>> answered; // By the questions' keys.
	// The checks that record reads, innermost last, with their files.
	std::vector<std::pair<std::string, Reads>> frames;
	std::map<std::string, std::pair<uint64_t, uint64_t>> hashes; // declaration_hash() and hash_source() of files read.
	std::pair<std::string, uint64_t> compiled; // The file being compiled, and its hash.
	int compiles = 0; // Begun and not ended.
	std::optional<std::vector<Scene>> listed; // The project's scenes, as scene_structure() gives them.
	std::map<std::string, std::string> bases; // The base paths of the scripts on their nodes.
	std::optional<std::map<std::string, std::string>> roots; // The uses of scenes as roots, as root_use() gives them.

	// Its syntax errors are marked under `p_key`, unless it is empty.
	std::unique_ptr<File> parse_file(const std::string &p_file, const std::string &p_key);
	const ClassDecl *file_header(const std::string &p_file);
	// Notes in the innermost check that it read `p_file`.
	void read_script(const std::string &p_file);
	// The answer to a question, asked once. What the question reads is its
	// own, not the check's. Asked first by the test of an earlier pass's
	// answer `p_earlier`, it is that one when they are equal, so that the
	// reads of both passes share it.
	template <typename T>
	std::shared_ptr<const T> asked(const std::string &p_key, const std::function<T(ScriptClasses &)> &p_question, const std::shared_ptr<const T> &p_earlier = nullptr);
	// Notes in the innermost check the answer to a question, which it gets
	// again in a later pass to see whether the answer changed.
	template <typename T>
	const T &answer(const std::string &p_key, std::function<T(ScriptClasses &)> p_question);
	std::vector<Scene> scenes_where(const std::function<bool(const Scene &)> &p_uses);
	// The header of the class at `p_path`, or of the nearest class it extends,
	// that `p_has` holds for, as the headers say; null for none.
	const ClassDecl *nearest(std::string p_path, const std::function<bool(const ClassDecl &)> &p_has);
	// What code of this language that a class's static initialization runs as
	// the class loads evaluates of other files (spec §7.6), from `p_unit`:
	// a file's static initialization, by the file's path; a static function,
	// by its class's path, "#" and its name; or what new() of a class runs, by
	// the class's path followed by "#new". It follows the calls that are known
	// statically and the static initialization of each class of this language
	// that it loads; once for each file and class.
	const std::vector<StaticLoad> &static_loads(const std::string &p_unit);

public:
	ScriptClasses(const EngineApi &p_engine, const ProjectApi *p_project, bool p_declarations_only = false, bool p_record = false) :
			engine(p_engine), sources(p_project), recorded(*this), project(p_record ? &recorded : p_project), declarations_only(p_declarations_only) {}
	ScriptClasses(const ScriptClasses &) = delete;
	ScriptClasses &operator=(const ScriptClasses &) = delete;

	Inflows *inflows = nullptr; // For the checks of declarations (CompileOptions::inflows).
	// The views of scenes that the checks build (Checker::view_of()), by the
	// scenes' paths.
	std::map<std::string, SceneView> views;

	// The class that `p_decl` at `p_path` extends, of this language or
	// another: by its path, by a global class_name, or, for an inner class,
	// by the name of an inner class around it (spec §4.1); empty for an
	// engine class or none.
	std::string base_path(const ClassDecl &p_decl, const std::string &p_path);
	std::string native_base(const ClassDecl &p_decl, const std::string &p_path);
	// Whether the script is `p_base` or extends it, as the headers say.
	bool is_or_extends(std::string p_script, const std::string &p_base);
	// Whether the class at `p_path` or one it extends declares a static
	// function `p_name`, as the headers say.
	bool has_static(const std::string &p_path, const std::string &p_name);
	// The header of the class at `p_path`, or of the nearest class it extends
	// that declares an enum, a constant or an inner class `p_name`, as the
	// headers say; null when the class has no header.
	const ClassDecl *declaring(const std::string &p_path, const std::string &p_name);
	// The project as checks should ask it.
	const ProjectApi *get_project() const { return project; }
	// The parsed class, or null when it cannot be read. Other scripts see what
	// the parser recovers of a file with syntax errors, so that an error in a
	// function body leaves its declarations usable.
	const ClassDecl *header(const std::string &p_path);
	// With its declarations checked; null when the class could not be
	// declared, as when its base cannot be read or it depends on itself. Each
	// of its declarations that has errors says so through errors_in().
	const ClassDecl *declarations(const std::string &p_path, bool p_with_scenes = false);
	// The file and line of the first error in a declaration of a class that
	// declarations() gave, such as a VarDecl or a FuncDecl's signature;
	// nullopt for one without.
	std::optional<std::pair<std::string, int>> errors_in(const void *p_decl) const;
	// The line of the first error in a declaration of the file of the class at
	// `p_path`; nullopt for none.
	std::optional<int> first_error(const std::string &p_path) const;
	// The file and line of the first syntax error in the files of the class at
	// `p_path` and of the classes of this language it extends, which may have
	// lost a declaration that a script misses.
	std::optional<std::pair<std::string, int>> syntax_error(const std::string &p_path);
	// While a file is checked, its classes as its checkers have them.
	void enter(const std::string &p_file, ClassDecl &r_decl, std::function<const ClassDecl *(const std::string &)> p_declarations);
	void leave(const std::string &p_file);

	// The hash of the file's declarations as the project has it now, and of
	// all its text, read once.
	uint64_t script_hash(const std::string &p_file);
	uint64_t source_hash(const std::string &p_file);
	// The edges of a load cycle from the script of this language at `p_path`,
	// `p_file` being its class (spec §7.6).
	std::vector<LoadEdge> load_edges(const ClassDecl &p_file, const std::string &p_path);
	// The class that the names after a type's first name give, from the class
	// of this language at `p_path`: each an inner class that the one before
	// declares or inherits (spec §4.1). Empty when one is not, as for an enum,
	// whose containers hold ints and load no script (spec §7.6).
	std::string inner_class_named(const std::string &p_path, const std::string &p_names);
	// The files that loading a script loads with it besides its base (spec
	// §7.6): for one of this language its load_edges(); for GDScript each
	// preload() of one literal String, in function bodies too, and each
	// global class and each autoload of a GDScript script that it names where
	// GDScript looks a name up, not in a node path after "$" or "%":
	// GDScript loads the classes of other languages it names as it compiles,
	// and then compiles each GDScript script it depends on
	// (modules/gdscript/gdscript_analyzer.cpp:819-832, 3963-3987, 4643-4661;
	// modules/gdscript/gdscript_cache.cpp:419-438; 6b1d992).
	std::vector<std::string> loaded_files(const std::string &p_file);
	// What the engine loads when it loads a file (spec §7.6): a scene's or a
	// resource's dependencies; a script's base and its loaded_files().
	std::vector<std::string> loaded_with(const std::string &p_file);
	// What the loader of this language loads with a script of it before the
	// class's code runs: its base's file and what its constants load.
	std::vector<std::string> loaded_by_loader(const std::string &p_file);
	// For the run-time check of load cycles (spec §7.6): each file of the
	// project from which the loads that no code of this language asks for
	// reach a script of this language, with the files its load loads that
	// are scripts of this language or such files: for GDScript, a scene or a
	// resource, what the engine loads with it (loaded_with()); for a script
	// of this language, loaded_by_loader(). What the code of that script
	// loads, the runtime checks where the code runs.
	std::map<std::string, std::vector<std::string>> engine_loads();
	// The scene at the path as a script check reads it:
	// its nodes, without what it stores, connects or names.
	std::optional<Scene> scene_structure(const std::string &p_path);
	// The scene at the path as get_project() gives it, kept for the rest of
	// the pass.
	const std::optional<Scene> &scene(const std::string &p_path);
	// The reverse questions of a script check, with the
	// scenes so: those in which a node has the script or a subclass attached,
	// and those that instance the scene or inherit it.
	std::vector<Scene> scenes_with_script(const std::string &p_script);
	std::vector<Scene> scenes_instancing(const std::string &p_scene);
	// Those in which a node has the script or a subclass, attached or as the
	// root of a scene it instances.
	std::vector<Scene> scenes_placing(const std::string &p_script);
	// A reverse question of the check of a scene: how it is used as a root
	// (spec §7.5), as "res://spawner.gd loads the scene"; "" when it is not.
	// The main scene is, and so is a scene that a script of this language or
	// GDScript preloads or loads by a literal path, or that a scene or a
	// resource file stores, on a node or in a resource.
	std::string root_use(const std::string &p_scene);
	// Records what the compile of `p_file` from `p_source` reads, until
	// end_compile(), after which nothing refers to its classes.
	void begin_compile(const std::string &p_file, const std::string &p_source);
	Reads end_compile();
	bool compiling() const { return compiles > 0; }
	// Within a compile, what the part of it from here reads, apart, until
	// end_part(): as the check of one scene among those of the compile.
	void begin_part();
	Reads end_part();
};

} // namespace petrichor::compiler
