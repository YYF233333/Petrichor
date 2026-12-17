#pragma once

#include "compiler/diagnostic.h"
#include "compiler/project_api.h"
#include "compiler/types.h"

#include <map>
#include <optional>
#include <set>
#include <string>
#include <utility>
#include <vector>

namespace petrichor::compiler {

// What checks record of the slots without a type in a migration's files and
// of the values that flow into them, given the types
// tried for the slots. A slot is known by its file and the offset of its
// name, its function's for what that returns.
struct Inflows {
	enum class Kind {
		Parameter,
		Return,
		Member, // Or a static variable or a constant.
		Local,
		Signal, // A parameter of a signal.
	};
	using Key = std::pair<std::string, uint32_t>;
	struct Slot {
		Kind kind = Kind::Local;
		std::string name;
		// A parameter's function or signal, its index there, and how many
		// arguments the function takes at least and at most, which a call by
		// name meets.
		std::string function;
		int index = 0;
		int least = 0;
		int most = 0;
		Key key;
		std::string owner; // The class, but of a local.
		// A variable that starts as an empty container, whose elements are the
		// slot: "Array" or "Dictionary".
		std::string container;
		// A variable declared with an int value and no type, which GDScript
		// holds as a Variant: an int unless a float joins it.
		bool valued = false;
	};
	// A value into a slot, at an offset of a file, or the arguments of a call by
	// name, on a value whose class is not known to have the method. One into
	// an empty container may be an element, or a key of a Dictionary. The
	// null that GDScript gives a variable declared without a value counts for
	// a class only.
	enum class Part {
		Whole,
		Element,
		Key,
		Implicit,
	};
	struct Flow {
		int slot = -1;
		Type type;
		Key at;
		Part part = Part::Whole;
		uint32_t last = 0; // Where the value's last token is.
	};
	struct Call {
		std::string name;
		std::vector<Type> args;
		std::vector<Key> at;
	};
	// An error about other places than its own range, by its file and range,
	// with those of each record of it: a value that does not fit is about the
	// tokens that give it its type (typed_by()), and an assigned one about its
	// target too; a call that fails for its receiver only about the receiver,
	// and an operation that fails with one Variant operand only about what
	// gives that operand its type. One that a declaration of another file
	// cannot be used, hidden or with errors, is about none.
	using Range = std::pair<uint32_t, uint32_t>;
	struct About {
		std::string file;
		Range error;
		std::vector<Range> places;
	};
	std::set<std::string> files;
	// The rounds that try types, which go on past what only pub hides, as
	// GDScript does, so that what flows there counts in each.
	bool trying = true;
	std::map<Key, Type> tried;
	std::vector<Slot> slots;
	std::map<Key, int> found;
	// An override's parameter without a type, by where its name is, to the
	// slot of its base's, whose type it takes.
	std::map<Key, Key> shared;
	// What checks record as they go, which a check tried without effect takes
	// back (each_record()).
	struct Records {
		std::vector<Flow> flows;
		std::vector<Call> calls;
		std::vector<About> about;
		// The reads of an element of an untyped Array or Dictionary, by index,
		// for or get(), by their files and ranges: a Variant whatever the slots
		// they reference are typed, so an error about one is not about them.
		std::vector<std::pair<std::string, Range>> elements;
		// The reads of variables that give for an int what the same float
		// gives: beside a float in arithmetic, compared, or where a float is
		// expected. Each by where its name is, with where it begins.
		std::vector<std::pair<Key, uint32_t>> kept;
	};
	Records records;
	// Members typed from the scenes and constants typed by resources that
	// another file read without their types, which the next round takes as
	// slots.
	std::vector<Slot> unknown;
	// The class types written for variables declared without a value, which
	// GDScript starts as null, and nothing shows assigned before a read: by
	// where each begins, with its end and its text as T?.
	std::map<Key, std::pair<uint32_t, std::string>> optional;
	// The declarations that a value not shown to be a T is assigned to: a T?,
	// None, a Variant or one of unknown type.
	std::set<Key> nullable;
	// Declarations with a class written for them whose value a check read
	// where a subclass is expected or read a member of that the class lacks,
	// by where their names are (a function's for what it returns), exports of
	// scenes of unknown roots, Arrays of untyped Arrays, and untyped Arrays
	// that iterate one. The next round takes each as a slot, which a narrower
	// type than the one written may type: with that type and where it is, for
	// a member where its setter's parameter is written too, and whether it is
	// an export.
	std::set<Key> widened;
	struct Wide {
		Type type;
		Range written;
		std::optional<Range> setter;
		bool exported = false;
	};
	std::map<Key, Wide> wide;
	// By such a declaration, the types that reads of its value, or of the
	// elements of its untyped Arrays, needed in any round.
	std::map<Key, std::vector<Type>> needed;
	// And the members of its value read that its class lacked.
	std::map<Key, std::set<std::string>> lacked;
	// Locals declared with a value and no type that a check found assigned a
	// value of another type, not a Variant, which no fix converts. The next
	// round takes each as a slot (retyped), which tries the Variant that
	// GDScript holds.
	std::set<Key> reassigned;
	std::set<Key> retyped;
	// The slots that int and float flowed into in a round, which try Variant
	// from then on.
	std::set<Key> joined;
	// The slots whose candidate went back to one they had left, with what they
	// try from then on.
	std::map<Key, Type> swung;

	// The slot's index, once found.
	int slot(const Slot &p_slot);
	// What is tried for it; Error for nothing yet.
	Type type(int p_slot) const;
};

// Calls `p_f` with each record of `r_records`: one added that the binding
// misses does not compile.
template <typename F>
void each_record(Inflows::Records &r_records, const F &p_f) {
	auto &[flows, calls, about, elements, kept] = r_records;
	p_f(flows);
	p_f(calls);
	p_f(about);
	p_f(elements);
	p_f(kept);
}

// A class-level access from a GDScript file to the class of another that
// GDScript cannot make to a class of this language (spec §11.3), at its line.
struct ClassAccess {
	enum Kind {
		StaticCall,
		Type,
		Constant,
		EnumMember,
		Autoload,
	};
	std::string user;
	int line = 0;
	Kind kind = StaticCall;
	std::string name; // As written; a static call's method after its inner classes.

	bool operator==(const ClassAccess &p_other) const {
		return user == p_other.user && line == p_other.line && kind == p_other.kind && name == p_other.name;
	}
	// What the user does, with the target as `p_target` says.
	std::string said(const std::string &p_target) const;
	// How it fails once the target is `p_target`, of this language, whose
	// static method it calls is pub there or not (`p_pub`).
	std::string breaks(const std::string &p_target, bool p_pub) const;
};
// A plugin's file that extends or uses a class of the project outside
// res://addons/ (`used`), at its line, or 0 for its base.
struct PluginUse {
	std::string plugin;
	std::string file;
	int line = 0;
	std::string used;

	bool operator==(const PluginUse &p_other) const {
		return plugin == p_other.plugin && file == p_other.file && line == p_other.line && used == p_other.used;
	}
};
// The GDScript files that migrating those under `p_paths` (res://, the whole
// project when none) takes. Their whole inheritance trees
// come with them (spec §11.2), and the GDScript files that make a class-level
// access to them that GDScript cannot make to a class of this language (spec
// §11.3). The trees with a file of a plugin under res://addons/ that no
// path lies inside are left out (spec §1), those with a file whose .pet is
// there already, and then a file that one left out
// accesses so, with its tree. So are the script templates, the files under
// `p_templates`.
// A path given that is a GDScript file's own path takes that file and its
// tree even where GDScript left out accesses it so, unless the tree has a
// file left out for what it is; the accesses then break.
struct MigrationSet {
	std::set<std::string> files;
	std::vector<std::pair<std::string, std::string>> added; // Each with why.
	std::vector<std::pair<std::string, std::string>> left_out; // Each with why, by path; a plugin by its folder.
	std::vector<std::string> unknown; // Paths given without a GDScript file there.
	// Each file left out as GDScript left out accesses it at class level: all
	// such accesses.
	std::map<std::string, std::vector<ClassAccess>> kept_by;
	// Those files with their trees, by what keeps them in the end: a plugin by
	// its folder, or a file whose .pet is there already. A file can have more.
	std::map<std::string, std::set<std::string>> kept_for;
	std::set<std::string> kept; // All of them.
	size_t own_files = 0; // GDScript files outside res://addons/, but templates.
	// The accesses from GDScript left out to a file that migrates, as a given
	// path that is its own takes it, by that file.
	std::vector<std::pair<std::string, ClassAccess>> broken;
	// For each plugin left out, the first of its files to extend or use a
	// class outside res://addons/: it may be the project's own.
	std::vector<PluginUse> own_plugins;
};
MigrationSet migration_set(const EngineApi &p_engine, const ProjectApi &p_project, const std::vector<std::string> &p_paths, const std::string &p_templates = std::string());

// res://a.gd once migrated: res://a.pet.
std::string migrated_path(const std::string &p_file);

// Whether the static method `p_name`, after its inner classes as
// ClassAccess::name has it, is pub in `p_text`, a file of this language;
// nullopt when it has none so named.
std::optional<bool> static_pub(const std::string &p_text, const std::string &p_name);

// An edit of a text: its bytes from `begin` to `end` became `size` bytes.
struct TextEdit {
	uint32_t begin = 0;
	uint32_t end = 0;
	uint32_t size = 0;
};

// `p_text`, a script's at `p_path`, with each String literal that is exactly
// a path of `p_renamed`, from res:// or from the script, naming its new path;
// `r_count` counts them, and `r_edits` gets the edits in the order made.
std::string renamed_in_script(const std::string &p_text, const std::string &p_path, const std::map<std::string, std::string> &p_renamed, int &r_count, std::vector<TextEdit> *r_edits = nullptr);
// The text of a scene, a resource or project.godot with each quoted path of
// `p_renamed` naming its new path, also after the `*` of an autoload;
// `r_count` counts them.
std::string renamed_in_resource(const std::string &p_text, const std::map<std::string, std::string> &p_renamed, int &r_count);

// The project once the files of a migration are renamed,
// over `under`: its texts are `texts`, in which every path of one of them
// names its new path, as scenes, global classes, autoloads and other
// scripts would.
class Migrated : public ProjectLayer {
	std::map<std::string, std::string> renamed; // From the .gd paths.
	std::map<std::string, std::string> back;
	mutable std::map<std::string, std::string> others; // Other scripts' texts, with the paths renamed.

	std::vector<std::string> renamed_paths(std::vector<std::string> p_paths) const;

public:
	std::map<std::string, std::string> texts; // Of the files migrated, by their new paths.
	std::map<std::string, std::vector<TextEdit>> edits; // What made each of `texts` of its .gd, in order.
	// Of the files converted back, as reflection would show their GDScript,
	// by their new paths.
	std::map<std::string, ForeignClass> views;

	// `p_files` start as their texts, with the paths renamed.
	Migrated(const ProjectApi &p_under, const std::set<std::string> &p_files);
	// The files of `p_renamed` converted back, as `p_texts` and `p_views` say.
	Migrated(const ProjectApi &p_under, const std::map<std::string, std::string> &p_renamed, const std::map<std::string, std::string> &p_texts, const std::map<std::string, ForeignClass> &p_views);

	// A path, its file's renamed if it is one of them; an inner class's too.
	std::string path(const std::string &p_path) const;

	std::optional<Scene> scene(const std::string &p_path) const override;
	std::optional<ResourceInfo> resource(const std::string &p_path) const override;
	std::string uid_path(const std::string &p_uid) const override { return path(under.uid_path(p_uid)); }
	std::vector<std::string> dependencies(const std::string &p_path) const override { return renamed_paths(under.dependencies(p_path)); }
	std::string global_class_path(const std::string &p_name) const override { return path(under.global_class_path(p_name)); }
	std::string autoload_path(const std::string &p_name) const override { return path(under.autoload_path(p_name)); }
	std::map<std::string, std::string> global_class_paths() const override;
	std::vector<std::string> resource_files() const override { return renamed_paths(under.resource_files()); }
	std::vector<std::string> script_paths() const override { return renamed_paths(under.script_paths()); }
	std::optional<std::string> script_source(const std::string &p_path) const override;
	std::optional<ForeignClass> foreign_class(const std::string &p_path, bool p_members) const override;
};

// What the inference, the loop of quick fixes and the check after it gave
// (architecture §6.6): the texts; how many slots were typed, how many left
// without a type, how many have types that rest on incomplete evidence, and
// how many received int and float, which a use tells apart; whether each
// stage of the inference settled within its rounds; how many fixes of each
// kind were applied, in how many rounds; and the errors left in the
// project, each naming its file.
// The hints at the slots say why they have no type, with what they
// received, or what calls by name gave their types and what Variant values
// they leave out; others name each member that an Object is now reached by
// name for, and each cast left as x as T, which gives None for another class
// where GDScript fails.
struct Migration {
	std::map<std::string, std::string> texts;
	int typed = 0;
	int withdrawn = 0;
	int partial = 0;
	int numbers = 0;
	bool types_settled = false;
	std::vector<Diagnostic> notes;
	std::map<FixKind, int> fixes;
	int rounds = 0;
	bool settled = false;
	std::vector<Diagnostic> errors;
};
// Checks the project with `p_files` migrated, in memory. It infers the types
// of their slots without one, in at most `p_rounds` rounds of checks, and
// writes them, and makes pub each _init that a new() on a value may call.
// Then it applies in each round the fixes of the automatic kinds and of
// those that the GDScript settles (listed by `loop_fix` in migration.cpp), as
// fixing all of a kind does, but not one that edits a file outside them;
// Cast in a round without others; until a round applies none, or after
// `p_rounds` rounds. With `p_originals`, as for a dry run, which writes no
// file, the notes and errors in the files migrated are at their places in the
// .gd files.
Migration migrate(const EngineApi &p_engine, const ProjectApi &p_project, const std::set<std::string> &p_files, int p_rounds, bool p_originals = false);

} // namespace petrichor::compiler
