#pragma once

// S3: the project's global names (target architecture §3 table, S3; spec §4.1,
// §11.1): this language's classes, other languages' classes, engine classes,
// built-in and standard type names, autoloads; the conflicts among them; the
// base each class's `extends` names and the reverse index of subclasses; and
// the one identity of a class, whatever route reaches it (decision 2.6).
//
// S3 resolves names only at this level: global names, file paths, and inner
// classes of the files' outlines. It reads no body, no initializer and no
// type; what a name means inside a scope (locals and members first) is S4's
// and S6's, which ask S3 for the global meanings last.

#include "compiler/base/decl_id.h"
#include "compiler/base/diagnostic.h"
#include "compiler/base/fingerprint.h"
#include "compiler/outline/outline.h"
#include "compiler/snapshot/snapshot.h"
#include "compiler/types/type.h"

#include <cstdint>
#include <memory>
#include <optional>
#include <unordered_map>
#include <vector>

namespace petrichor::compiler::names {

// The identity of a script's file class and of its inner classes: the
// script's file and the path of InnerClass steps. The same for a class
// reached by its class_name, by an autoload of its script, by preload of its
// path or as a base (decision 2.6), so all these routes give one
// types::ClassRef and one TypeId. This is what fixes M5 by construction: the
// old type of a GDScript autoload was named by the autoload
// (checker.cpp:1002), unequal to the type its class_name gave (types.h:142).
types::ClassRef script_class(const base::ProjectTables &p_tables, base::FileId p_script);
// The class `p_inner` inside `p_outer` (ordinal 0): how a base written
// `Other.Inner` is named before, or without, reading Other's outline (other
// languages' inner classes are only named, spec §11.1).
types::ClassRef inner_class(base::ProjectTables &p_tables, base::DeclId p_outer, base::NameId p_inner);

// One meaning of a global name.
struct GlobalName {
	enum class Kind : uint8_t {
		Class, // a class_name, of this language or another: `cls`
		EngineClass, // a ClassDB class (an engine singleton too: see the table)
		BuiltinType, // int, Vector2, … (types::BuiltinType), and Variant
		StandardType, // Result, Task, Settled, CancelReason, ConversionError (spec §4.1)
		Autoload, // an autoload singleton (spec §11.1): `autoload`
	};
	Kind kind = Kind::Class;
	types::ClassRef cls; // Class, EngineClass
	uint32_t autoload = 0; // Autoload: index into the snapshot's ProjectSettings::autoloads
	bool own_language = false; // Class: declared by this language's source (an outline)
};

// What an autoload's name denotes as a type (spec §11.1): the class of its
// script, or for a scene the class of its root, which only the scene's model
// tells (S4 asks the scene service; S3 reads no scene).
struct AutoloadTarget {
	enum class Kind : uint8_t {
		Script, // `cls` is the script's class
		SceneRoot, // the class of the root of scene `scene`
		Missing, // the file is not in the snapshot
	};
	Kind kind = Kind::Missing;
	types::ClassRef cls;
	base::FileId scene;
};

// What a class's `extends` resolved to, by the old rule's order
// (script_classes.cpp:379-421, read 12-18): a path is made absolute against
// the file's directory and names that script's class. A name without a dot
// that is an engine class is that class. Otherwise a dotted name's first
// part is tried as an inner class of the classes around (nearest first),
// then as the file's own class_name, then as a global class name; each
// further part is an inner class of the class before. Whether the base is
// allowed (another language, a cycle, an abstract class…) is S4's to report.
struct BaseRef {
	enum class Kind : uint8_t {
		Default, // no extends: spec §4.1's default (RefCounted for inner classes, old ast.h:949), S4's to apply
		Class, // `cls`
		Unresolved, // nothing of that name: S4 reports it
	};
	enum class Route : uint8_t {
		None,
		Path,
		EngineName,
		InnerAround,
		OwnClassName,
		GlobalName,
	};
	Kind kind = Kind::Default;
	Route route = Route::None;
	types::ClassRef cls;
	outline::BaseSyntax::Kind written = outline::BaseSyntax::Kind::None;
};

// What one file contributes, taken from its outline alone; made per file, in
// parallel. Its locations are of one version of the file's text, so it is
// kept by the file and that text's fingerprint, not by the shape. What the
// table's meanings depend on ignores positions: an edit that only moves
// declarations changes diagnostics' locations and no name_fingerprint().
struct FileClasses {
	base::FileId file;
	base::Fingerprint text; // the outline's `text`
	base::Fingerprint shape; // the outline's
	base::NameId class_name; // invalid if none
	base::Location class_name_location;
	struct Inner {
		base::DeclId decl;
		base::NameId name;
		base::Location location;
	};
	std::vector<Inner> inner_classes; // every inner class, any depth, in source order
	struct Base {
		base::DeclId cls; // the file class or an inner class
		outline::BaseSyntax written;
	};
	std::vector<Base> bases;
};
std::shared_ptr<const FileClasses> file_classes(const syntax::ParsedFile &p_file, const outline::Outline &p_outline, base::ProjectTables &p_tables);

// The table of one snapshot's view. Immutable; an update makes a new table
// that shares what did not change, so tables of the disk view and the
// editor's view coexist (decision 2.15).
//
// Invariants:
// - Order-independent: the table, its diagnostics and its fingerprints are
//   the same whatever order files were added or updated in, and whichever
//   thread did it. Meanings are sorted by kind, then by path text.
// - This language's class names come from the outlines given, never from
//   the snapshot's global class table, which follows saved files and the
//   last scan; other languages' come from that table.
// - Every conflict of spec §4.1 is reported on each of this language's
//   declarations involved, never on one chosen by order: two files with the
//   same class_name both get the error, each naming the other. Other
//   languages' files get none (not this compiler's to report in).
//
// The conflicts and their messages are the old compiler's
// (checker_names.cpp:196-260, read 12-18), so that tests keep their
// expectations. S3 reports those of class names:
// - the file class's class_name that is a built-in type (`"X" is the name of
//   a built-in type.`), an engine class (`"X" is the name of an engine
//   class.`), a standard type (`"X" is the name of a standard type of this
//   language; rename the class.`), another file's class_name, or an
//   autoload (`"X" is the name of an autoload.`);
// - an inner class's name that is a built-in type, an engine class or
//   another file's class_name; an inner class may take a standard type's or
//   an autoload's name, being the nearer name (the old comment at
//   checker_names.cpp:213-219; open.md 1.2);
// - another file's class_name: `"X" is already the class_name of <path>.`,
//   on each side that is this language's. The old compiler saw this only
//   when the engine's table had picked the other file, and never between two
//   unsaved files; here every side reports.
// Names of structs, enums, interfaces, values and functions against built-in
// and engine names, and "already declared", are S4's: they are rules of the
// declarations in a class, not of the global table.
class GlobalNames {
public:
	static std::shared_ptr<const GlobalNames> build(const snapshot::Snapshot &p_snapshot, std::vector<std::shared_ptr<const FileClasses>> p_files, base::ProjectTables &p_tables);
	// The table after some files changed (their new contributions) or went
	// away, against a possibly newer snapshot. Equal to build() from scratch
	// with the same inputs; tests compare the two on random edit sequences.
	std::shared_ptr<const GlobalNames> update(const snapshot::Snapshot &p_snapshot, std::vector<std::shared_ptr<const FileClasses>> p_changed, const std::vector<base::FileId> &p_removed, base::ProjectTables &p_tables) const;

	// Every global meaning of the name; empty if none. More than one is a
	// conflict, already reported where it is this language's.
	const std::vector<GlobalName> &lookup(base::NameId p_name) const;
	// Of the meanings of a name: what S4 and S6 record when they looked a name
	// up, found or not (target architecture §8.2 step 4), so a change to one
	// name invalidates only its readers.
	base::Fingerprint name_fingerprint(base::NameId p_name) const;

	AutoloadTarget autoload_target(uint32_t p_autoload) const;
	// The class of a script reached by preload or by path (spec §2.1), the
	// same identity as its class_name gives; nullopt if the snapshot has no
	// such script.
	std::optional<types::ClassRef> class_of_path(base::FileId p_path) const;
	// The class_name of a file's class, or invalid.
	base::NameId class_name_of(base::FileId p_file) const;

	BaseRef base_of(base::DeclId p_class) const;
	// The classes of this language whose `extends` resolved to `p_class`.
	const std::vector<base::DeclId> &direct_subclasses(const types::ClassRef &p_class) const;
	// The files holding a class that extends `p_class` directly or through
	// others, by a loop over direct_subclasses() with a visited set, so
	// inheritance cycles (reported by S4) end it: what the assigned-names rule
	// reads (decision 2.4) and what invalidation of subclasses walks.
	std::vector<base::FileId> subclass_files(const types::ClassRef &p_class) const;

	// The conflicts this table found in a file, at the file's declarations.
	const std::vector<base::Diagnostic> &diagnostics(base::FileId p_file) const;

	size_t heap_bytes() const;

private:
	GlobalNames() = default;
	struct Data;
	std::shared_ptr<const Data> data_;
};

} // namespace petrichor::compiler::names
