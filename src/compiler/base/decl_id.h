#pragma once

// Stable identities of declarations and of the code they own. A result of any
// stage names a declaration by DeclId and a piece of code by BodyId, never by
// a pointer, a node index or a position, so that an edit elsewhere in the file
// leaves them, and the results keyed by them, unchanged (target architecture
// §2 "稳定身份", §3 last paragraph, §14).

#include "compiler/base/interner.h"
#include "compiler/base/source.h"

#include <cstdint>
#include <mutex>
#include <string>
#include <unordered_map>

namespace petrichor::compiler::base {

// What a declaration is. The kind is part of the identity: `var a` and a
// `func a` beside it (an error, but representable while the user types) are
// two declarations.
enum class DeclKind : uint8_t {
	FileClass, // The class of a file, whether or not it has a class_name.
	InnerClass,
	Var, // A member variable of a class, or a property of an interface.
	Const,
	Func, // A method of a class, struct or interface; abstract or not.
	Signal, // Of a class or an interface.
	Enum, // With or without payloads. One without a name has none here either.
	EnumValue, // Under its enum.
	Struct,
	Interface,
	// A field of a struct, or a payload field of an enum value (spec §2.4,
	// §3.7), under its struct or value.
	Field,
};

const char *decl_kind_name(DeclKind p_kind);

// A path from a file's class to a declaration in it: each step a name, a kind
// and an ordinal. Interned, each path after its parent, so a path's parent id
// is smaller than its own and walking up a path is a loop.
using DeclPathId = Interned<struct DeclPathTag>;

struct DeclStep {
	DeclPathId parent; // Invalid for the root step, the file class.
	NameId name; // Invalid for the file class, which the class_name does not name (see DeclId).
	DeclKind kind = DeclKind::FileClass;
	// Among the steps under the same parent with the same name and kind, in
	// source order from 0. Only an error makes it more than 0, but code with
	// that error is still declared, checked and navigable.
	uint32_t ordinal = 0;

	bool operator==(const DeclStep &p_other) const {
		return parent == p_other.parent && name == p_other.name && kind == p_other.kind && ordinal == p_other.ordinal;
	}
};

// The project's table of declaration paths. Thread-safe as StringInterner is.
class DeclPathTable {
public:
	DeclPathTable();

	// The root path, of every file's class.
	DeclPathId root() const { return root_; }
	DeclPathId intern(const DeclStep &p_step);
	const DeclStep &step(DeclPathId p_path) const;
	uint32_t depth(DeclPathId p_path) const; // 0 for the root.
	size_t heap_bytes() const;

private:
	struct StepHash {
		size_t operator()(const DeclStep &p_step) const;
	};
	mutable std::mutex mutex_;
	AppendOnlyTable<DeclStep> steps_;
	std::unordered_map<DeclStep, uint32_t, StepHash> ids_;
	DeclPathId root_;
};

// A declaration: its file and its path in the file (spec §2.1: what a file
// declares belongs to its class). This is the identity of a class for every
// route that reaches it (decision 2.6): its class_name, an autoload of its
// script, a preload of its path. The class_name is not part of it, so
// renaming a class keeps the identities of its members; the path is, so
// moving a file changes them.
//
// A DeclId names a declaration whether or not it currently exists: results
// keep DeclIds of declarations that a later version deletes, and whoever reads
// them checks against the outline of the version at hand.
//
// Classes of other languages are named the same way: the file of their script
// and a path of InnerClass steps (spec §11.1); which language a file holds is
// the snapshot's (snapshot.h).
struct DeclId {
	FileId file;
	DeclPathId path;

	bool operator==(const DeclId &p_other) const { return file == p_other.file && path == p_other.path; }
	bool operator!=(const DeclId &p_other) const { return !(*this == p_other); }
	// Within one process only (interner.h).
	bool operator<(const DeclId &p_other) const { return file != p_other.file ? file < p_other.file : path < p_other.path; }
};

struct DeclIdHash {
	size_t operator()(const DeclId &p_id) const { return size_t((uint64_t(p_id.file.index()) << 32 | p_id.path.index()) * 0x9E3779B97F4A7C15ull >> 16); }
};

// A piece of code that a declaration owns and that is checked as one unit:
// what the outline records as an initializer or a body (outline.h).
enum class BodyRole : uint8_t {
	FuncBody,
	Initializer, // Of a var or a const.
	Setter, // An inline `set(value):`.
	Getter, // An inline `get:`.
	ParamDefault, // `index` is the parameter's.
	FieldDefault, // Of a struct field.
	EnumValueExpr, // The explicit value of an enum value.
	AnnotationArgs, // Of the annotation `index` of the declaration, in source order.
};

// A body: its owner, its role and, for parameters and annotations, which one.
// Nodes inside it are named relative to it (syntax/cst.h BodyNode), so its
// results survive edits outside it (target architecture §8.1 step 4).
struct BodyId {
	DeclId owner;
	BodyRole role = BodyRole::FuncBody;
	uint32_t index = 0;

	bool operator==(const BodyId &p_other) const { return owner == p_other.owner && role == p_other.role && index == p_other.index; }
	bool operator!=(const BodyId &p_other) const { return !(*this == p_other); }
};

struct BodyIdHash {
	size_t operator()(const BodyId &p_id) const { return DeclIdHash()(p_id.owner) ^ (size_t(p_id.role) << 24) ^ p_id.index; }
};

// The project's interners, which live as long as the project service and
// are shared by every thread and every snapshot (B6b owns the one instance;
// tests make their own).
//
// Lean knows some numbers without asking (lean/Front/BuiltinNames.lean), so every table has them
// from its start: the words of the language in their order (compiler/words.gen.h), and
// then the prelude's file and its declarations (outline/decl_facts.h).
struct ProjectTables {
	ProjectTables();

	NameTable names;
	PathTable paths;
	DeclPathTable decl_paths;
};

// How a DeclId is written where it is stored or compared across processes,
// and the key by which outputs order declarations: the file's path, then each
// step as "/name#kind@ordinal" (the file class writes no step). Comparing two
// of these orders DeclIds the same way in every run, as no id does.
std::string decl_text(const ProjectTables &p_tables, DeclId p_id);

} // namespace petrichor::compiler::base
