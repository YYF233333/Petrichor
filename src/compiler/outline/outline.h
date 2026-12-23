#pragma once

// S2: a file's declaration skeleton, taken from its tree with no name
// resolution (target architecture §3 table, S2; derivation §3.3). It is what
// the global name table, declaration resolution, the engine's
// _get_global_class_name, documentation and hot-reload comparison read of a
// file without its bodies.

#include "compiler/base/decl_id.h"
#include "compiler/base/fingerprint.h"
#include "compiler/syntax/parser.h"

#include <cstdint>
#include <memory>
#include <string>
#include <vector>

namespace petrichor::compiler::outline {

inline constexpr uint32_t NONE = 0xFFFFFFFFu;

// A piece of code the outline does not look into: an initializer, a body, a
// default value, an explicit enum value, an annotation's arguments. Its node
// is the root of its subtree in the file's tree, whose node range
// [root, root + subtree_size) and token range (SyntaxTree::begin_token,
// end_token) are the code's range (cst.h BodyNode is relative to the root).
struct BodyRef {
	base::BodyId id;
	syntax::NodeIndex root = syntax::NO_NODE;
	// Of its syntax tokens (their kinds, and the text of names and literals)
	// and of its nodes (kind, slot mask, attributes, subtree size, and range
	// counted in syntax tokens from the body's first), with its role and the
	// kinds of the declarations from it up to the file class, which decide the
	// level of spec §2.7 the body starts at (the same text in a deeper inner
	// class may be cut to TooDeep sooner). No offsets, no trivia: typing
	// whitespace or a comment, or an edit above it, changes no body
	// fingerprint (target architecture §8.1). Equal fingerprints mean equal
	// subtrees, node for node, so results keyed by syntax::BodyNode carry
	// over; tests check this on random edits outside a body.
	base::Fingerprint fingerprint;
};

// A written type: the node of its syntax, or NO_NODE where none is written.
// The outline never resolves it.
struct TypeSyntax {
	syntax::NodeIndex node = syntax::NO_NODE;
};

struct Annotation {
	base::NameId name; // after `@`
	syntax::NodeIndex node = syntax::NO_NODE;
	uint32_t args_body = NONE; // index into Outline::bodies (role AnnotationArgs), NONE without arguments
};

struct Param {
	base::NameId name;
	syntax::NodeIndex node = syntax::NO_NODE;
	TypeSyntax type;
	uint32_t default_body = NONE; // index into Outline::bodies (role ParamDefault)
	bool inferred = false; // `:=`
	bool rest = false; // `...name`
	bool elided = false; // `= ...` (interface methods)
};

// What `extends` names, as written (spec §2.1, §4.1).
struct BaseSyntax {
	enum class Kind : uint8_t {
		None, // no extends: the default base is not the outline's to fill in
		Names, // `extends A.B.C`
		Path, // `extends "res://a.pet"`
	};
	Kind kind = Kind::None;
	std::vector<base::NameId> names; // Names: the dotted parts
	std::string path; // Path: the string's value, not yet made absolute
	syntax::NodeIndex node = syntax::NO_NODE; // the ExtendsClause
};

// The `##` comment that documents a declaration, by the old rules
// (navigation.cpp:330-401): a doc comment after code on the line of the
// declaration's name; otherwise the block of lines holding only doc comments
// right above the declaration's first token, annotations included. Of enum
// values on one line, the comment after them is the last one's alone, and
// the others take none (navigation.cpp:1244-1247); a payload field takes
// none. The file class's is the first such block above its first member that
// is not right above that member.
struct DocComment {
	syntax::TokenIndex first = syntax::NO_TOKEN; // DocComment tokens, inclusive
	syntax::TokenIndex last = syntax::NO_TOKEN;
};
// The text of a doc comment as documentation shows it: each line without its
// `##`, lines joined by "\n".
std::string doc_text(const syntax::TokenArray &p_tokens, const DocComment &p_doc);

enum DeclFlags : uint16_t {
	PUB = 1 << 0, // written `pub`; spec §4.2's members that count as pub are S4's
	STATIC = 1 << 1,
	ASYNC = 1 << 2,
	INFERRED = 1 << 3, // `:=`
	BODYLESS = 1 << 4, // a function without a colon: abstract, or an interface method
	// The parser has passed over something among its members, or could not read the
	// name of one, so one of them can be missing here.
	SKIPPED = 1 << 5,
	PAYLOADS = 1 << 6, // an Enum with at least one payload
};

// One declaration. Declarations are kept in one array in preorder: a class's
// members follow it, and `end` is the index past its last descendant.
struct Decl {
	base::DeclId id;
	base::DeclKind kind = base::DeclKind::FileClass;
	base::NameId name; // invalid where the source lacks it (a parse error) and for the file class
	uint32_t parent = NONE; // index in Outline::decls; NONE for the file class
	uint32_t end = 0;
	uint16_t flags = 0;
	syntax::NodeIndex node = syntax::NO_NODE;
	syntax::TokenIndex name_token = syntax::NO_TOKEN;
	TypeSyntax type; // Var, Const, Field, PayloadField; for Func the return type
	syntax::NodeIndex type_params = syntax::NO_NODE; // the list `[T, U]`; of the file class that of its `class_name`
	uint32_t first_annotation = 0, annotation_count = 0; // into Outline::annotations
	uint32_t first_param = 0, param_count = 0; // into Outline::params: Func, Signal, Setter's value
	uint32_t first_body = 0, body_count = 0; // into Outline::bodies, in source order
	uint32_t doc = NONE; // into Outline::docs
	uint32_t class_header = NONE; // into Outline::classes, for FileClass and InnerClass
	// Interface: its `extends` list (spec §2.4), into Outline::interface_bases.
	uint32_t first_base = 0, base_count = 0;
	// Var: `set = f`, `get = g` (spec §4.4); invalid when not written so.
	base::NameId setter_function, getter_function;
	// Const and Var whose initializer is exactly `preload("literal")`: the
	// literal, not yet made absolute (spec §2.1). Empty otherwise.
	std::string preload_path;
	// Of this declaration alone: its kind, name, ordinal, flags, written types, type
	// parameters, annotations with their arguments' tokens, parameters (names, types,
	// flags, whether a default is written; not the defaults themselves, which are bodies),
	// which bodies it has (roles and indices, not what they hold), a property's accessors
	// (which there are, the functions of `set = f` and `get = g`), its preload literal,
	// class header. For an EnumValue and a Field also its position among its siblings,
	// which is meaningful (implicit enum values, field order); for an Interface its
	// `extends` list. Not its children, not what its bodies hold, not its doc comment, no
	// offsets.
	base::Fingerprint shape;
};

// The header of the file class or of an inner class.
struct ClassHeader {
	uint32_t decl = NONE;
	base::NameId class_name; // the file class's `class_name`; invalid if none (and for inner classes)
	syntax::TokenIndex class_name_token = syntax::NO_TOKEN;
	BaseSyntax base;
	std::vector<TypeSyntax> implements;
	// What the engine's _get_global_class_name asks of a file (target
	// architecture §6 table: "类名、基类：S2"): with class_name and base above.
	bool is_tool = false; // @tool
	bool is_abstract = false; // @abstract
	std::string icon_path; // @icon("..."), the literal
};

// `@export_category`, `@export_group`, `@export_subgroup`: where the
// inspector starts a group (old ast.h ExportGroupDecl). It belongs to no
// declaration; its arguments are a body of the class it stands in (role
// AnnotationArgs), numbered after that class's own annotations in the order
// of the groups: with `@tool` and `@icon(...)` on the file class, its first
// group's arguments are AnnotationArgs 2.
struct ExportGroup {
	uint32_t annotation = NONE; // into Outline::annotations
	uint32_t before_decl = NONE; // the member it precedes, or NONE at the end
};

// The member names this file assigns anywhere, in any body or initializer,
// whatever the receiver (decision 2.4; review R1): the syntactic fact behind
// "a member assigned only where it is declared" (BACKLOG 0.6, node paths
// built from members). How each name is assigned is kept, so that the rule's
// wording (B4c, spec) chooses without a new outline.
struct AssignedName {
	enum Form : uint8_t {
		BARE = 1 << 0, // `m = …`
		MEMBER = 1 << 1, // `x.m = …`, `self.m = …`
		COMPOUND = 1 << 2, // with `+=` and the like
		SUBSCRIPT = 1 << 3, // `m[i] = …`, `x.m[i] = …`: m is the name before the subscripts
		// Written back by the assignment (spec §3.6: `player.last_hit.damage = 3`
		// writes back last_hit): in the target's chain, after `self.` if it
		// starts so, the root name when only members and subscripts lead from it
		// to the target (`m` of `m.f = …`, `m.f[i] = …`), and every member name
		// after the root and before the last link that is not called (`b` of
		// `a.b.c = …`, `f` of `self.m.f.g += …`). Without types the outline
		// cannot tell which are values, so it takes them all (decision 2.4):
		// taking too many only narrows fewer types.
		WRITE_BACK = 1 << 4,
	};
	base::NameId name;
	uint8_t forms = 0;
};

// A file's outline. Made from one ParsedFile; its node and token indices refer
// to the tree of the text whose fingerprint `text` is, which parse() gives
// back identically (parser.h).
//
// The outline is total: every file, whatever its errors, has one, and a
// syntax error inside a body leaves every declaration of the file in it
// (rewrite plan B1 criterion). It reports nothing: syntax errors are S1's,
// and what is wrong with the declarations (duplicates, placement of `pub` on
// a member that cannot take it, conflicts) is S3's and S4's. Duplicate names
// are kept as separate declarations with rising ordinals (base/decl_id.h).
class Outline {
public:
	base::FileId file;
	base::Fingerprint text;
	std::vector<Decl> decls; // decls[0] is the file class
	std::vector<ClassHeader> classes;
	std::vector<Annotation> annotations;
	std::vector<Param> params;
	std::vector<BodyRef> bodies;
	std::vector<DocComment> docs;
	std::vector<ExportGroup> groups;
	std::vector<TypeSyntax> interface_bases;
	// Sorted by the names' text, each name once.
	std::vector<AssignedName> assigned;

	// The four fingerprints (target architecture §3 table, S2; overview item 5).
	// Shape: every declaration's shape and every class header, in source order;
	// what S3 and S4 compare to skip a file whose declarations did not change.
	base::Fingerprint shape;
	// Of `assigned`, by the names' text: what S4 and S6 record when they used
	// the rule of AssignedName, for this file and the files of subclasses.
	base::Fingerprint assigned_fingerprint;
	// Initializers and bodies: each BodyRef's own fingerprint.

	// The declaration with this identity in this version, or NONE.
	uint32_t find(base::DeclId p_id) const;
	// The same by the number of its path (base::DeclPathId::index()).
	uint32_t find(uint32_t p_path) const;
	// The declarations directly under decls[p_decl], in source order.
	std::vector<uint32_t> children(uint32_t p_decl) const;
	const ClassHeader &file_class() const { return classes[0]; }
	size_t heap_bytes() const;

private:
	friend std::shared_ptr<const Outline> build_outline(const syntax::ParsedFile &p_file, base::ProjectTables &p_tables);
	std::vector<std::pair<base::DeclPathId, uint32_t>> index_; // sorted by path id, for find()
};

// Takes the outline of a parsed file. Interns names and declaration paths in
// `p_tables`, which is thread-safe, so outlines of different files may be
// taken on different threads at once.
std::shared_ptr<const Outline> build_outline(const syntax::ParsedFile &p_file, base::ProjectTables &p_tables);

} // namespace petrichor::compiler::outline
