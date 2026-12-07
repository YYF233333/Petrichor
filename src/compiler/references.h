#pragma once

#include "compiler/project_api.h"

#include <charconv>
#include <cstdint>
#include <optional>
#include <string>
#include <tuple>
#include <vector>

namespace petrichor::compiler {

// What a name refers to, the same in every file (architecture §2.1).
struct DeclId {
	enum class Kind {
		// A class of this language by its path; with a name, one of its
		// members, "Hit.damage" for a field of a struct and "Damageable.take"
		// for a member of an interface.
		Script,
		Foreign, // The same of a class of another language, such as GDScript.
		// An engine class or built-in type; with a name, one of its members.
		// Utility functions belong to "@GlobalScope", GDScript's own
		// constants and functions to "@GDScript".
		Engine,
		Language, // A member of a type of this language, such as unwrap of T?.
		Local, // A local or a parameter: the file's path and the offset of its declaration.
		Node, // A node: the scene's path and the node's path.
		Autoload, // By its global name.
		Unresolved, // A name nothing was found for.
	};

	Kind kind = Kind::Unresolved;
	std::string scope;
	std::string name;

	bool operator==(const DeclId &p_other) const {
		return kind == p_other.kind && scope == p_other.scope && name == p_other.name;
	}
	bool operator!=(const DeclId &p_other) const { return !(*this == p_other); }
	bool operator<(const DeclId &p_other) const {
		return std::tie(kind, scope, name) < std::tie(p_other.kind, p_other.scope, p_other.name);
	}
	uint32_t local_offset() const {
		uint32_t offset = 0;
		std::from_chars(name.data(), name.data() + name.size(), offset);
		return offset;
	}
};

// What a declaration declares, as the editor's lookup tells them apart
// (core/object/script_language.h:365-377): a struct or an interface is a
// class, a field a property, and a value of an enum a constant.
enum class SymbolKind {
	Class,
	Constant,
	Property,
	Method,
	Signal,
	Enum,
	Local,
	LocalConstant,
};

// Where a name is resolved, recorded by the checker for the file it checks
// (architecture §2.1).
struct Reference {
	DeclId target;
	std::optional<SymbolKind> declares; // For a declaration: what it declares.
	// For a declaration that overrides or implements another: that one.
	std::optional<DeclId> overrides;
	std::string type; // For the declaration of a local: its type, which hover shows.
	// The name's bytes in the source, or none for a reference in a scene.
	uint32_t begin = 0;
	uint32_t end = 0;
	// In the check of a scene or a resource file (spec §7.5, §7.7,
	// architecture §2.1, §6.4): the file's path, the node's path, and the
	// resource, stored property key, signal connection or named member.
	std::string scene;
	std::string node;
	std::string resource;
	std::string property;
	SceneConnection connection;
	SceneNamedMember named;
	// For a field of a struct or a variant of an enum in the value stored for
	// `property`: the indices down to the String that names it, as SceneValue
	// lists the items of each Array and Dictionary.
	std::vector<int> value_path;
};

} // namespace petrichor::compiler
