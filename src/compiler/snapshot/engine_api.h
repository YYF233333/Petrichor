#pragma once

// The engine's classes as data: what the old EngineApi answered by asking
// ClassDB during analysis (src/compiler/engine_api.h; adapter
// class_db_api.cpp), copied once into a table that analysis reads without
// the engine (target architecture §7 invariant 1; derivation §3.1: generated
// per engine version, completed from ClassDB for classes other extensions
// register).
//
// Built-in value types, utility functions, global enums and constants, and
// the non-null audits stay in the tables generated at build time from the
// extension API (src/compiler/builtin_api.h, kept as it is, rewrite plan §2.2);
// this table is the part that only the running engine knows.

#include "compiler/base/fingerprint.h"

#include <cstdint>
#include <memory>
#include <string>
#include <string_view>
#include <unordered_map>
#include <vector>

namespace petrichor::compiler::snapshot {

// A type as the engine reports it: the fields of its PropertyInfo, copied
// without interpretation. The old adapter interpreted them while analysis
// ran, and asked ClassDB again on the way (class_db_api.cpp:23-62: NIL with
// NIL_IS_VARIANT is Variant, a NIL result is void, an INT with CLASS_IS_ENUM
// is the enum `class_name` names, ARRAY with ARRAY_TYPE is typed, objects are
// nullable until audited). S4 applies those rules to these fields, with no
// engine (spec §10).
struct EngineType {
	// Variant::Type, numbered as the engine numbers it
	// (thirdparty/godot-cpp/gdextension/gdextension_interface.json:39-195);
	// 0 is NIL.
	uint8_t variant = 0;
	std::string class_name; // OBJECT: the class; INT with an enum usage: "Node.ProcessMode", "Key"
	uint32_t hint = 0; // PROPERTY_HINT_*, as the engine numbers them
	std::string hint_string; // for ARRAY_TYPE, DICTIONARY_TYPE
	uint32_t usage = 0; // PROPERTY_USAGE_* bits

	bool operator==(const EngineType &p_other) const {
		return variant == p_other.variant && class_name == p_other.class_name && hint == p_other.hint && hint_string == p_other.hint_string && usage == p_other.usage;
	}
};

struct EngineParam {
	std::string name;
	EngineType type;
	std::string default_value; // as var_to_str() writes it; empty for none
};

struct EngineMethod {
	std::string name;
	std::string owner; // the class that declares it
	std::vector<EngineParam> params;
	uint32_t default_count = 0; // trailing parameters with defaults
	EngineType return_type; // NIL without NIL_IS_VARIANT for none
	bool is_vararg = false;
	bool is_static = false;
	bool is_virtual = false;
	// The hash of the signature, by which the engine finds the MethodBind; 0
	// for a method without one (old engine_api.h:29-32).
	uint32_t hash = 0;
};

struct EngineProperty {
	std::string name;
	EngineType type;
	std::string owner;
	bool writable = true;
	// The methods this language reads and writes it through (spec §10.5), and
	// the index one of a family passes them first; empty and -1 for none.
	std::string getter;
	std::string setter;
	int32_t index = -1;
};

struct EngineSignal {
	std::string name;
	std::string owner;
	std::vector<EngineParam> params;
};

struct EngineEnum {
	std::string name;
	bool is_bitfield = false;
	std::vector<std::pair<std::string, int64_t>> values;
};

struct EngineConstant {
	std::string name;
	int64_t value = 0;
	std::string enum_name; // the enum it is a value of; empty for none
};

// One class with what it declares itself; members of ancestors are found by
// walking `parent` (a loop: depth is ClassDB's, not the user's).
struct EngineClass {
	std::string name;
	std::string parent; // empty for Object
	bool can_instantiate = false;
	bool is_singleton = false; // reached by its class name, such as Input
	bool is_extension = false; // from a GDExtension, and not from the engine itself
	std::vector<EngineMethod> methods;
	std::vector<EngineProperty> properties;
	std::vector<EngineSignal> signals;
	std::vector<EngineConstant> constants;
	std::vector<EngineEnum> enums;
};

// The table. Immutable once built; shared by every snapshot of a session and
// replaced when an extension is loaded or unloaded (old: class_db_api.cpp
// cache cleared on extension change, script_compiler.cpp:255-257).
class EngineApiTable {
public:
	explicit EngineApiTable(std::vector<EngineClass> p_classes);
	// The index holds views of the classes' names: a copy would point into
	// the original. Moving keeps the vector's storage, so it is safe.
	EngineApiTable(const EngineApiTable &) = delete;
	EngineApiTable &operator=(const EngineApiTable &) = delete;
	EngineApiTable(EngineApiTable &&) = default;
	EngineApiTable &operator=(EngineApiTable &&) = default;

	// Null for a name ClassDB does not have.
	const EngineClass *find_class(std::string_view p_name) const;
	// Sorted by name: completion's class list.
	const std::vector<EngineClass> &classes() const { return classes_; }
	// Of every class's data: what results that read the table record, so a
	// new engine version or extension invalidates exactly them.
	const base::Fingerprint &fingerprint() const { return fingerprint_; }
	size_t heap_bytes() const;

private:
	std::vector<EngineClass> classes_;
	std::unordered_map<std::string_view, uint32_t> index_;
	base::Fingerprint fingerprint_;
};

} // namespace petrichor::compiler::snapshot
