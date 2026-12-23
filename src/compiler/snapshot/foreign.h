#pragma once

// Classes of other languages as reflection shows them (spec §11.1, decision
// 1.4). Their names and bases are in the snapshot (snapshot.h GlobalClass,
// ScriptClassInfo) and cost nothing; their members need the engine to compile
// the script, so they are fetched on request by the calling thread, outside
// any load of this language's scripts (target architecture §7 invariants 5,
// 6), and kept by the version of all such scripts (ForeignMembersRequest).

#include "compiler/base/fingerprint.h"
#include "compiler/base/source.h"
#include "compiler/snapshot/engine_api.h"

#include <cstdint>
#include <optional>
#include <string>
#include <vector>

namespace petrichor::compiler::snapshot {

// A type of a member of another language's class: the PropertyInfo the
// engine's reflection gives (old scene_index.cpp:978-1039), as EngineType
// holds it; for an object of a script class, `class_name` is what the engine
// put there (a global class name), which S4 maps back to the class (old
// localized(), checker.cpp:1023-1043). How these become types (objects as T?,
// untyped as Variant, spec §11.1; decision 2.9) is S4's and S6's.
using ForeignType = EngineType;

struct ForeignParam {
	std::string name;
	ForeignType type;
	bool has_default = false;
};

struct ForeignMethod {
	std::string name;
	std::vector<ForeignParam> params;
	ForeignType return_type;
	bool is_static = false;
	bool is_vararg = false;
};

struct ForeignProperty {
	std::string name;
	ForeignType type;
};

// Without the parameters that it declares: the engine delivers whatever is emitted (engine
// 6b1d992 core/object/object.cpp:1256).
struct ForeignSignal {
	std::string name;
};

struct ForeignConstant {
	std::string name;
	ForeignType type; // the value's type; an object has a class_name unless the value is null
	std::optional<int64_t> number; // the value of an int
};

// The members one script declares itself; inherited ones are in its base
// script's view. C# classes show only [Export] members in the editor (spec
// §11.1 known limitation), which is the engine's to decide: this holds what
// reflection gave.
struct ForeignMembers {
	base::FileId script;
	base::Fingerprint source; // as in the request
	// What the loaded script itself extends. The snapshot can lack a script in between: the
	// editor's file system names the nearest global or engine class (engine 6b1d992
	// modules/gdscript/gdscript.cpp:2762). Invalid and empty for a script that is not loaded.
	base::FileId base_script;
	std::string native_base;
	bool is_abstract = false;
	// Whether what is in none of the lists is not there. False when the engine could not
	// compile the script, and for C#, whose scripts list only their exported properties in the
	// editor (modules/mono/csharp_script.cpp:2960).
	bool complete = false;
	// Static ones too.
	std::vector<ForeignProperty> properties;
	std::vector<ForeignMethod> methods;
	std::vector<ForeignSignal> signals;
	std::vector<ForeignConstant> constants;
	// A named enum is a constant Dictionary here, and an inner class a constant script.
};

} // namespace petrichor::compiler::snapshot
