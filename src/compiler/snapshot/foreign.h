#pragma once

// Classes of other languages as reflection shows them (spec §11.1, decision
// 1.4). Their names and bases are in the snapshot (snapshot.h GlobalClass,
// ScriptClassInfo) and cost nothing; their members need the engine to compile
// the script, so they are fetched on request by the calling thread, outside
// any load of this language's scripts (target architecture §7 invariants 5,
// 6), and kept by the script's content fingerprint.

#include "compiler/base/fingerprint.h"
#include "compiler/base/source.h"
#include "compiler/snapshot/engine_api.h"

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

struct ForeignSignal {
	std::string name;
	std::vector<ForeignParam> params;
};

struct ForeignConstant {
	std::string name;
	ForeignType type; // the value's type
	std::string value_text; // var_to_str() of the value
};

// The members one script declares itself; inherited ones are in its base
// script's view. C# classes show only [Export] members in the editor (spec
// §11.1 known limitation), which is the engine's to decide: this holds what
// reflection gave.
struct ForeignMembers {
	base::FileId script;
	// The script's text fingerprint when it was fetched: the view is kept by
	// it, and a script whose text changed is fetched again at the next
	// snapshot (target architecture §7 "GDScript 改动后的失效").
	base::Fingerprint source;
	// False when the engine could not compile the script (old scene_index.cpp
	// "uncompiled", 973-977); its members are then unknown, which analysis
	// reports where it needs them.
	bool compiled = true;
	std::vector<ForeignProperty> properties;
	std::vector<ForeignMethod> methods;
	std::vector<ForeignSignal> signals;
	std::vector<ForeignConstant> constants;
	// Named enums are dictionaries of constants to reflection; the engine
	// gives them as constants whose type says so.
};

} // namespace petrichor::compiler::snapshot
