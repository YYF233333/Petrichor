#pragma once

#include <cstddef>
#include <cstdint>
#include <string>
#include <vector>

namespace petrichor::compiler {

enum class Severity {
	Error,
	Warning,
	Hint,
};

// A change to a file that names the text it replaces, which whoever applies it
// checks first (architecture §2.1).
struct CheckedEdit {
	uint32_t begin = 0;
	uint32_t end = 0;
	std::string old_text;
	std::string new_text;
};

// The text with the edits applied, which are in order and apart.
inline std::string applied(const std::string &p_text, const std::vector<CheckedEdit> &p_edits) {
	std::string result;
	uint32_t done = 0;
	for (const CheckedEdit &edit : p_edits) {
		result += p_text.substr(done, edit.begin - done) + edit.new_text;
		done = edit.end;
	}
	return result + p_text.substr(done);
}

// What a quick fix (spec §13.2) does, which decides whether it is automatic:
// it keeps what the code meant in GDScript, comes first, needs no input,
// and fixing all applies the fixes of one such kind (architecture §2.1).
enum class FixKind {
	TruthTest,
	FloatArguments, // Where a float is expected.
	BothLevels, // Of a T?? or a Variant?, as GDScript's null stands for both.
	InstanceValid,
	Detach,
	Pub,
	MemberItself, // The method or signal itself for its literal name.
	Autoload, // Its name for a literal path from the root to it.
	PackedArray, // The conversion of an Array where a packed array is expected.
	ArgumentField, // The field for a literal index of a signal's arguments.
	ArgumentsArray, // Array(r) of a signal's arguments where an Array is expected.
	ArgumentsLocal, // A local written Array for a signal's arguments, without the type, which takes them.
	LiteralCast, // A literal for one cast to the container type its place expects.
	OwnClass, // Class.new() for a bare new() where GDScript calls it on the class.
	Enum, // E(x) of an int where E is expected that keeps it as it is: of the engine, which is open, or one of E's values.
	KeyIndex, // d[&"key"] for d.key of a Dictionary, whose key GDScript's dot names.
	Construct, // T(x) for `x as T` of a built-in T, which GDScript constructs.
	NeverNone, // false for x == None of a built-in value, and true for !=, as GDScript's comparison with null gives.
	GetNull, // d.get(k, null) for d.get(k) whose value `is` tests, as GDScript's get() gives null.
	GetNone, // d.get(k) for d.get(k, null) of a typed Dictionary, whose None is GDScript's null.
	// The ones offered for the user to choose.
	FloatResult, // float arguments where the result's type or value then changes.
	Unwrap,
	Optional,
	ReturnNone, // Where a function that may return None returns nothing.
	Wildcard, // `_: pass` after the branches of a match that handles some values only.
	IntConversion, // int(x) of a float where GDScript converts it.
	Async,
	Await,
	NullPattern,
	Receiver, // self.f() for a method that a direct call f() of a utility function's name misses.
	GetNodeOrNull, // For $X that a scene lacks and another has.
	Late, // @late for a member that must be assigned and that later code assigns.
	StoreFirst, // A setter's store of its value before the await that it waits at.
	ByName, // call() or set() of a member that an Object lacks, as GDScript finds it by name.
	Cast, // `as` where a value of a class goes as a subclass, which GDScript checks as the program runs.
	NoConversion, // The value itself for `as` to a type not a class, where GDScript keeps it as it is.
	Untyped, // Array or Dictionary for a variable whose literal has no element type, as GDScript holds it.
	CheckedEnum, // E(x) of another int where this language's enum E is expected, which checks that it is one of the values.
	Owner, // @owner(T) for a member of `owner` that the class of the owners the scenes give has.
	Parent, // @parent(T) for a member of the parent that Node lacks and the class of the parents the scenes give has.
	Flatten, // .flatten() of a T?? where a T? goes, as GDScript's one null stands for both levels.
	TryFrom, // T.try_from(x) for `x as T` of a built-in T, which checks more than GDScript.
	Conversion, // T(x) of a built-in value where a T is written, which GDScript converts it to.
	GuardedNode, // GetNodeOrNull where an `if` tests has_node() of the path, as GDScript then has the node.
	RuntimeLoad, // load() for a preload that closes a cycle, where it runs after the class loads.
	SetterParameter, // The member's type for the parameter of its setter, which GDScript passes what is assigned.
};

// What fixing all of a kind in a file is called: "Fix all '…' in file".
struct FixKindInfo {
	bool automatic;
	const char *name;
};
inline constexpr FixKindInfo FIX_KINDS[] = {
	{ true, "Write the truth test" },
	{ true, "Write the int arguments as float" },
	{ true, "Test both levels for null" },
	{ true, "Write is_instance_valid()" },
	{ true, "Write .detach()" },
	{ true, "Make it pub" },
	{ true, "Use the method or signal itself" },
	{ true, "Reach the autoload by its name" },
	{ true, "Convert to the packed array" },
	{ true, "Read the argument by its name" },
	{ true, "Write Array() of the arguments" },
	{ true, "Declare the arguments without Array" },
	{ true, "Write the literal without as" },
	{ true, "Write the class before new()" },
	{ true, "Convert to the enum" },
	{ true, "Index the key" },
	{ true, "Convert with T(x)" },
	{ true, "Write what the test of None gives" },
	{ true, "Write get(k, null)" },
	{ true, "Write get(k)" },
	{ false, "Write the int arguments as float" },
	{ false, "Write .unwrap()" },
	{ false, "Make the type T?" },
	{ false, "Write return None" },
	{ false, "Write _: pass" },
	{ false, "Convert to int" },
	{ false, "Write async func" },
	{ false, "Write await" },
	{ false, "Match both levels of null" },
	{ false, "Write the receiver" },
	{ false, "Write get_node_or_null()" },
	{ false, "Mark it @late" },
	{ false, "Store it before the await" },
	{ false, "Use it by name" },
	{ false, "Write as" },
	{ false, "Write the value without as" },
	{ false, "Declare the untyped container" },
	{ false, "Convert to the enum, which checks it" },
	{ false, "Declare the owner's class" },
	{ false, "Declare the parent's class" },
	{ false, "Write .flatten()" },
	{ false, "Convert strictly with try_from()" },
	{ false, "Convert as GDScript does" },
	{ false, "Write get_node_or_null() under has_node()" },
	{ false, "Load it where it is used" },
	{ false, "Type the parameter as the member" },
};
static_assert(sizeof(FIX_KINDS) / sizeof(FIX_KINDS[0]) == size_t(FixKind::SetterParameter) + 1);

// A quick fix of a diagnostic, named by `title`.
struct Fix {
	std::string title;
	FixKind kind;
	struct Edit {
		std::string file; // The script it changes; empty for the one of the diagnostic's range.
		CheckedEdit change;
	};
	std::vector<Edit> edits;

	bool automatic() const { return FIX_KINDS[size_t(kind)].automatic; }
	// Whether the check goes on as if it were applied and a migration applies
	// it: an automatic one, or int(x) and T(x) of another built-in value, as
	// GDScript converts there (architecture §2.1).
	bool assumed() const { return automatic() || kind == FixKind::IntConversion || kind == FixKind::Conversion; }
};

// A compile error, a warning or a hint (spec §1.4), over a byte range of the
// source. compile() adds the line and column of its start, from 1, columns
// in code points.
struct Diagnostic {
	uint32_t begin = 0;
	uint32_t end = 0;
	std::string message;
	int line = 0;
	int column = 0;
	Severity severity = Severity::Error;
	std::string warning; // A warning's or a hint's name, which @warning_ignore takes (spec §2.3).
	// An error in how a scene uses the script is also marked on the node of
	// that scene that has it (spec §7, §13.2), by its path from the root.
	std::string scene;
	std::string node;
	// The script whose source its range is in, when a scene's check reports it
	// (architecture §6.4); empty for the script compiled.
	std::string file;
	// An error of a scene's check after which the game still runs, as a check
	// at run time reports it too: a value that a scene lacks (spec §7.5).
	// Exports and the headless build fail on it.
	bool runs = false;
	std::vector<Fix> fixes; // The automatic one first.
};

} // namespace petrichor::compiler
