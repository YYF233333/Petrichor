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
// checks first.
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
// it is the one obvious change, keeps what the code meant in GDScript, comes
// first, needs no input, and fixing all applies the fixes of one such kind.
// An automatic one changes the expression or statement reported, or the call
// or local declaration around it: the call's other int arguments, the call
// whose literal name or null argument is reported, the type written for the
// local that the reported value initializes. Two reach further. Pub writes
// pub before one declaration, which may be in another file. MemberItself, for
// a signal connected to a local declared with Callable(obj, "m") and not
// assigned again, declares the local `:= obj.m`; each connection to it gives
// that edit, which fixing all applies once (fixed_together()).
// Clang and Swift ask a fix-it on an error to be the likely one, and the
// compiler to go on as if it were applied, as assumed() says
// (clang/docs/InternalsManual.rst, "Fix-It Hints"; swift/docs/Diagnostics.md, "Fix-its").
// Each with whether it is automatic and what fixing all of the kind in a
// file is called: "Fix all '…' in file".
#define PETRICHOR_FIX_KINDS(F) \
	F(TruthTest, true, "Write the truth test") \
	F(FloatArguments, true, "Write the int arguments as float") /* Where a float is expected. */ \
	F(BothLevels, true, "Test both levels for null") /* Of a T?? or a Variant?, as GDScript's null stands for both. */ \
	F(InstanceValid, true, "Write is_instance_valid()") \
	F(Detach, true, "Write .detach()") \
	F(Pub, true, "Make it pub") \
	F(MemberItself, true, "Use the method or signal itself") /* The method or signal itself for its literal name. */ \
	F(Autoload, true, "Reach the autoload by its name") /* Its name for a literal path from the root to it. */ \
	F(PackedArray, true, "Convert to the packed array") /* The conversion of an Array where a packed array is expected. */ \
	F(ArgumentField, true, "Read the argument by its name") /* The field for a literal index of a signal's arguments. */ \
	F(ArgumentsArray, true, "Write Array() of the arguments") /* Array(r) of a signal's arguments where an Array is expected. */ \
	F(ArgumentsLocal, true, "Declare the arguments without Array") /* A local written Array for a signal's arguments, without the type, which takes them. */ \
	F(LiteralCast, true, "Write the literal without as") /* A literal for one cast to the container type its place expects. */ \
	F(OwnClass, true, "Write the class before new()") /* Class.new() for a bare new() where GDScript calls it on the class. */ \
	F(Enum, true, "Convert to the enum") /* E(x) of an int where E is expected that keeps it as it is: of the engine, which is open, or one of E's values. */ \
	F(KeyIndex, true, "Index the key") /* d[&"key"] for d.key of a Dictionary, whose key GDScript's dot names. */ \
	F(Construct, true, "Convert with T(x)") /* T(x) for `x as T` of a built-in T, which GDScript constructs. */ \
	F(NeverNone, true, "Write what the test of None gives") /* false for x == None of a built-in value, and true for !=, as GDScript's comparison with null gives. */ \
	F(GetNull, true, "Write get(k, null)") /* d.get(k, null) for d.get(k) whose value `is` tests, as GDScript's get() gives null. */ \
	F(GetNone, true, "Write get(k)") /* d.get(k) for d.get(k, null) of a typed Dictionary, whose None is GDScript's null. */ \
	F(Replacement, true, "Write the replacement") /* Color.from_rgba8() for Color8() and ClassDB.class_exists() for type_exists(), deprecated in GDScript, which calls the same. */ \
	/* The ones offered for the user to choose. */ \
	F(FloatResult, false, "Write the int arguments as float") /* float arguments where the result's type or value then changes. */ \
	F(Unwrap, false, "Write .unwrap()") \
	F(Optional, false, "Make the type T?") \
	F(ReturnNone, false, "Write return None") /* Where a function that may return None returns nothing. */ \
	F(Wildcard, false, "Write _: pass") /* `_: pass` after the branches of a match that handles some values only. */ \
	F(IntConversion, false, "Convert to int") /* int(x) of a float where GDScript converts it. */ \
	F(Async, false, "Write async func") \
	F(Await, false, "Write await") \
	F(NullPattern, false, "Match both levels of null") \
	F(Receiver, false, "Write the receiver") /* self.f() for a method that a direct call f() of a utility function's name misses. */ \
	F(GetNodeOrNull, false, "Write get_node_or_null()") /* For $X that a scene lacks and another has. */ \
	F(Late, false, "Mark it @late") /* @late for a member that must be assigned and that later code assigns. */ \
	F(StoreFirst, false, "Store it before the await") /* A setter's store of its value before the await that it waits at. */ \
	F(ByName, false, "Use it by name") /* call() or set() of a member that an Object lacks, as GDScript finds it by name. */ \
	F(Cast, false, "Write as") /* `as` where a value of a class goes as a subclass, which GDScript checks as the program runs. */ \
	F(NoConversion, false, "Write the value without as") /* The value itself for `as` to a type not a class, where GDScript keeps it as it is. */ \
	F(Untyped, false, "Declare the untyped container") /* Array or Dictionary for a variable whose literal has no element type, as GDScript holds it. */ \
	F(CheckedEnum, false, "Convert to the enum, which checks it") /* E(x) of another int where this language's enum E is expected, which checks that it is one of the values. */ \
	F(Owner, false, "Declare the owner's class") /* @owner(T) for a member of `owner` that the class of the owners the scenes give has. */ \
	F(Parent, false, "Declare the parent's class") /* @parent(T) for a member of the parent that Node lacks and the class of the parents the scenes give has. */ \
	F(Flatten, false, "Write .flatten()") /* .flatten() of a T?? where a T? goes, as GDScript's one null stands for both levels. */ \
	F(TryFrom, false, "Convert strictly with try_from()") /* T.try_from(x) for `x as T` of a built-in T, which checks more than GDScript. */ \
	F(Conversion, false, "Convert as GDScript does") /* T(x) of a built-in value where a T is written, which GDScript converts it to. */ \
	F(GuardedNode, false, "Write get_node_or_null() under has_node()") /* GetNodeOrNull where an `if` tests has_node() of the path, as GDScript then has the node. */ \
	F(RuntimeLoad, false, "Load it where it is used") /* load() for a preload that closes a cycle, where it runs after the class loads. */ \
	F(SetterParameter, false, "Type the parameter as the member") /* The member's type for the parameter of its setter, which GDScript passes what is assigned. */

#define PETRICHOR_FIX_KIND_ENUM(m_kind, m_automatic, m_name) m_kind,
enum class FixKind {
	PETRICHOR_FIX_KINDS(PETRICHOR_FIX_KIND_ENUM)
};

struct FixKindInfo {
	bool automatic;
	const char *name;
};
#define PETRICHOR_FIX_KIND_INFO(m_kind, m_automatic, m_name) { m_automatic, m_name },
inline constexpr FixKindInfo FIX_KINDS[] = { PETRICHOR_FIX_KINDS(PETRICHOR_FIX_KIND_INFO) };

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
	// GDScript converts there.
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
	// The script whose source its range is in, when a scene's check reports it;
	// empty for the script compiled.
	std::string file;
	// An error of a scene's check after which the game still runs, as a check
	// at run time reports it too: a value that a scene lacks (spec §7.5).
	// Exports and the headless build fail on it.
	bool runs = false;
	std::vector<Fix> fixes; // The automatic one first.
};

} // namespace petrichor::compiler
