#pragma once

#include "bytecode/module.h"
#include "bytecode/opcodes.h"
#include "compiler/constant.h"
#include "compiler/engine_api.h"
#include "compiler/lexer.h"
#include "compiler/types.h"

#include <memory>
#include <optional>
#include <set>
#include <string>
#include <type_traits>
#include <vector>

namespace petrichor::compiler {

template <typename T>
const T *find_named(const std::vector<T> &p_decls, const std::string &p_name) {
	for (const T &decl : p_decls) {
		if (decl.name == p_name) {
			return &decl;
		}
	}
	return nullptr;
}

template <typename T>
const T *find_named(const std::vector<const T *> &p_decls, const std::string &p_name) {
	for (const T *decl : p_decls) {
		if (decl->name == p_name) {
			return decl;
		}
	}
	return nullptr;
}

// The name token of a node the compiler made, which has none.
constexpr uint32_t NO_TOKEN = UINT32_MAX;

struct TypeRef {
	std::string name; // Empty where a syntax error left no type.
	TokenRange range;
	// Of the first part of the name; each further part of Combat.Damageable
	// is two tokens on.
	uint32_t name_token = 0;
	uint32_t optional = 0; // The ?s of `T?` (spec §3.3, §3.4) or `T??`.
	std::vector<TypeRef> args; // `Array[T]`; a function type's parameters.
	// `func(T) -> R` (spec §2.4), with its return type in `result` when written,
	// and how many of the last parameters are written `T = ...` (§3.11).
	bool is_function = false;
	bool is_async = false;
	std::vector<TypeRef> result;
	uint32_t optional_params = 0;
};

struct FuncDecl;
struct SignalDecl;
struct VarDecl;

enum class ExprKind {
	IntLiteral,
	FloatLiteral,
	StringLiteral,
	BoolLiteral,
	Name,
	Self,
	Await,
	Unary,
	Binary,
	Call,
	Member, // `base.text`
	GetNode, // `$Head/Camera`, `$"../Level"` or `%Name`; the path in `text`, such as "../Level" or "%Name".
	Cast, // `left as cast_type` (spec §5.3).
	ArrayLiteral, // `[a, b]`; the elements in `args`.
	// `{k: v}`, or `{name = v}` when `bool_value`, whose keys are names as
	// strings; each key and its value one after another in `args`.
	DictionaryLiteral,
	Subscript, // `base[right]`.
	Conditional, // `left if base else right` (spec §5.5).
	NoneLiteral, // `None`, or `null` when `op` is Null (spec §2.2).
	// `left is cast_type`, or `left is not cast_type` when `bool_value`;
	// is_instance_of() of a TYPE_* constant when `target` is GDScriptUtility.
	TypeTest,
	// `left?` (spec §8.2): the value inside the Result or the T? in `left`, or a
	// return of its Err or None from the function.
	Try,
	// `func(x): body` (spec §3.11), in `function`; the checker puts what it
	// captures, as read where it is made, in `args`.
	Lambda,
	Error, // What a syntax error left of an expression (architecture §2.1).
};

// What a name, a member access or a call refers to, decided by the checker.
enum class Target {
	None,
	TaskCancel,
	TaskDetach,
	TaskOf, // `Task.of(signal)` (spec §9.5).
	TaskDelay, // `Task.delay(seconds)`.
	TaskSettled, // `t.settled()` (spec §9.2).
	TaskAny, // `Task.any([...])`, the tasks the array literal in args[0] lists, or `Task.any(tasks)` of an Array[Task[T]] (spec §9.5).
	TaskAll, // `Task.all([...])`, likewise.
	Local,
	Member,
	SelfProperty, // A property of the engine class this class extends.
	Owner, // `owner` with @owner(T) (spec §7.3).
	ObjectProperty, // A property of an engine object.
	Field, // A member of a built-in value, such as x of Vector3.
	StructField, // A field of a struct, by its index in `index` (spec §3.6).
	StructConstructor, // `Hit(damage = 3)`, the struct being the call's type.
	// `Command.MOVE(target = p)`: the variant `index` of the call's type, an
	// enum with payloads (spec §3.7).
	VariantConstructor,
	BuiltinConstant, // Such as Vector3.UP.
	ScriptFunction,
	// A method of a class of this language on `base`, of another class or
	// another instance, or of an interface (spec §3.9, §8.1).
	ScriptMethod,
	// `callee`, a method of a struct of the class of this language at
	// `owner`, on `base` unless static (spec §3.6).
	StructMethod,
	SuperMethod,
	Noop,
	EngineMethod, // On self, or on `base` when there is one.
	BuiltinMethod,
	GetOrNone, // get(k) of a Dictionary: V?, None for a missing key (spec §3.8).
	// pop_front() or pop_back() of an untyped Array: Variant?, None only for
	// an empty one, since the engine gives null also for a null element (spec
	// §3.4, §3.8).
	PopOrNone,
	// resize() of an Array[T] whose T has a default the engine does not know,
	// boxed or a typed container (spec §3.8).
	ResizeWithDefaults,
	BuiltinConstructor,
	NewObject, // `Class.new()`, the class being the call's type.
	Utility,
	Range, // GDScript's `range(...)`, an Array[int] that `for` counts over without making.
	GDScriptUtility, // `language`, one of GDScript's own, such as len() or is_instance_of() of a Script.
	ConvertToInt,
	ConvertToFloat,
	Encode, // `Array(hits)` or `Dictionary(d)` of a container that keeps boxes (spec §3.8).
	Some, // `Some(v)`: v, as the T of the call's type T?, wrapped once (spec §3.4).
	LanguageMethod, // `language`, a method of T? or Result on `base` (spec §3.4, §3.5).
	TryFrom, // `T.try_from(v)`: Result[T, ConversionError] of the call's type (spec §5.3).
	Singleton, // An engine singleton, such as Input, by its class name.
	Autoload, // An autoload by its global name (spec §7.3).
	// The preload() of the script of a class of another language that stands
	// for its global name, which loads where it is evaluated (spec §11.1).
	ScriptOfClass,
	// A method of this language as a value (spec §3.11), named by `text`: of
	// self, or of the object in `base` unless it is self.
	MethodValue,
	EngineMethodValue, // As MethodValue, a method of an engine class.
	// A static function as a value, of the class of this language at `owner`
	// or of the engine class `owner`; `base`, when `static_on_value`, is an
	// object evaluated first (spec §3.11, §4.8).
	StaticValue,
	EngineStaticValue,
	// `Class.new` as a value (spec §3.11), of the class of this language at
	// `owner`, whose nearest _init() is `callee` if it has one.
	NewValue,
	// An instance method of a struct as a value: `callee`, of the struct in
	// `base`, declared in the class at `owner` (spec §3.11).
	StructMethodValue,
	// A signal of this object or of another, as a value; `signal` when a class
	// of this language declares it.
	SelfSignal,
	ObjectSignal,
	// Callable(object, "m") with a literal name: `index` 1 for a method of
	// this language, its method value; 0 for the engine's Callable (spec §10.4).
	NamedCallable,
	NamedSignal, // Signal(object, "s") with a literal name.
	BindArguments, // `f.bind(...)` of a function value.
	CallValue, // `f.call(...)` or `f.callv(args)` of a function value (spec §3.11, §8.1).
	EmitSignal, // `s.emit(...)` of a signal value.
	EngineConstant, // An integer constant of an engine class, or a global one, in `int_value`.
	NoneComparison, // `x == None` or `x != None`: `left` or `right` is the None literal.
	VariantEqual, // `==` or `!=` with a Variant, by the engine's operator table (spec §5.2).
	VariantMatch, // A value pattern matching a Variant, of the pattern's type first, as GDScript matches (§5.6).
	Contains, // `x in c`: the method `text` of the built-in type `owner`, has or contains, taking `param_types[0]`.
	HasMember, // `name in obj`: whether the engine finds a member by that name.
	Constant, // A constant of a class (spec §4.5), whose value is `constant`.
	EnumFromInt, // `State(x)`: the int, checked to be one of the values of the call's type (spec §3.7).
	ConstructFromVariant, // `T(v)` of a Variant: the engine's construction of the call's type (spec §3.13).
	// The script of the class of this language at `owner`, as a value (spec
	// §2.1, §4.1); `base`, when `static_on_value`, is an object evaluated first.
	ClassScript,
	// A static variable, `variable`, of the class of this language at `owner`,
	// the `index`th it declares; `base`, when `static_on_value`, is an object
	// evaluated first (spec §4.8).
	StaticVar,
};

// What a method of T? or Result gives on one side of the value it holds,
// Some or None, Ok or Err (spec §3.4, §3.5).
enum class Gives : uint8_t {
	Fail, // A program error.
	Default, // None, or the default of the result.
	Inner, // The value on that side.
	Self, // The receiver.
	Argument,
	// What the function passed returns, given the value on that side if it
	// takes one: as the method returns it, or of its type.
	Called,
	Filtered, // The receiver if the function passed says yes for the value inside, else None.
	// Those in the variant of that side, or in Some.
	WrappedInner,
	WrappedArgument,
	WrappedCalled,
};

// A function that this language implements itself: a method of T? or Result
// (spec §3.4, §3.5), as Rust's, or one of GDScript's own (§2.6).
struct LanguageFunction {
	enum class Of : uint8_t {
		Option,
		Result,
		GDScript,
	};
	enum class Id : uint8_t {
		Method,
		Len,
		Char,
		Ord,
		PrintStack,
		GetStack,
		IsInstanceOf,
	};
	const char *name;
	Of of;
	// Of a method: what it gives on Some or Ok, then on None or Err, which its
	// type follows, and its signature as completion shows it, T and E standing
	// for what the receiver holds.
	Gives sides[2] = { Gives::Fail, Gives::Fail };
	const char *takes = "";
	const char *returns = "";
	Id id = Id::Method;
};

inline constexpr LanguageFunction LANGUAGE_FUNCTIONS[] = {
	{ "unwrap", LanguageFunction::Of::Option, { Gives::Inner, Gives::Fail }, "", "T" },
	{ "expect", LanguageFunction::Of::Option, { Gives::Inner, Gives::Fail }, "message: String", "T" },
	{ "unwrap_or", LanguageFunction::Of::Option, { Gives::Inner, Gives::Argument }, "default: T", "T" },
	{ "unwrap_or_else", LanguageFunction::Of::Option, { Gives::Inner, Gives::Called }, "f: func() -> T", "T" },
	{ "map", LanguageFunction::Of::Option, { Gives::WrappedCalled, Gives::Default }, "f: func(T) -> U", "U?" },
	{ "and_then", LanguageFunction::Of::Option, { Gives::Called, Gives::Default }, "f: func(T) -> U?", "U?" },
	{ "or", LanguageFunction::Of::Option, { Gives::Self, Gives::Argument }, "other: T?", "T?" },
	{ "or_else", LanguageFunction::Of::Option, { Gives::Self, Gives::Called }, "f: func() -> T?", "T?" },
	{ "filter", LanguageFunction::Of::Option, { Gives::Filtered, Gives::Default }, "f: func(T) -> bool", "T?" },
	{ "ok_or", LanguageFunction::Of::Option, { Gives::WrappedInner, Gives::WrappedArgument }, "error: E", "Result[T, E]" },
	{ "ok_or_else", LanguageFunction::Of::Option, { Gives::WrappedInner, Gives::WrappedCalled }, "f: func() -> E", "Result[T, E]" },
	{ "flatten", LanguageFunction::Of::Option, { Gives::Inner, Gives::Default }, "", "T" }, // Of T??.
	{ "unwrap", LanguageFunction::Of::Result, { Gives::Inner, Gives::Fail }, "", "T" },
	{ "expect", LanguageFunction::Of::Result, { Gives::Inner, Gives::Fail }, "message: String", "T" },
	{ "unwrap_or", LanguageFunction::Of::Result, { Gives::Inner, Gives::Argument }, "default: T", "T" },
	{ "unwrap_or_else", LanguageFunction::Of::Result, { Gives::Inner, Gives::Called }, "f: func(E) -> T", "T" },
	{ "map", LanguageFunction::Of::Result, { Gives::WrappedCalled, Gives::WrappedInner }, "f: func(T) -> U", "Result[U, E]" },
	{ "map_err", LanguageFunction::Of::Result, { Gives::WrappedInner, Gives::WrappedCalled }, "f: func(E) -> F", "Result[T, F]" },
	{ "and_then", LanguageFunction::Of::Result, { Gives::Called, Gives::WrappedInner }, "f: func(T) -> Result[U, E]", "Result[U, E]" },
	{ "or_else", LanguageFunction::Of::Result, { Gives::WrappedInner, Gives::Called }, "f: func(E) -> Result[T, F]", "Result[T, F]" },
	{ "ok", LanguageFunction::Of::Result, { Gives::Inner, Gives::Default }, "", "T?" },
	{ "err", LanguageFunction::Of::Result, { Gives::Default, Gives::Inner }, "", "E?" },
	{ "len", LanguageFunction::Of::GDScript, {}, "", "", LanguageFunction::Id::Len },
	{ "char", LanguageFunction::Of::GDScript, {}, "", "", LanguageFunction::Id::Char },
	{ "ord", LanguageFunction::Of::GDScript, {}, "", "", LanguageFunction::Id::Ord },
	{ "print_stack", LanguageFunction::Of::GDScript, {}, "", "", LanguageFunction::Id::PrintStack },
	{ "get_stack", LanguageFunction::Of::GDScript, {}, "", "", LanguageFunction::Id::GetStack },
	{ "is_instance_of", LanguageFunction::Of::GDScript, {}, "", "", LanguageFunction::Id::IsInstanceOf },
};

inline const LanguageFunction *language_function(LanguageFunction::Of p_of, const std::string &p_name) {
	for (const LanguageFunction &function : LANGUAGE_FUNCTIONS) {
		if (function.of == p_of && p_name == function.name) {
			return &function;
		}
	}
	return nullptr;
}

struct Expr {
	ExprKind kind = ExprKind::IntLiteral;
	TokenRange range;
	uint32_t name_token = 0; // Of the name of a Name, a Member or a Call.
	uint32_t op_token = 0; // Of the operator of a Unary or a Binary, or the `if` of a Conditional.

	int64_t int_value = 0;
	bool int_overflows = false; // 9223372036854775808 without a unary minus.
	double float_value = 0.0;
	bool bool_value = false;
	std::string text; // String literal, name, called method, or node path.

	// Unary and binary operators; StringName or NodePath for a string literal
	// with its prefix (spec §2.2); Null for `null`.
	TokenKind op = TokenKind::EndOfFile;
	// The operand of a unary, a cast or a type test, the left of a binary,
	// or the value of a conditional when it holds.
	std::unique_ptr<Expr> left;
	// The right of a binary, the value of a conditional when it does not
	// hold, or the index of a subscript.
	std::unique_ptr<Expr> right;
	// What a member is read from, a method called on (null for `f()`) or a
	// subscript indexes; the condition of a conditional.
	std::unique_ptr<Expr> base;
	std::vector<std::unique_ptr<Expr>> args;
	// The name of each argument passed by name, as in `Hit(damage = 3)`, or "";
	// empty when none is.
	std::vector<std::string> arg_names;
	std::vector<uint32_t> arg_name_tokens; // Beside `arg_names`; 0 for an argument by position.
	// The members that new(...) or instantiate(...) assigns by name, after
	// the call and in the order written (spec §6.4): their names, the tokens
	// of the names, the values and, once checked, the members' types.
	std::vector<std::string> member_names;
	std::vector<uint32_t> member_name_tokens;
	std::vector<std::unique_ptr<Expr>> member_values;
	std::vector<Type> member_types;
	TypeRef cast_type;
	std::unique_ptr<FuncDecl> function; // Lambda.

	// Filled by the checker.
	Type type;
	Target target = Target::None;
	// Local, member, script function or constructor; for a script method, how
	// many of its last parameters have default values.
	int index = -1;
	// For calls: the type each argument converts to; for comparisons of T? with
	// T, the type each side converts to (spec §5.2).
	std::vector<Type> param_types;
	std::vector<int> arg_fields; // Constructions of a struct or a variant: the field each argument goes to, -1 where it names none.
	// Built-in methods, utility functions and engine methods: the engine's
	// signature, which the runtime needs to pass arguments in the right layout.
	uint32_t hash = 0;
	bool is_async = false;
	// A static method called through the name of its class or type in `owner`,
	// a script's path for a class of this language, with `base` naming it.
	bool is_static = false;
	// A static method of an engine class or a built-in type called on a value,
	// which is evaluated first and not used (spec §4.8); likewise an inner
	// class reached through a value, and what is reached through it (§4.1).
	bool static_on_value = false;
	bool is_foreign = false;
	bool awaited = false;
	bool discarded = false;
	bool is_vararg = false;
	bool is_const = true; // Built-in methods that do not change their base.
	// A built-in method or `in` through an untyped view of a container, or
	// filling a typed one from an untyped one: the elements are checked as the
	// program runs (spec §3.8).
	bool checks_elements = false;
	Type engine_return; // Variant where the engine returns a Variant.
	// Built-in methods and engine methods: the engine's parameter types; script
	// methods: all the method's parameters, also those a call leaves out.
	std::vector<Type> engine_params;
	// Engine methods bound natively: the defaults of the last parameters, as
	// var_to_str() writes them, and whether the engine hands the result over
	// with a reference, as it does a RefCounted object; for an engine
	// property, whether its getter does.
	std::vector<std::string> engine_defaults;
	bool returns_reference = false;
	// An engine property: the getter and setter it is read and written through
	// (spec §10.5), and the index that one of a family passes them first, or
	// -1. Without them it goes by name. A try_ version of an engine method: the
	// getter of the Error that the method sets, as Result[T, Error] (§10.3).
	std::optional<EngineMethod> getter;
	std::optional<EngineMethod> setter;
	int property_index = -1;
	// A property whose getter may hand out a copy of a packed array (spec §3.8):
	// one of an engine class, or one of an interface, which an engine property
	// can provide (§3.9).
	bool hands_out_copy = false;
	// Engine methods: for each argument, the range of an engine integer
	// narrower than int64 or unsigned that it goes to (spec §10.6); engine
	// properties: the range of the value their setter takes.
	std::vector<std::optional<bytecode::IntRange>> arg_ranges;
	std::optional<bytecode::IntRange> int_range;
	std::string owner; // The type a field, constant, method, signal or constructor belongs to.
	Type tested; // TypeTest and Cast: the class after is or as.
	// StaticVar; ObjectProperty: the member of a class of this language, which
	// the object holds in a slot (spec §10.5).
	const VarDecl *variable = nullptr;
	const FuncDecl *callee = nullptr; // The function of this language called or taken as a value.
	const SignalDecl *signal = nullptr;
	const LanguageFunction *language = nullptr;
	// Its value when it is a constant expression (spec §4.5); otherwise null,
	// and when that is because computing it would fail, why, and at which of
	// its parts if not at itself.
	ConstPtr constant;
	std::string constant_error;
	const Expr *constant_error_at = nullptr;
	// A constant read through a value that takes more than a name to
	// compute, as `make().N`: the constant's value, read once the value is
	// computed (spec §1.2). Such a read is no constant expression (§4.5).
	ConstPtr read_through;
};

// The tokens whose slots give a value its type, which a migration's error at
// the value is about (architecture §6.6): the name of a member read or a
// callee, not what it is read or called on nor the arguments; of an element,
// its container's.
inline TokenRange typed_by(const Expr &p_value) {
	if ((p_value.kind == ExprKind::Member || p_value.kind == ExprKind::Call) && p_value.name_token != NO_TOKEN) {
		return { p_value.name_token, p_value.name_token };
	}
	return p_value.kind == ExprKind::Subscript ? typed_by(*p_value.base) : p_value.range;
}

// Whether changing a part of the value changes a copy, written back to where
// it came from (spec §3.6): a value of a value type, or a packed array that a
// property may hand out as a copy (§3.8).
inline bool writes_back(const Expr &p_value) {
	return !is_shared(p_value.type) || (p_value.hands_out_copy && is_packed(p_value.type));
}

// The type an element of an array literal is stored as: the array's element
// type, or in an untyped array its own.
inline const Type &stored_element_type(const Expr &p_array, size_t p_index) {
	const Type &element = p_array.param_types[p_index];
	return element.kind == TypeKind::Variant ? p_array.args[p_index]->type : element;
}

enum class StmtKind {
	Var,
	Assign,
	If,
	While,
	For, // `for name in value:`, optionally `for name: Type in value:`.
	Return,
	Pass,
	Break,
	Continue,
	Breakpoint, // A break under the debugger, as at a breakpoint.
	Expression,
	Match,
	Const, // `const name = value`: a local whose value is a constant expression (spec §4.5).
	Assert, // `assert(condition, value)`, the message `value` optional (spec §8.3).
	Error, // An indented block that no statement opens, in `body`.
};

struct MatchBranch;

struct Stmt {
	StmtKind kind = StmtKind::Pass;
	TokenRange range;

	// Var, Const and For: the declared variable.
	std::string name;
	uint32_t name_token = 0;
	std::optional<TypeRef> declared_type;
	// Assign: `=` or a compound operator such as `+=`.
	TokenKind assign_op = TokenKind::Equal;

	std::unique_ptr<Expr> target;
	std::unique_ptr<Expr> value; // Initializer, assigned value, returned value, iterated value, expression, or what match matches.
	std::unique_ptr<Expr> condition;
	std::vector<std::unique_ptr<Stmt>> body;
	std::vector<std::unique_ptr<Stmt>> else_body; // `elif` becomes a nested `if` here.
	std::vector<MatchBranch> branches;

	// Filled by the checker.
	int local = -1; // Var, Const and For: the declared local; Match: the matched value.
	Type compound_result; // Assign with a compound operator: the type of `target op value`.
	Type element; // For: the type of what is iterated over, before it goes into the variable.
	bool narrows = false; // For: the variable's class extends the elements', or is theirs without `?`, so that each is checked (spec §5.7).
	// For over an object: its _iter_init(), _iter_next() and _iter_get(), each
	// called on a local without a name that holds the object, with one that
	// holds the Array or the state (spec §5.7).
	std::vector<std::unique_ptr<Expr>> iteration;
	// Match: some branch without `when` takes each value, so that the match
	// takes every path (spec §3.7, §5.6).
	bool exhaustive = false;
};

using Block = std::vector<std::unique_ptr<Stmt>>;

enum class PatternKind {
	Wildcard, // `_`
	Bind, // `var name`
	Value, // A literal, a constant expression, a name or an attribute access, compared with ==.
	// `Command.MOVE(target = var t, ..)`, `Hit(var damage)`, `Some(var x)` or
	// `None`: a variant, a struct or a built-in constructor, with patterns of
	// its fields (spec §5.6).
	Constructor,
	Array, // `[1, var x, ..]`
	Dictionary, // `{"name": var n, "hp", ..}`
};

// A pattern of match (spec §5.6); patterns that nest keep theirs in `items`.
struct Pattern {
	PatternKind kind = PatternKind::Wildcard;
	TokenRange range;
	std::string name; // Bind.
	uint32_t name_token = 0;
	// Value: the expression, which the checker makes into `value == pattern`;
	// Constructor: what names it, such as `Command.MOVE`, or None.
	std::unique_ptr<Expr> value;
	// Constructor: the patterns of its fields, each written `field = pattern`
	// with the name in `field`, or by position; Array: of its elements;
	// Dictionary: of its values, each with its `key`, `_` for a key alone.
	// `..` leaves out the rest.
	std::vector<Pattern> items;
	std::string field;
	uint32_t field_token = 0;
	std::unique_ptr<Expr> key;
	bool rest = false;
	// Filled by the checker. Bind: its local; Value: the local that holds the
	// value compared; Constructor: what it matches, `type`, and of an enum
	// with payloads the variant, of T? 0 for None and 1 for Some, with
	// `items` then one for each field in order, `_` for those left out;
	// Array and Dictionary: the container read, `type`.
	int local = -1;
	Type type;
	int variant = 0;
};

// The call that a constructor pattern reads as, such as `Vector2(1, 2)`, its
// items' values moved into it; null, and the pattern left as it is, when an
// item is no value or names a field, or `..` follows them.
inline std::unique_ptr<Expr> pattern_call(Pattern &r_pattern) {
	for (const Pattern &item : r_pattern.items) {
		if (item.kind != PatternKind::Value || !item.field.empty()) {
			return nullptr;
		}
	}
	if (r_pattern.rest) {
		return nullptr;
	}
	auto call = std::make_unique<Expr>();
	call->kind = ExprKind::Call;
	call->range = r_pattern.range;
	call->text = r_pattern.value->text;
	call->name_token = r_pattern.value->name_token;
	call->base = std::move(r_pattern.value->base);
	for (Pattern &item : r_pattern.items) {
		call->args.push_back(std::move(item.value));
	}
	r_pattern.items.clear();
	r_pattern.value.reset();
	return call;
}

struct MatchBranch {
	TokenRange range;
	std::vector<Pattern> patterns; // Separated by commas.
	std::unique_ptr<Expr> guard; // `when`.
	Block body;
};

// `@name` or `@name(args)` (spec §2.3).
struct Annotation {
	std::string name;
	TokenRange range;
	uint32_t name_token = 0;
	std::vector<std::unique_ptr<Expr>> args;
};

struct VarDecl {
	std::string name;
	TokenRange range;
	uint32_t name_token = 0;
	bool is_pub = false;
	bool is_export = false;
	bool is_onready = false; // Initialized when the node is ready (spec §6.3).
	bool is_late = false; // Assigned by later code, and checked when read (spec §6.3).
	bool is_static = false; // Of the class, not of an instance (spec §4.8).
	std::vector<Annotation> annotations;
	std::optional<TypeRef> declared_type;
	bool infers_type = false; // Written `name := value`, which GDScript types too.
	std::unique_ptr<Expr> initializer;
	// Its setter and getter, by function name (spec §4.4): `@set_x` and
	// `@get_x` for inline ones, which the parser adds to the functions.
	std::string setter;
	std::string getter;
	uint32_t accessor_token = 0; // The first token after the colon that opens them.
	uint32_t setter_token = NO_TOKEN; // Of the function's name in `set = f`.
	uint32_t getter_token = NO_TOKEN;
	// Filled by the checker.
	Type type;
	// Of a member or a static variable, checked in order, or first where a
	// parameter's default value needs it (spec §4.6).
	enum class State {
		Unchecked,
		Checking,
		Checked,
	};
	State state = State::Unchecked;
	int setter_index = -1; // In the class's functions.
	int getter_index = -1;
	bool async_setter = false; // A coroutine, which a write starts (spec §4.4).
	// Its first value as reflection shows it, when the compiler knows it: the
	// editor's default (spec §10.1).
	ConstPtr initial;
	bool must_assign = false; // A member without an initial value whose type has no default (spec §4.3, §6.2).
	int slot = -1; // As ParamDecl's.
	uint32_t hint = 0; // For the inspector: PropertyHint as the engine numbers it.
	std::string hint_string;
	std::string export_class; // As bytecode::Member's.
	std::string export_key_class;
	uint32_t usage = 0; // PropertyUsageFlags as the engine numbers them, for an export.
};

// A struct's T? field whose None is encoded as the key with null: one with a
// default other than None, which decoding would take for a missing key
// (spec §3.6, §10.1). Another T? field's None has no key.
inline bool keeps_none_key(const VarDecl &p_field) {
	return p_field.type.is_optional() && p_field.initializer && p_field.initializer->kind != ExprKind::NoneLiteral;
}

// `const NAME = value` in a class (spec §4.5).
struct ConstDecl {
	std::string name;
	TokenRange range;
	uint32_t name_token = 0;
	bool is_pub = false;
	std::optional<TypeRef> declared_type;
	std::unique_ptr<Expr> initializer;
	// Filled by the checker, which checks a constant when it is first used.
	Type type;
	ConstPtr value; // Null when the initializer has errors.
	enum class State {
		Unchecked,
		Checking,
		Checked,
	};
	State state = State::Unchecked;

	// Initialized with the name of an enum with payloads, it has no value (spec §3.7).
	bool names_payload_enum() const { return value && value->names_enum && type.kind == TypeKind::PayloadEnum; }
};

// `@export_group`, `@export_subgroup` or `@export_category`, which stand
// alone and group the exports after them in the inspector.
struct ExportGroupDecl {
	Annotation annotation;
	size_t before_member = 0;
	// Filled by the checker.
	std::string name;
	std::string prefix;
};

struct ParamDecl {
	std::string name;
	TokenRange range;
	uint32_t name_token = 0;
	std::optional<TypeRef> declared_type;
	bool infers_type = false; // Written `name := value`: typed by the value (spec §4.6).
	// `= ...` of an interface method's parameter, which the implementation's
	// default fills (spec §3.9), is an Error expression of the Ellipsis.
	std::unique_ptr<Expr> default_value;
	// `...args`, the last parameter, which takes the arguments after the
	// others as an Array (spec §4.6).
	bool is_rest = false;
	Type type; // Filled by the checker.
	int slot = -1; // Filled by the checker in a migration: the untyped slot it is (Inflows).

	bool elides_default() const { return default_value && default_value->kind == ExprKind::Error && default_value->op == TokenKind::Ellipsis; }
};

struct LocalInfo {
	std::string name;
	Type type;
	uint32_t token = NO_TOKEN; // Of its name where declared.
	ConstPtr constant; // A local constant's value (spec §4.5).
	const TypeRef *written = nullptr; // Its type as declared, if written.
	int slot = -1; // As ParamDecl's.
};

struct FuncDecl {
	std::string name;
	TokenRange range;
	uint32_t name_token = 0;
	bool is_pub = false;
	bool is_static = false;
	bool is_async = false;
	bool is_abstract = false; // @abstract, without a body (spec §4.1).
	bool has_body = true;
	// A method of a struct (spec §3.6); unless static, its first local is the
	// struct, self, which it does not change.
	bool of_struct = false;
	std::vector<Annotation> annotations; // @rpc.
	std::vector<ParamDecl> params;
	std::optional<TypeRef> return_type_ref;
	Block body;
	// The member whose setter or getter this is (spec §4.4): an inline one
	// from the parser, a named one from the checker.
	std::string accessor_of;

	// Filled by the checker.
	Type return_type = Type::of(TypeKind::Void);
	bool is_override = false;
	// Its parameters written `name := value` are typed once the members are
	// known, or before, when something needs them (spec §4.6).
	enum class Inference {
		Waiting,
		Running,
		Done,
	};
	Inference inference = Inference::Waiting;
	std::vector<LocalInfo> locals; // Parameters first.
	bytecode::Rpc rpc;
	// A lambda (spec §3.11): the local each value it captures goes in, in the
	// order of the lambda's `args`, and whether it uses self.
	bool is_lambda = false;
	std::vector<int> captures;
	bool uses_self = false;
	bool checked = false;
	// Of a class's _init: the members that must be assigned which it assigns
	// on every path that ends (spec §6.2), which other files use too.
	std::vector<std::string> assigned;
	int slot = -1; // As ParamDecl's, of what it returns.

	bool has_rest() const { return !params.empty() && params.back().is_rest; }
	// How many arguments a call passes at least.
	int required() const {
		int count = 0;
		while (count < int(params.size()) && !params[count].default_value && !params[count].is_rest) {
			count++;
		}
		return count;
	}
};

// `signal name(params)` (spec §4.7).
struct SignalDecl {
	std::string name;
	TokenRange range;
	uint32_t name_token = 0;
	bool is_pub = false;
	std::vector<ParamDecl> params;
};

inline std::vector<Type> param_types(const std::vector<ParamDecl> &p_params) {
	std::vector<Type> types;
	for (const ParamDecl &param : p_params) {
		types.push_back(param.type);
	}
	return types;
}

inline Type signal_of(const SignalDecl &p_signal) {
	std::vector<std::string> names;
	for (const ParamDecl &param : p_signal.params) {
		names.push_back(param.name);
	}
	return Type::signal(param_types(p_signal.params), names);
}

// `var name: T` in an interface, `@readonly` when it need only be readable
// (spec §3.9).
struct InterfaceProperty {
	std::string name;
	TokenRange range;
	uint32_t name_token = 0;
	TypeRef type_ref;
	bool is_readonly = false;
	Type type; // Filled by the checker.
};

// `struct Name:` with its fields (spec §3.6), whose initializers are their
// default values, and its methods. A method is named after the struct,
// `Hit.total`, as it goes among the class's functions; an instance method
// takes the struct as its first local, `self`.
struct StructDecl {
	std::string name;
	TokenRange range;
	uint32_t name_token = 0;
	bool is_pub = false;
	std::vector<VarDecl> fields;
	std::vector<FuncDecl> methods;

	const FuncDecl *find_method(const std::string &p_name) const {
		for (const FuncDecl &method : methods) {
			if (method.name.size() == name.size() + 1 + p_name.size() && method.name.compare(name.size() + 1, std::string::npos, p_name) == 0) {
				return &method;
			}
		}
		return nullptr;
	}

	bool has_default() const {
		for (const VarDecl &field : fields) {
			if (!field.initializer) {
				return false;
			}
		}
		return true;
	}
};

// The declaration of ConversionError (spec §5.3): `message: String`.
inline const StructDecl &conversion_error_decl() {
	static const StructDecl decl = [] {
		StructDecl result;
		result.name = "ConversionError";
		result.is_pub = true;
		VarDecl message;
		message.name = "message";
		message.type = Type::of(TypeKind::String);
		result.fields.push_back(std::move(message));
		return result;
	}();
	return decl;
}

// A value of an enum, with the value written for it, if any, or a variant
// with the fields of its payload, `MOVE(target: Vector3)` (spec §3.7).
struct EnumValueDecl {
	std::string name;
	TokenRange range;
	uint32_t name_token = 0;
	std::unique_ptr<Expr> value;
	std::vector<VarDecl> fields;
};

// `enum Name { A, B = 2 }`, or an unnamed one, whose values are int constants
// of the class; or one with payloads, `enum Command { IDLE, MOVE(target:
// Vector3) }` (spec §3.7).
struct EnumDecl {
	std::string name; // Empty when unnamed.
	TokenRange range;
	uint32_t name_token = 0;
	bool is_pub = false;
	bool has_payloads = false; // Some variant has fields.
	std::vector<EnumValueDecl> values;
	// Filled by the checker when the enum is first needed.
	enum class State {
		Unchecked,
		Checking,
		Checked,
	};
	State state = State::Unchecked;
	std::string script; // That declares it.
	Type type; // A named enum's, which shares `numbers`; int for an unnamed one.
	std::shared_ptr<EnumValues> numbers; // Filled as `constants` are.
	std::vector<ConstPtr> constants; // Each value's, typed as `type`.
	ConstPtr dictionary; // A named enum's name as a value: its names and values.

	int find(const std::string &p_name) const {
		for (size_t i = 0; i < values.size(); i++) {
			if (values[i].name == p_name) {
				return int(i);
			}
		}
		return -1;
	}
};

using VariantFields = std::vector<std::pair<std::string, Type>>;

inline VariantFields variant_fields(const Type &p_type, size_t p_index, const EnumDecl *p_decl) {
	if (p_type.is_result()) {
		return { { p_index == 0 ? "value" : "error", p_type.args[p_index] } };
	}
	if (p_type.is_settled()) {
		if (p_index == 1) {
			return { { "reason", Type::cancel_reason() } };
		}
		return p_type.args[0].kind == TypeKind::Void ? VariantFields{} : VariantFields{ { "value", p_type.args[0] } };
	}
	VariantFields fields;
	if (p_decl && p_index < p_decl->values.size()) {
		for (const VarDecl &field : p_decl->values[p_index].fields) {
			fields.emplace_back(field.name, field.type);
		}
	}
	return fields;
}

// `interface Name:` with the signatures of its methods and its properties (spec §3.9).
struct InterfaceDecl {
	std::string name;
	TokenRange range;
	uint32_t name_token = 0;
	bool is_pub = false;
	std::vector<TypeRef> extends;
	std::vector<FuncDecl> methods; // Without bodies.
	std::vector<InterfaceProperty> properties;
	std::vector<SignalDecl> signals;
	// Filled by the checker: the interfaces it extends.
	std::vector<Type> parents;
};

// The path of an inner class is its file's followed by "::" and the names of
// the classes down to it, as structs and interfaces are named (spec §2.1).
inline std::string script_file(const std::string &p_path) {
	return p_path.substr(0, p_path.find("::"));
}

// A class of this language, by its path: a script's, or an inner class's,
// which the tests' unnamed file has too (spec §2.1).
inline bool is_script_path(const std::string &p_path) {
	const std::string file = script_file(p_path);
	return file.empty() ? !p_path.empty() : file.size() > 4 && file.compare(file.size() - 4, 4, ".pet") == 0;
}

// "res://a/./b/../c" as "res://a/c", as the engine's String::simplify_path()
// leaves it, so that a path matches the one the project knows the file by.
inline std::string simplify_path(const std::string &p_path) {
	const std::string scheme = "res://";
	const bool rooted = p_path.rfind(scheme, 0) == 0;
	const std::string rest = rooted ? p_path.substr(scheme.size()) : p_path;
	std::vector<std::string> parts;
	for (size_t start = 0; start <= rest.size();) {
		size_t end = rest.find('/', start);
		if (end == std::string::npos) {
			end = rest.size();
		}
		const std::string part = rest.substr(start, end - start);
		if (part == "..") {
			if (!parts.empty()) {
				parts.pop_back();
			}
		} else if (!part.empty() && part != ".") {
			parts.push_back(part);
		}
		start = end + 1;
	}
	std::string result = rooted ? scheme : std::string();
	for (size_t i = 0; i < parts.size(); i++) {
		result += (i > 0 ? "/" : "") + parts[i];
	}
	return result;
}

// A path as a file at `p_from` names it: from its directory when it is
// relative; a uid:// path as written.
inline std::string resolved_path(const std::string &p_path, const std::string &p_from) {
	if (p_path.rfind("uid://", 0) == 0) {
		return p_path;
	}
	return simplify_path(p_path.rfind("res://", 0) == 0 ? p_path : p_from.substr(0, p_from.find_last_of('/') + 1) + p_path);
}

struct ClassDecl {
	std::shared_ptr<const SourceFile> source; // What the token indices of its nodes refer to.
	// An inner class's name, declared in the class that encloses it (spec
	// §2.1, §4.1); empty for the file's class.
	std::string name;
	uint32_t name_token = NO_TOKEN;
	bool is_pub = false;
	TokenRange range;
	std::string class_name;
	uint32_t class_name_token = NO_TOKEN;
	std::string icon; // @icon("…") on the file's class.
	bool is_abstract = false; // @abstract (spec §4.1).
	std::string extends = "RefCounted";
	bool extends_path = false;
	std::string path;
	std::string native_base;
	std::string base_script;
	const ClassDecl *base = nullptr;
	// Checked declaration views; their owners live through lowering.
	std::vector<const VarDecl *> all_members;
	std::vector<const VarDecl *> all_static_vars; // With those it inherits, first.
	std::vector<const ConstDecl *> all_constants;
	std::vector<const FuncDecl *> all_functions;
	std::vector<const SignalDecl *> all_signals;
	uint32_t extends_token = NO_TOKEN; // The base's name or path, if written.
	std::vector<TypeRef> implements;
	std::optional<TypeRef> owner_ref; // @owner(T) (spec §7.3).
	Type owner_type; // Filled by the checker.
	std::optional<TypeRef> parent_ref; // @parent(T) (spec §7.3).
	Type parent_type; // Filled by the checker.
	std::vector<std::unique_ptr<ClassDecl>> classes; // Its inner classes.
	std::vector<InterfaceDecl> interfaces;
	std::vector<StructDecl> structs;
	std::vector<EnumDecl> enums;
	std::vector<const EnumDecl *> all_enums; // With those it inherits; filled by the checker.
	std::vector<Type> implemented; // Filled by the checker.
	std::vector<const FuncDecl *> interface_methods; // Filled by the checker: the methods of `implemented`.
	// Filled by the checker: the interfaces of `implemented` it or a base has
	// errors in implementing, with the file and line of their `implements`,
	// which other files report where they use the class as one (architecture
	// §2.1).
	std::vector<std::pair<Type, std::pair<std::string, int>>> implemented_with_errors;
	bool is_node = false; // Filled by the checker: it extends Node, and becomes ready.
	// Filled by the checker: its declarations were checked, whether or not
	// some have errors, as they are not when its base cannot be read.
	bool declared = false;
	std::vector<ConstDecl> constants;
	std::vector<VarDecl> members;
	std::vector<VarDecl> static_vars; // In declaration order (spec §4.8).
	bool static_unload = false; // @static_unload on the file's class.
	bool is_tool = false; // @tool on the file, which its inner classes share (spec §12.6).
	std::vector<FuncDecl> functions;
	std::vector<SignalDecl> signals;
	std::vector<ExportGroupDecl> groups;
	// @warning_ignore, @warning_ignore_start and @warning_ignore_restore,
	// wherever they are.
	std::vector<Annotation> warning_ignores;

	const StructDecl *find_struct(const std::string &p_name) const {
		return find_named(structs, p_name);
	}

	const EnumDecl *find_enum(const std::string &p_name) const {
		const EnumDecl *own = find_named(enums, p_name);
		return own ? own : find_named(all_enums, p_name);
	}

	const ClassDecl *find_class(const std::string &p_name) const {
		for (const std::unique_ptr<ClassDecl> &decl : classes) {
			if (decl->name == p_name) {
				return decl.get();
			}
		}
		return nullptr;
	}
};

template <typename T>
bool is_own(const T &p_decl, const std::vector<T> &p_own) {
	for (const T &decl : p_own) {
		if (&decl == &p_decl) {
			return true;
		}
	}
	return false;
}

template <typename T>
const ClassDecl &declaring(const ClassDecl &p_class, const T &p_decl, std::vector<T> ClassDecl::*p_own) {
	for (const ClassDecl *owner = &p_class; owner; owner = owner->base) {
		if (is_own(p_decl, owner->*p_own)) {
			return *owner;
		}
	}
	return p_class;
}

// Calls `p_fn` on each direct child AST node of `p_node`, in source order
// within each list. If `p_fn` accepts a second `bool` argument, it is true for
// the first node of each separately stored sibling list.
template <typename Node, typename Fn>
void for_each_child(const Node &p_node, Fn &&p_fn) {
	bool group = true;
	const auto emit = [&](const auto &p_child) {
		if constexpr (std::is_invocable_v<Fn, decltype(p_child), bool>) {
			p_fn(p_child, group);
		} else {
			p_fn(p_child);
		}
		group = false;
	};
	const auto opt = [&](const auto &...p_ptrs) {
		((p_ptrs ? void(emit(*p_ptrs)) : void()), ...);
	};
	const auto list = [&](const auto &...p_vecs) {
		(
				[&](const auto &p_vec) {
					for (const auto &item : p_vec) {
						emit(item);
					}
				}(p_vecs),
				...);
	};
	const auto separate = [&](const auto &...p_vecs) {
		(
				[&](const auto &p_vec) {
					group = true;
					list(p_vec);
				}(p_vecs),
				...);
	};
	const auto ptrs = [&](const auto &...p_vecs) {
		(
				[&](const auto &p_vec) {
					for (const auto &ptr : p_vec) {
						if (ptr) {
							emit(*ptr);
						}
					}
				}(p_vecs),
				...);
	};
	if constexpr (std::is_same_v<Node, TypeRef>) {
		list(p_node.args, p_node.result);
	} else if constexpr (std::is_same_v<Node, Expr>) {
		if (p_node.kind == ExprKind::Conditional) {
			opt(p_node.left, p_node.base, p_node.right);
		} else if (p_node.kind == ExprKind::Cast || p_node.kind == ExprKind::TypeTest) {
			opt(p_node.left);
			emit(p_node.cast_type);
		} else {
			opt(p_node.base, p_node.left, p_node.right);
			ptrs(p_node.args, p_node.member_values);
			opt(p_node.function);
		}
	} else if constexpr (std::is_same_v<Node, Pattern>) {
		opt(p_node.key, p_node.value);
		list(p_node.items);
	} else if constexpr (std::is_same_v<Node, MatchBranch>) {
		list(p_node.patterns);
		opt(p_node.guard);
		ptrs(p_node.body);
	} else if constexpr (std::is_same_v<Node, Stmt>) {
		opt(p_node.declared_type, p_node.target, p_node.condition, p_node.value);
		ptrs(p_node.body, p_node.else_body);
		list(p_node.branches);
	} else if constexpr (std::is_same_v<Node, Annotation>) {
		ptrs(p_node.args);
	} else if constexpr (std::is_same_v<Node, VarDecl>) {
		list(p_node.annotations);
		opt(p_node.declared_type, p_node.initializer);
	} else if constexpr (std::is_same_v<Node, ConstDecl>) {
		opt(p_node.declared_type, p_node.initializer);
	} else if constexpr (std::is_same_v<Node, ParamDecl>) {
		opt(p_node.declared_type, p_node.default_value);
	} else if constexpr (std::is_same_v<Node, FuncDecl>) {
		list(p_node.annotations, p_node.params);
		opt(p_node.return_type_ref);
		ptrs(p_node.body);
	} else if constexpr (std::is_same_v<Node, SignalDecl>) {
		list(p_node.params);
	} else if constexpr (std::is_same_v<Node, InterfaceProperty>) {
		emit(p_node.type_ref);
	} else if constexpr (std::is_same_v<Node, StructDecl>) {
		separate(p_node.fields, p_node.methods);
	} else if constexpr (std::is_same_v<Node, EnumValueDecl>) {
		opt(p_node.value);
		list(p_node.fields);
	} else if constexpr (std::is_same_v<Node, EnumDecl>) {
		list(p_node.values);
	} else if constexpr (std::is_same_v<Node, InterfaceDecl>) {
		separate(p_node.extends, p_node.properties, p_node.methods, p_node.signals);
	} else if constexpr (std::is_same_v<Node, ClassDecl>) {
		opt(p_node.owner_ref);
		group = true; // The two annotations come in either order.
		opt(p_node.parent_ref);
		separate(p_node.implements);
		group = true;
		for (const ExportGroupDecl &decl : p_node.groups) {
			emit(decl.annotation);
		}
		separate(p_node.warning_ignores, p_node.members, p_node.static_vars, p_node.constants, p_node.functions, p_node.signals, p_node.structs, p_node.enums, p_node.interfaces);
		group = true;
		ptrs(p_node.classes);
	}
}

// Calls `p_fn` on each node of type `T` in `p_node`, itself included, each
// before its children, which come in for_each_child()'s order.
template <typename T, typename Node, typename Fn>
void for_each_in(const Node &p_node, Fn &&p_fn) {
	if constexpr (std::is_same_v<Node, T>) {
		p_fn(p_node);
	}
	for_each_child(p_node, [&](const auto &p_child) { for_each_in<T>(p_child, p_fn); });
}

// The name of a script's file without its folders, which names a class
// without class_name.
inline std::string file_name(const std::string &p_path) {
	return p_path.substr(p_path.find_last_of('/') + 1);
}

// The class name used in messages and types, `p_file` being the header of
// its file, if read: class_name, or the file's name, followed by the names of
// the inner classes down to it, as Player.Shot. Program errors name classes
// so too (class_label() of the runtime).
inline std::string class_display_name(const ClassDecl *p_file, const std::string &p_path) {
	std::string name = p_file && !p_file->class_name.empty() ? p_file->class_name : file_name(script_file(p_path));
	for (size_t at = p_path.find("::"); at != std::string::npos;) {
		const size_t next = p_path.find("::", at + 2);
		name += "." + p_path.substr(at + 2, next == std::string::npos ? next : next - at - 2);
		at = next;
	}
	return name;
}

// The names that the file's expressions read, as names, members or callees.
// A constant among them is used as a value (spec §2.1), also where another
// declaration of that name hides it.
inline std::set<std::string> names_read(const ClassDecl &p_file) {
	std::set<std::string> names;
	for_each_in<Expr>(p_file, [&](const Expr &p_expr) {
		if (p_expr.kind == ExprKind::Name || p_expr.kind == ExprKind::Member || p_expr.kind == ExprKind::Call) {
			names.insert(p_expr.text);
		}
	});
	return names;
}

// Whether a constant of a class of the file whose names_read() are `p_read`,
// which holds a script's preload when `p_script`, names a script that loading
// the file does not load (spec §2.1): it appears only in types and is not
// pub, which other files and GDScript read.
inline bool type_only(const ConstDecl &p_constant, const std::set<std::string> &p_read, bool p_script) {
	return p_script && !p_constant.is_pub && !p_read.count(p_constant.name);
}

} // namespace petrichor::compiler
