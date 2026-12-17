#pragma once

#include <cstddef>
#include <cstdint>
#include <type_traits>

namespace petrichor::bytecode {

// Every instruction is an opcode word followed by operand words. Operands are
// byte offsets into the frame (or into the instance, for members), indices
// into the module's tables, or immediate values; an operand named `type` is an
// index into the type table. A field of a struct in a slot is a slot of its
// own at the struct's offset plus the field's (module.h). The list is the
// single definition from which the compiler emits and the virtual machine
// dispatches.
//
// A specializer of generics is to rewrite operands and tables only, never
// choose or insert instructions. So byte offsets are emit's alone, the code
// before it reaching a field by register and field index (lower's field views
// and member and static layouts do not yet), and an operation on values acts
// by its `type` operand (not yet SOME and BOX, which the compiler emits or not
// by the type).
//
// X(name, emit_schema, verify_schema, effects); an emit_schema of "*" marks a call:
// `target, dst, base, argc` followed by argc (type, offset) pairs. dst and
// base are NO_SLOT when there is none; a base of NO_SLOT on CALL_ENGINE means
// self, unless the call is of a static method. CALL_METHOD calls a method of a
// class of this language on the object in base (spec §8.1), or a static one
// with no base, with the arguments and the result in their slots' own layout.
// CALL_VALUE calls the function value in base with the signature of a method
// call, whose method is "call", or "callv" with the Array of the arguments as
// its one argument; a program error in the function aborts the caller (spec
// §8.1). MAKE_LAMBDA has this form too: the lambda's function, the Callable it
// makes, no base, and the values it captures, each of the type of its capture
// parameter (spec §3.11). So do TASK_ANY and TASK_ALL: the type T of the
// Task[T] they make, int for any and void for all, the task, no base, and each
// task waited for with an int, 1 when it is owned, or one Array[Task[T]] of
// tasks it does not own; any of an empty Array is a program error (spec
// §9.5). So does RANGE:
// the type of dst, dst, no base, and range()'s from, to and step, each an int;
// it puts in an int how many values range() gives, at most INT64_MAX, or in an
// Array[int] the values, and a step of 0 is a program error. So does
// MAKE_CONTAINER: the type of dst, an Array or a Dictionary, dst, no base, and
// the elements, or each key and then its value, each read as the type of its
// slot; it makes a new container typed as NEW_CONTAINER types it, with each
// element set as Array.set() and each pair as SET_INDEX sets it, then stores
// dst (spec §3.8). So does CLEAR:
// no target, dst or base, and the slots it puts back to their types' defaults,
// releasing what they held (spec §6.8).
//
// In emit_schema, each character encodes one operand word from ir::Instr:
// D=dst, d=dst stored once the operands are read, so that it may be one of
// them, A=a, B=b, I=imm, T=type, F=field, M=member_offset, R=regs[dst].type,
// S=regs[a].type, J=the jump of a block's Iterate terminator. In verify_schema, a leading '@' marks an instruction that
// always uses the instance, and each following character checks the operand at
// that position: i/f/b/s/o/v/c/g/a (slot of Int/Float/Bool/String/Object/Variant/
// Callable/Signal/Task), S/O (slot_or_none of String/Object), n (String member),
// t (type_operand), l/m/k (slot_like/member_like/constant_like of o[0]),
// N (a StringName constant), C/P/E/R (index in classes/properties/fields/operators),
// j (jump target), p (a place, which the instruction's own rule checks), or
// '.' (checked by the instruction's own rule).
//
// A place operand names, by its top two bits (Space), a slot of the frame, a
// member of self or a static variable of this class that is not @late, and by
// the rest the offset in that storage, a struct's field at the struct's offset
// plus the field's; or a member of another object, by the rest an entry of the
// function's table of them (module.h: OtherMember), since the member's offset
// is known only once the object is. It stands for the copy that LOAD_MEMBER_*,
// LOAD_STATIC or GET_MEMBER_OF would make, and is checked as they check: self
// alive, the class initialized, the object alive and of this language, with
// the member by its name and type, assigned. It takes the place of the base of
// GET_INDEX, SET_INDEX, ITERATE, GET_FIELD, SET_FIELD and CALL_BUILTIN, other
// than a Callable that call() or callv() runs. The storages differ in how long
// they live, who may write them and whether they must be initialized, so an
// instruction finds its place where it runs and keeps no pointer to it: one
// that may run user code works on a copy of the value, which shares a
// container's elements, as the copy in a slot would.
//
// The effects are what an instruction may do besides writing its dst, as the
// virtual machine implements it, in this order: u, it may run code of a
// script: a call, an accessor the engine runs, a Callable or signal a
// built-in method calls or emits, _to_string() of an object it makes a String
// of, the static initialization of a script it loads, the default of a
// struct's field it decodes, a print that a script's Logger sees, or the
// destructor notification of an object other than the one in dst that it
// frees, by overwriting or clearing another slot, by free() or by releasing
// what it made; o, the value it overwrites in dst may hold the last reference
// to an object, when dst's type holds references (holds_references()); e, it
// may report a program error; s, it may suspend the function; w, a write of
// it, to dst or elsewhere, is visible when it then reports a program error.
// The report of a program error and what it runs, such as _to_string() for
// its message, an error the engine prints and what a debugger runs while
// stopped are not counted: no instruction of the function runs after a
// program error. Where the effects depend on the operands, the table has them
// all, and a comment says how the virtual machine narrows them. A place
// outside the frame adds the effects of the load it stands for.
#define PETRICHOR_OPCODES(X) \
	X(LINE, "I", "", "") \
	X(BREAKPOINT, "", "", "") /* the breakpoint statement: under the debugger, a break as at a breakpoint */ \
	X(CONST_INT, "DI", "i.", "") \
	X(CONST_FLOAT, "DI", "f.", "") \
	X(CONST_BOOL, "DI", "b.", "") \
	X(CONST_STRING, "dI", "s.", "") \
	X(CONST_VALUE, "RdI", "tlk", "o") /* type, dst, constant */ \
	X(INIT_CONSTANT, "SIA", "t.l", "") /* type, constant, src: in a constants function, the value of a constant the engine computes, frozen (spec §4.5) */ \
	X(LOAD_RESOURCE, "RDI", "tl.", "uoe") /* type, dst, path (a String constant): what preload() loads in a constants function, or where it is evaluated the script of a class of another language named globally (spec §11.1), kept by the class once loaded; a resource that is no longer of the type a program error; u only while it loads */ \
	X(MOVE_8, "dA", "", "") \
	X(MOVE_STRING, "dA", "ss", "") \
	X(MOVE_VALUE, "RdA", "tll", "o") /* type, dst, src */ \
	X(LOAD_MEMBER_8, "dM", "@", "e") \
	X(LOAD_MEMBER_STRING, "dM", "@sn", "e") \
	X(LOAD_MEMBER_VALUE, "RdM", "@tlm", "oe") /* type, dst, member */ \
	X(STORE_MEMBER_8, "MA", "@", "e") \
	X(STORE_MEMBER_STRING, "MA", "@ns", "e") \
	X(STORE_MEMBER_VALUE, "SMA", "@tml", "ue") /* type, member, src */ \
	X(LOAD_STATIC, "RdFI", "tl", "uoe") /* type, dst, class (NO_SLOT: this one), static variable (another class's: a property, linked by its name and type): the class is initialized first, and a variable not yet initialized is a program error (spec §4.8); u only until the class is initialized */ \
	X(STORE_STATIC, "TFIA", "t..l", "ue") /* type, class (NO_SLOT: this one), static variable, src: as LOAD_STATIC */ \
	X(INIT_STATIC, "SIA", "t.l", "") /* type, static variable, src: in the static initializer, which counts the variable as initialized then; the variable holds its type's default until then */ \
	X(USE_CLASS, "I", "C", "ue") /* class (of this language), whose name reaches a static variable it inherits, which LOAD_STATIC and STORE_STATIC take from the base that declares it: loads the class (spec §4.8), a program error when it cannot, and in the editor runs its static initialization when this is its first use (§12.6) */ \
	X(INT_TO_FLOAT, "dA", "fi", "") \
	X(FLOAT_TO_INT, "dA", "if", "e") \
	X(ADD_INT, "dAB", "iii", "") \
	X(SUB_INT, "dAB", "iii", "") \
	X(MUL_INT, "dAB", "iii", "") \
	X(DIV_INT, "dAB", "iii", "e") \
	X(MOD_INT, "dAB", "iii", "e") \
	X(POSMOD_INT, "dAB", "iii", "e") /* int_posmod(); a divisor 0 is a program error, as for MOD_INT (spec §4.5) */ \
	X(NEG_INT, "dA", "ii", "") \
	X(AND_INT, "dAB", "iii", "") \
	X(OR_INT, "dAB", "iii", "") \
	X(XOR_INT, "dAB", "iii", "") \
	X(NOT_INT, "dA", "ii", "") \
	X(SHL_INT, "dAB", "iii", "e") /* a negative operand or an amount of 64 or more is a program error (spec §5.1) */ \
	X(SHR_INT, "dAB", "iii", "e") \
	X(POW_INT, "dAB", "iii", "e") /* int_power(); 0 to a negative power is a program error (spec §5.1) */ \
	X(ADD_FLOAT, "dAB", "fff", "") \
	X(SUB_FLOAT, "dAB", "fff", "") \
	X(MUL_FLOAT, "dAB", "fff", "") \
	X(DIV_FLOAT, "dAB", "fff", "") \
	X(POW_FLOAT, "dAB", "fff", "") \
	X(NEG_FLOAT, "dA", "ff", "") \
	X(ADD_STRING, "dAB", "sss", "") \
	X(FORMAT, "DAB", "ssv", "uew") /* dst (String), format (String), values (Variant): the engine's `%`, a format error a program error (spec §5.1); u only for an object among the values, made a String through _to_string(), or a box, whose text may load the script that declares its type */ \
	X(EQ_INT, "dAB", "bii", "") \
	X(NE_INT, "dAB", "bii", "") \
	X(LT_INT, "dAB", "bii", "") \
	X(LE_INT, "dAB", "bii", "") \
	X(GT_INT, "dAB", "bii", "") \
	X(GE_INT, "dAB", "bii", "") \
	X(EQ_FLOAT, "dAB", "bff", "") \
	X(NE_FLOAT, "dAB", "bff", "") \
	X(LT_FLOAT, "dAB", "bff", "") \
	X(LE_FLOAT, "dAB", "bff", "") \
	X(GT_FLOAT, "dAB", "bff", "") \
	X(GE_FLOAT, "dAB", "bff", "") \
	X(EQ_BOOL, "dAB", "bbb", "") \
	X(NE_BOOL, "dAB", "bbb", "") \
	X(EQ_STRING, "dAB", "bss", "") \
	X(NE_STRING, "dAB", "bss", "") \
	X(NOT, "dA", "bb", "") \
	X(EVALUATE, "IDAB", "R", "o") /* operator, dst, left, right (NO_SLOT: unary) */ \
	X(DIVIDE_VECTOR, "IdAB", "R", "e") /* operator (/ or % of an integer vector by one of its type or an int), dst, left, right: as EVALUATE, but a divisor's component 0 in 32 bits is a program error and the minimum divided by -1 wraps, as for DIV_INT (spec §8.1) */ \
	X(GET_FIELD, "IdA", "E.p", "") /* field, dst, base */ \
	X(SET_FIELD, "IAB", "Ep.", "") /* field, base, value */ \
	X(GET_PROPERTY, "IDA", "P", "uoew") /* property, dst, object (NO_SLOT: self) */ \
	X(HAS_MEMBER, "DAB", "bos", "ue") /* dst (bool), object, name (String): whether the object's get() finds it (spec §5.1) */ \
	X(CHECK_ENUM, "SA", "ti", "e") /* type, src: a program error unless the int in src is one of the enum's values (spec §3.7) */ \
	X(SET_PROPERTY, "IAB", "P", "uew") /* property, object (NO_SLOT: self), value */ \
	X(GET_MEMBER_OF, "IDA", "P", "oe") /* property (the member's name and type), dst, object of a class of this language: the member in its slot, without the engine (spec §10.5) */ \
	X(SET_MEMBER_OF, "IAB", "P", "ue") /* property, object, value: as GET_MEMBER_OF */ \
	X(NEW_OBJECT, "Id", "Co", "uoe") /* class, dst: of a class of this language, the engine class with the script */ \
	X(NEW_WITHOUT_INIT, "ID", "Co", "uoe") /* class (of this language), dst: as NEW_OBJECT, but _init() is left to the CALL_METHOD on dst that follows (spec §6.1) */ \
	X(GET_SCRIPT, "ID", "Co", "uoe") /* class, dst: the script of a class of this language, also of an inner class (spec §4.1); u only while it loads */ \
	X(GET_SINGLETON, "ID", "Co", "oe") /* class, dst */ \
	X(GET_AUTOLOAD, "ID", "No", "oe") /* name constant, dst */ \
	X(METHOD_VALUE, "IDA", "NcO", "oe") /* name constant, dst (Callable), object (NO_SLOT: self): calls the method of this language by name on the object's script, which it does not keep (spec §3.11) */ \
	X(ENGINE_METHOD_VALUE, "IDA", "NcO", "oe") /* as METHOD_VALUE, the engine's Callable of the object's method */ \
	X(STATIC_VALUE, "FDI", "CcN", "uo") /* class, dst (Callable), name constant: a static function of the class, of this language on its current image (spec §3.11, §12.4), or of the engine; `new` of a class of this language constructs as new(...); u only while it loads the class */ \
	X(STRUCT_METHOD_VALUE, "IDA", ".c.", "uoe") /* method call (of a struct's instance method, on its class's current image), dst (Callable), struct: the method with a copy of the struct (spec §3.11); u only while it loads the class */ \
	X(GET_SIGNAL, "IDA", "NgO", "e") /* name constant, dst, object (NO_SLOT: self) */ \
	X(CHECK_OBJECT, "IA", "Co", "e") /* class, slot: not None, of the class */ \
	X(CHECK_ELEMENT, "IA", "Co", "e") /* class, slot: as CHECK_OBJECT, and not freed: an element for a loop variable of a narrower type (spec §5.7) */ \
	X(CHECK_LIVE, "A", "o", "e") /* slot: an object the engine takes is not freed */ \
	X(CHECK_MUST, "I", "@.", "e") /* member: one that tracks it has been assigned, before it is read (spec §6.2, §6.3) */ \
	X(MARK_ASSIGNED, "I", "@.", "e") /* member: one that tracks it is assigned from now on */ \
	X(CHECK_PROVIDED, "", "@", "e") /* the class's own members that must be assigned, when the node becomes ready (spec §6.4) */ \
	X(READY, "", "@", "ue") /* first in a node's _ready(): the ready initializers of self's class, base first, unless super._ready() runs it (spec §6.4) */ \
	X(CHECK_RANGE, "IA", ".i", "e") /* IntRange, slot (int): fits the engine's */ \
	X(DEBUG_BUILD, "D", "b", "") /* dst (bool): whether this is a debug build, the only one where assert runs (spec §8.3) */ \
	X(ASSERT_FAIL, "A", "S", "e") /* message (String, NO_SLOT: none): the program error of a failed assert */ \
	X(CAST_OBJECT, "IdA", "Coo", "o") /* class, dst, src: `as`, None if it fails */ \
	X(IS_INSTANCE, "IDA", "Cbo", "") /* class, dst (bool), src: `is` */ \
	X(IS_SCRIPT, "DAB", "boo", "") /* dst (bool), src, script: is_instance_of() of a Script, which src's script or one of its bases is (spec §2.6) */ \
	X(IS_NONE, "SDA", "tbl", "") /* type of src, dst (bool), src (an object or T?) */ \
	X(SOME, "RDA", ".l", "o") /* type of dst (T?), dst, src (T): Some(src) (spec §3.4) */ \
	X(EQUAL, "SDAB", "tbll", "ew") /* type, dst (bool), a, b: a == b, a struct field by field (spec §3.6) */ \
	X(LESS, "TDAB", ".bll", "ew") /* type, dst (bool), a, b: a < b of a struct, field by field in order, of a T?, None first, or of a container that keeps boxes, element by element (spec §5.2) */ \
	X(TO_VARIANT, "SDA", "tvl", "oew") /* type of src, dst (Variant), src */ \
	X(FROM_VARIANT, "RDA", "tlv", "uoew") /* type of dst, dst, src (Variant): a value that is of the type, as a narrowed local is (spec §5.4); u only for a struct that leaves out a field */ \
	X(VARIANT_OBJECT, "DA", "ov", "o") /* dst (Object), src (Variant): the object in it, None for any other value (spec §5.3) */ \
	X(IS_TYPE, "TDA", ".bv", "") /* type, dst (bool), src (Variant): `is` of a built-in type, a container only of exactly that type (spec §3.8, §5.4) */ \
	X(CONSTRUCT_FROM, "RDA", ".lv", "uoew") /* type of dst, dst, src (Variant): `T(v)`, the engine's construction, a value it cannot convert a program error (spec §3.13); u only for an object made a String, or a box whose text loads the script that declares its type */ \
	X(SAME_OBJECT, "IDAB", ".boo", "") /* T? sides (bit 0: a, bit 1: b), dst (bool), a, b (Object): the same object by ObjectID, a freed one on a T? side being None (spec §3.3, §5.2) */ \
	X(VARIANT_EQUAL, "DAB", "bvv", "ew") /* dst (bool), a, b (Variant): `==` by the engine's operator table, a pair not in it a program error (spec §5.2) */ \
	X(MATCHES, "DAB", "bvv", "ew") /* dst (bool), value, pattern (Variant): of the pattern's type, String and StringName alike, and equal to it (spec §5.6) */ \
	X(BOX, "SDAI", ".vl", "oew") /* type, dst (Variant), src, key (0 or 1): src in a box, as a container keeps a boxed type (module.h); a key's box hashes the value */ \
	X(ENCODE, "SDA", "..l", "oew") /* type of src, dst, src: a container that keeps boxes as the untyped container of its kind, a copy with every key and element encoded (spec §3.8, §10.1) */ \
	X(UNWRAP, "SDAB", "t.lS", "oe") /* type of src (T?), dst (T), src, message (NO_SLOT: default) */ \
	X(UNWRAP_OK, "SDAB", "t.lS", "oe") /* type of src (Result[T, E]), dst (T), src, message (NO_SLOT: none): the value of Ok(v); Err(e) a program error that shows e (spec §3.5) */ \
	X(TRY_FROM, "RDA", "tlv", "uoew") /* type of dst (Result[T, ConversionError]), dst, src (Variant): Ok of src decoded as a struct's field of type T is, or Err with why not (spec §3.6, §5.3); u only as FROM_VARIANT, or as the Err's message loads the script that declares a type it names */ \
	X(NEW_CONTAINER, "RD", "t", "uoew") /* type, dst: an empty Array or Dictionary, typed as the type says, a boxed type as Callable; u only while it loads the script of the element's class */ \
	X(GET_INDEX, "SRdAB", "...p.", "oew") /* type of base, type of dst, dst, base, index (an int, or a Dictionary's key, a Variant when boxed): a box is opened, a container read is checked against its type (spec §3.8) */ \
	X(SET_INDEX, "RDAB", ".p..", "uew") /* type of base, base, index, src (a Variant when boxed): a read-only base, an index out of bounds is a program error; a new Dictionary key is stored as a key (spec §3.8); u only as it replaces an element of a type that holds references */ \
	X(JUMP, "I", "j", "") \
	X(JUMP_IF_FALSE, "AI", "bj", "") \
	X(JUMP_IF_TRUE, "AI", "bj", "") \
	X(ITERATE_INT, "DAJ", "iij", "") /* counter, limit, end: steps the counter, which starts at -1, and jumps to end once it reaches the limit */ \
	X(ITERATE, "SRDABJ", "...pij", "oew") /* type of container (an Array, a packed array or a String, whose elements are one-character Strings), type of dst, dst, container, counter, end: steps the counter, which starts at -1, and reads the element there as GET_INDEX does, or jumps to end past the container's current size */ \
	X(ORD, "DA", "is", "e") /* dst, src: the code of the one character of src, any other length a program error, as GDScript's ord() */ \
	X(PRINT_STACK, "", "", "u") /* prints this language's call stack as GDScript's print_stack() prints its own */ \
	X(GET_STACK, "RD", "t", "o") /* type (Array[Dictionary]), dst: this language's call stack as GDScript's get_stack() gives its own */ \
	X(ITER_STATE, "IDA", ".v.", "oe") /* method (0: _iter_init, 1: _iter_next), dst (Variant), Array: the state the method left as the Array's one element, which the engine requires (spec §5.7) */ \
	X(CALL, "*", "", "uoew") \
	X(CALL_SUPER, "*", "", "uoew") \
	X(AWAIT_TASK, "DAI", ".a", "uoes") /* dst, task, owned (0 or 1); u as FROM_VARIANT for a task that ended */ \
	X(AWAIT_SIGNAL, "DA", ".g", "uoes") /* dst, signal; u as FROM_VARIANT once the signal comes */ \
	X(TASK_CANCEL, "A", "a", "ue") /* task */ \
	X(TASK_OF, "RDA", "tlg", "oe") /* type of dst (Task[T]), dst, signal: a task that finishes with what the signal passes, cancelled once the signal's object is freed (spec §9.5) */ \
	X(TASK_DELAY, "RDA", "tlf", "oe") /* type of dst (Task[void]), dst, seconds: TASK_OF of the timeout of SceneTree.create_timer(seconds) */ \
	X(TASK_SETTLED, "TDAI", "taa.", "uoe") /* Settled[T], dst (its Task), task, owned (0 or 1): a task that finishes with how the task ended, owning it when owned (spec §9.2) */ \
	X(GET_OWNER, "ID", "@Co", "oe") /* class, dst: the owner that @owner requires (spec §7.3) */ \
	X(GET_SELF, "D", "@o", "oe") /* dst */ \
	X(CALL_AWAIT_ENGINE, "*", "", "uoesw") \
	X(CALL_AWAIT_BUILTIN, "*", "", "uoesw") \
	X(CALL_ENGINE, "*", "", "uoew") \
	X(CALL_METHOD, "*", "", "uoew") \
	X(CALL_UTILITY, "*", "", "uoew") \
	X(CALL_BUILTIN, "*", "..p", "uoew") /* u only from a Callable it calls (ClassImage::BuiltinCall::runs_callable, sort_custom()...), a signal it emits, an object it makes a String of (format()...), an object it decodes, whose script's setters run (decode_var_size()...), or an element it releases; one that runs_code() says does not has none (module.h) */ \
	X(CONSTRUCT, "*", "", "uoew") /* u only where runs_code() of the constructor call says (module.h) */ \
	X(MAKE_LAMBDA, "*", "", "oe") \
	X(TASK_ANY, "*", "", "uoe") \
	X(TASK_ALL, "*", "", "uoe") \
	X(RANGE, "*", "", "oe") \
	X(MAKE_CONTAINER, "*", "", "uoe") /* u only as NEW_CONTAINER */ \
	X(CALL_VALUE, "*", "", "uoew") \
	X(CLEAR, "*", "", "u") \
	X(RETURN, "A", "", "u") /* src; u: the frame is released after it, and a task's waiters resume */ \
	X(RETURN_VOID, "", "", "u") /* as RETURN */

enum class Op : uint32_t {
#define PETRICHOR_OPCODE_ENUM(m_name, m_emit, m_verify, m_effects) m_name,
	PETRICHOR_OPCODES(PETRICHOR_OPCODE_ENUM)
#undef PETRICHOR_OPCODE_ENUM
			COUNT
};

constexpr uint32_t NO_SLOT = 0xFFFFFFFF;

// Where a place operand is (see above): NO_SLOT is in none.
enum class Space : uint32_t {
	Frame,
	Self,
	Static,
	Other,
};
constexpr uint32_t PLACE_SHIFT = 30;
constexpr uint32_t place(Space p_space, uint32_t p_offset) {
	return uint32_t(p_space) << PLACE_SHIFT | p_offset;
}
constexpr Space place_space(uint32_t p_place) {
	return Space(p_place >> PLACE_SHIFT);
}
constexpr uint32_t place_offset(uint32_t p_place) {
	return p_place & ((1u << PLACE_SHIFT) - 1);
}

// An engine integer narrower than int64, which the engine would truncate or
// wrap (spec §10.6): the first operand of CHECK_RANGE.
enum class IntRange : uint32_t {
	INT8,
	INT16,
	INT32,
	UINT8,
	UINT16,
	UINT32,
	CHAR32, // A char32_t, unsigned 32 bits.
	COUNT,
};

inline bool int_in_range(IntRange p_range, int64_t p_value) {
	switch (p_range) {
		case IntRange::INT8:
			return p_value >= INT8_MIN && p_value <= INT8_MAX;
		case IntRange::INT16:
			return p_value >= INT16_MIN && p_value <= INT16_MAX;
		case IntRange::INT32:
			return p_value >= INT32_MIN && p_value <= INT32_MAX;
		case IntRange::UINT8:
			return p_value >= 0 && p_value <= UINT8_MAX;
		case IntRange::UINT16:
			return p_value >= 0 && p_value <= UINT16_MAX;
		case IntRange::UINT32:
		case IntRange::CHAR32:
			return p_value >= 0 && p_value <= int64_t(UINT32_MAX);
		default:
			return false;
	}
}

// `a ** n` of two ints (spec §5.1), as POW_INT computes it and the compiler
// in constants: exact, wrapping as `*` does; for a negative n, 1 divided by
// a ** n truncated toward zero. False for 0 to a negative power.
inline bool int_power(int64_t p_base, int64_t p_exponent, int64_t &r_result) {
	if (p_exponent < 0) {
		if (p_base == 0) {
			return false;
		}
		r_result = p_base == 1 ? 1 : (p_base == -1 ? ((p_exponent & 1) ? -1 : 1) : 0);
		return true;
	}
	uint64_t result = 1;
	uint64_t base = uint64_t(p_base);
	for (uint64_t exponent = uint64_t(p_exponent); exponent != 0; exponent >>= 1) {
		if (exponent & 1) {
			result *= base;
		}
		base *= base;
	}
	r_result = int64_t(result);
	return true;
}

// `/` and `%` of ints (spec §5.1), as the compiler folds them and the virtual
// machine computes them, for an int and for each component of an integer
// vector: truncated toward zero, the minimum divided by -1 wrapping instead of
// trapping. False for a divisor 0.
template <typename T>
inline bool int_divide(T p_a, T p_b, bool p_modulo, T &r_result) {
	if (p_b == 0) {
		return false;
	}
	if (p_b == -1) {
		r_result = p_modulo ? 0 : T(std::make_unsigned_t<T>(0) - std::make_unsigned_t<T>(p_a));
	} else {
		r_result = p_modulo ? p_a % p_b : p_a / p_b;
	}
	return true;
}

// `<<` and `>>` of two ints (spec §5.1), as the compiler folds them and the
// virtual machine computes them. False for a negative operand or a shift by
// 64 or more bits.
inline bool int_shift(int64_t p_a, int64_t p_b, bool p_left, int64_t &r_result) {
	if (p_a < 0 || uint64_t(p_b) >= 64) {
		return false;
	}
	r_result = p_left ? int64_t(uint64_t(p_a) << p_b) : p_a >> p_b;
	return true;
}

// wrapi(), as the compiler folds it and the runtime calls it: the value moved
// into [min, max) or (max, min], computed unsigned so that no span overflows.
inline int64_t int_wrapi(int64_t p_value, int64_t p_min, int64_t p_max) {
	if (p_min == p_max) {
		return p_min;
	}
	const bool up = p_min < p_max;
	const uint64_t span = up ? uint64_t(p_max) - uint64_t(p_min) : uint64_t(p_min) - uint64_t(p_max);
	const uint64_t rem = (p_value >= p_min ? uint64_t(p_value) - uint64_t(p_min) : uint64_t(p_min) - uint64_t(p_value)) % span;
	const uint64_t step = (up == (p_value >= p_min) || rem == 0) ? rem : span - rem;
	return int64_t(up ? uint64_t(p_min) + step : uint64_t(p_min) - step);
}

// posmod() of ints, as the compiler folds it and POSMOD_INT computes it, for
// a divisor that is not 0: the engine's (core/math/math_funcs.h:312-319;
// ed1daf0), but the minimum int with -1 gives 0 where the engine's traps.
inline int64_t int_posmod(int64_t p_value, int64_t p_divisor) {
	if (p_divisor == -1) {
		return 0;
	}
	const int64_t value = p_value % p_divisor;
	return (value < 0 && p_divisor > 0) || (value > 0 && p_divisor < 0) ? value + p_divisor : value;
}

// As the engine API names it: "int8", "uint32", "char32"…
const char *int_range_name(IntRange p_range);

constexpr int8_t OPERAND_COUNTS[] = {
#define PETRICHOR_OPCODE_OPERANDS(m_name, m_emit, m_verify, m_effects) int8_t(m_emit[0] == '*' ? -1 : int(sizeof(m_emit)) - 1),
	PETRICHOR_OPCODES(PETRICHOR_OPCODE_OPERANDS)
#undef PETRICHOR_OPCODE_OPERANDS
};

constexpr const char *OP_EFFECTS[] = {
#define PETRICHOR_OPCODE_EFFECTS(m_name, m_emit, m_verify, m_effects) m_effects,
	PETRICHOR_OPCODES(PETRICHOR_OPCODE_EFFECTS)
#undef PETRICHOR_OPCODE_EFFECTS
};

// Number of operand words of a fixed-size instruction, or -1 for a call.
constexpr int operand_count(Op p_op) {
	return OPERAND_COUNTS[uint32_t(p_op)];
}

// Whether the instruction may have the effect, one of the letters above.
constexpr bool op_has_effect(Op p_op, char p_effect) {
	for (const char *effect = OP_EFFECTS[uint32_t(p_op)]; *effect; effect++) {
		if (*effect == p_effect) {
			return true;
		}
	}
	return false;
}

// The words of a fixed-size instruction, opcode included.
constexpr size_t fixed_length(Op p_op) {
	return 1 + size_t(operand_count(p_op));
}

// The words of the call at `p_call`, opcode included.
inline size_t call_length(const uint32_t *p_call) {
	return 5 + 2 * size_t(p_call[4]);
}

// The words of the instruction at `p_code`, opcode included. A call's length
// depends on its argument count, p_code[4], which must be there.
inline size_t instruction_length(const uint32_t *p_code) {
	return operand_count(Op(p_code[0])) < 0 ? call_length(p_code) : fixed_length(Op(p_code[0]));
}

const char *op_name(Op p_op);
const char *op_emit_schema(Op p_op);
const char *op_verify_schema(Op p_op);

} // namespace petrichor::bytecode
