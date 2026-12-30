#pragma once

#include "exec/type_record.h"
#include "exec/value.h"
#include "library/faults.gen.h"

#include <godot_cpp/variant/array.hpp>
#include <godot_cpp/variant/callable.hpp>
#include <godot_cpp/variant/dictionary.hpp>
#include <godot_cpp/variant/node_path.hpp>
#include <godot_cpp/variant/signal.hpp>
#include <godot_cpp/variant/string.hpp>
#include <godot_cpp/variant/string_name.hpp>
#include <godot_cpp/variant/variant.hpp>

#include <cstring>
#include <new>
#include <optional>
#include <string>
#include <type_traits>
#include <utility>

// The operands and results of the library's rows (src/ops/library.e) as their
// functions in src/library see them. A value lies in its slots as the engine
// has it (src/exec/widths.txt), so a String that a row borrows is the slots
// themselves, seen as a String. gen_rows.py says which of these stands for
// which type of a row.
//
// Who lets go of a value:
// - Lent, const String & and the like: whoever lent it. A function that keeps
//   it makes a copy of its own.
// - Owned, Held<String>: the function, when the parameter goes out of scope,
//   unless it has given the value on.
// A borrowed item can lie in the very container that the function changes, as
// in `a.push(a[0])`, so read it before you write.

namespace petrichor::library {

using exec::Slot;
using Type = exec::TypeRecord;
using godot::Array;
using godot::Callable;
using godot::Dictionary;
using godot::NodePath;
using godot::Signal;
using godot::String;
using godot::StringName;
using godot::Variant;

static_assert(sizeof(void *) <= sizeof(Slot), "a handle of the engine takes one slot");
// The most slots that a value of one of the engine's types takes: a
// Projection of 16 doubles.
constexpr size_t MAX_NATIVE_WIDTH = 16;

inline String utf8(const std::string &p_text) {
	return String::utf8(p_text.data(), int64_t(p_text.size()));
}

inline double float_of(Slot p_bits) {
	double value;
	std::memcpy(&value, &p_bits, sizeof(value));
	return value;
}

inline Slot bits_of(double p_value) {
	Slot bits;
	std::memcpy(&bits, &p_value, sizeof(bits));
	return bits;
}

// The value of the engine's class T that the slots hold.
template <class T>
const T &lent(const Slot *p_at) {
	static_assert(alignof(T) <= alignof(Slot), "a value may stand in any slot");
	return *reinterpret_cast<const T *>(p_at);
}

template <class T>
class Held {
	alignas(Slot) std::byte bytes[sizeof(T)];

public:
	explicit Held(const Slot *p_at) { std::memcpy(bytes, p_at, sizeof(T)); }
	Held(const Held &) = delete;
	Held &operator=(const Held &) = delete;
	~Held() { (**this).~T(); }

	T &operator*() { return *std::launder(reinterpret_cast<T *>(bytes)); }
	T *operator->() { return &**this; }
};

// Puts a new value into the slots of an answer, which then hold it.
template <class T, std::enable_if_t<!std::is_lvalue_reference_v<T>, int> = 0>
void give(Slot *r_at, T &&p_value) {
	new (r_at) T(std::move(p_value));
}

// A signal with a signature. Neither the object nor the binding need still be there.
struct TypedSignal {
	Slot object;
	Slot binding;
	StringName name;
};
static_assert(sizeof(TypedSignal) == exec::width::SIGNAL * sizeof(Slot));

// A reference as its slots hold it (src/exec/widths.txt: object, binding).
struct ObjectRef {
	uint64_t id = 0;
	uint64_t binding = 0;

	ObjectRef() = default;
	explicit ObjectRef(const Slot *p_at) :
			id(p_at[0]), binding(p_at[1]) {}
	ObjectRef(uint64_t p_id, uint64_t p_binding) :
			id(p_id), binding(p_binding) {}
};

inline void give(Slot *r_at, const ObjectRef &p_value) {
	r_at[0] = p_value.id;
	r_at[1] = p_value.binding;
}

// The full name in a diagnostic (§4.1.3), including the file of a script without a class_name.
std::string display_type(const Type &p_type);

// The library declaration, never the spelling of a user's constructors.
inline bool is_option(const Type &p_type) {
	return p_type.kind == exec::ValueKind::SUM && p_type.name == "Option" && p_type.args.size() == 1;
}

inline const Type *maybe_object(const Type &p_type) {
	if (!is_option(p_type)) {
		return nullptr;
	}
	const Type *inner = p_type.args[0];
	return inner && (inner->kind == exec::ValueKind::OBJECT || inner->kind == exec::ValueKind::BINDING) ? inner : nullptr;
}

// The first part of Some starts at the beginning of the result. Its
// discriminator, if any, belongs to the result type, not the part.
struct OptionOut {
	const Type &type;
	Slot *slots;

	void set(bool p_some) const { type.mark(type.cases[p_some ? 1 : 0], slots); }
};

struct SiteRef {
	Slot value;
	explicit SiteRef(const Slot *p_at) :
			value(*p_at) {}
};

struct Lent {
	const Type &type;
	const Slot *at;
	Lent(const Type &p_type, const Slot *p_at) :
			type(p_type), at(p_at) {}
};

class Owned {
	Slot *held;

public:
	const Type &type;

	Owned(const Type &p_type, const Slot *p_at) :
			held(const_cast<Slot *>(p_at)), type(p_type) {}
	Owned(Owned &&p_from) :
			held(std::exchange(p_from.held, nullptr)), type(p_from.type) {}
	Owned(const Owned &) = delete;
	Owned &operator=(const Owned &) = delete;
	~Owned() {
		if (held) {
			release(type, held);
		}
	}

	Lent lend() const { return Lent(type, held); }
	// Moves the value into other slots, which hold it from now on.
	void into(Slot *r_at) {
		std::memcpy(r_at, std::exchange(held, nullptr), type.width * sizeof(Slot));
	}

	static void release(const Type &p_type, Slot *p_at);
};

// A container of a type, by its identity: whoever has one sees and makes the
// changes of all.
class List { // Array[T]
	const Slot *at;

public:
	const Type &type;
	List(const Type &p_type, const Slot *p_at) :
			at(p_at), type(p_type) {}
	const Type &item() const { return *type.args[0]; }
	const godot::Array &shared() const { return lent<godot::Array>(at); }
};

class Table { // Dictionary[K, V]
	const Slot *at;

public:
	const bool native;
	Table(bool p_native, const Slot *p_at) :
			at(p_at), native(p_native) {}
	const godot::Dictionary &shared() const { return lent<godot::Dictionary>(at); }
};

struct Packed { // One of the packed arrays.
	const Type &type;
	const Slot *at;
	Packed(const Type &p_type, const Slot *p_at) :
			type(p_type), at(p_at) {}
};

// A new container as an answer: Array[T], Dictionary[K, V].
struct Container {
	Slot handle = 0;

	Container() = default;
	Container(Array &&p_array) { new (&handle) Array(std::move(p_array)); }
	Container(Dictionary &&p_dictionary) { new (&handle) Dictionary(std::move(p_dictionary)); }
};

inline void give(Slot *r_at, const Container &p_value) {
	*r_at = p_value.handle;
}

// The Fault of a kind, as the run time keeps it (Runtime::fault).
Slot fault_slot(FaultKind p_kind);
Slot fault_slot(FaultKind p_kind, SiteRef p_item);

// What a request answers that can fail: the value, or the Fault.
template <class T>
struct Or {
	Slot fault = 0;
	T value{};

	Or(T p_value) :
			value(std::move(p_value)) {}
	Or(FaultKind p_fault) :
			fault(fault_slot(p_fault)) {}
	// Of an error that the run has raised already (exec::Thread::raise), which keeps its place.
	static Or raised(Slot p_fault) {
		Or answer{ T{} };
		answer.fault = p_fault;
		return answer;
	}
};

} // namespace petrichor::library
