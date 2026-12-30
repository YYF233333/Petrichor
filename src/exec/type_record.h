#pragma once

#include "exec/kformat.gen.h"
#include "exec/value.h"

#include <atomic>
#include <cstdint>
#include <map>
#include <memory>
#include <mutex>
#include <string>
#include <unordered_map>
#include <vector>

namespace petrichor::exec {

struct Class;

constexpr uint32_t NO_FORM = 0xFFFFFFFF;

// The kinds of value, by which a host reads and writes slots.
enum class ValueKind {
	INT,
	BOOL,
	FLOAT,
	OBJECT, // A class without bound.
	BINDING, // A bound class (spec §8.2.2).
	FAULT,
	REASON,
	SITE,
	TICKET,
	TASK,
	TYPE, // Type[T]: the address of T's record.
	FUNC, // The address of a Function (exec/function.h). `args`: the parameters, the items of a rest, the result.
	SEG, // The address of a Seg (exec/function.h), or 0 when empty. `args`: the element type.
	SIGNAL, // Signal[P]: the source identity and the name.
	ENGINE, // A value of the engine's own, as ptrcall has it; `engine` says which.
	ARRAY, // Array[T]: its slot is the engine's Array.
	DICTIONARY, // Dictionary[K, V], alike.
	TUPLE, // A product: a tuple, a record or a struct.
	SUM, // Tagged alternatives, including the execution and storage protocols.
	ENUM, // A closed enum, by its number.
	OTHER,
};

struct TypeRecord;

// A part of a value, `offset` slots into it.
struct Part {
	std::string name; // The field's, `_0`, ... in a tuple; empty where nothing names it.
	const TypeRecord *type;
	uint32_t offset;
	uint32_t width;
};

// One of the forms that a value of a type takes: an arm of a `case` on it.
struct Case {
	std::string tag;
	int64_t value; // The discriminator where this arm writes one.
	std::vector<Part> parts;
};

// How the values of a type sit in slots, and what a holding of one takes: the
// one description that the loader, a host and a native backend share, and
// what a value of `Type[T]` points to (spec §8.2.2).
//
// A host has one record for each type as a program declares it, by all that
// the record says and leads to, and never frees one: a value outlives the
// program that made it, and after a reload the same text can name a type of
// another layout. A class or interface of a script has one in each domain
// (exec/domain.h), so that two of one name in two projects are two types.
struct TypeRecord {
	std::string text; // As the program prints the type.
	std::string name; // The declared name, without type arguments; empty of a type without one.
	ValueKind kind = ValueKind::OTHER;
	k::SumRole role = k::SumRole::VALUE;
	uint8_t engine = 0; // Of an ENGINE: its GDExtensionVariantType.
	bool iface = false; // Of a BINDING: an interface.
	uint32_t width = NO_FORM; // In slots.
	// What a `case` on a value takes it apart into, in the order of Core-K's
	// arms: `fields` alone of a product, the tags of a sum. Empty of a value
	// that no `case` takes.
	std::vector<Case> cases;
	uint32_t tag = 0; // The slot that tells the cases apart, where there is more than one.
	bool tagged = false; // That slot is the tag's own, after the parts of the widest case.
	// With an embedded discriminator the payload arm accepts all remaining values.
	uint32_t payload = NO_FORM;
	uint32_t body = 0; // Nonzero for a node: slots behind the reference count.
	// The type arguments. Null for one that the executor has no form for.
	std::vector<const TypeRecord *> args;

	// A value carries a holding (spec §8.2.1). Its host then counts one more
	// for a copy, or returns false and has counted nothing, and lets go of
	// one. Null where the host has none for it.
	bool holds = false;
	bool (*copy)(const TypeRecord &p_type, const Slot *p_from, Slot *r_to) = nullptr;
	void (*drop)(const TypeRecord &p_type, Slot *p_value) = nullptr;

	bool is_context() const { return role == k::SumRole::CONTEXT; }

	static const Slot *node_data(Slot p_node) { return reinterpret_cast<const Slot *>(uintptr_t(p_node)); }
	const Slot *data(const Slot *p_at) const { return body ? node_data(*p_at) : p_at; }
	Slot *init(Slot *r_at) const;
	void discard(Slot *p_at) const; // After moving out or rolling back the parts.

	// A payload can tell its own case. Other arms write their discriminator.
	bool writes_tag(const Case &p_case) const { return tagged || (payload != NO_FORM && p_case.parts.empty()); }
	void mark(const Case &p_case, Slot *r_slots) const {
		if (writes_tag(p_case)) {
			r_slots[tag] = Slot(p_case.value);
		}
	}
	const Case &case_of(const Slot *p_value) const;
	const Case *find(const std::string &p_tag) const;

	// Internal to the executor, under TypeRecords::mutex: the class of a script that it is the
	// type of (class_of).
	mutable std::weak_ptr<const Class> declared;

	// Of a FUNC: whether its host can call it for the result, once that was asked (library::crosses).
	enum class Answer : uint8_t {
		NONE,
		NO,
		YES,
	};
	mutable std::atomic<Answer> callable{ Answer::NONE };
};

bool copy_node(const TypeRecord &, const Slot *p_from, Slot *r_to);
void drop_node(const TypeRecord &p_type, Slot *p_at);
int64_t live_nodes();

// All images of a host agree on how to pass values, including across views.
enum class SumLayout {
	TAGGED,
	COMPACT,
};

class TypeRecords {
public:
	const SumLayout layout;

	explicit TypeRecords(SumLayout p_layout = SumLayout::COMPACT) :
			layout(p_layout) {}
	virtual ~TypeRecords() = default;
	// Sets `copy` and `drop` of a new record that `holds`. Other records
	// in the same recursive group may still need their hooks.
	virtual void hold(TypeRecord &) {}

	// Internal to the executor. make_forms holds the lock while it adds.
	std::mutex mutex;
	std::unordered_map<std::string, std::unique_ptr<TypeRecord>> by_key;
	std::unordered_map<const TypeRecord *, std::vector<const TypeRecord *>> interface_bases;
	std::map<std::pair<const TypeRecord *, const TypeRecord *>, bool> substitutions;
};

} // namespace petrichor::exec
