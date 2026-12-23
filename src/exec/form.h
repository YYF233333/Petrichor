#pragma once

#include "exec/kformat.gen.h"
#include "exec/value.h"

#include <cstdint>
#include <string>
#include <vector>

// How the values of each type of a program sit in slots: one table, which the
// loader, a host that reads, writes or releases a value, and a native backend
// share. src/exec/widths.txt has the values without parts and the rules for
// those with parts.

namespace petrichor::exec {

constexpr uint32_t NO_FORM = 0xFFFFFFFF;
constexpr k::TyId NO_TYPE = 0xFFFFFFFF;

// The kinds of value, by which a host reads and writes slots.
enum class ValueKind {
	INT,
	BOOL,
	FLOAT,
	OBJECT, // A class without bound, or T? of one.
	BINDING, // A bound class (spec §8.2.2), or T? of one.
	FAULT,
	REASON,
	SITE,
	TICKET,
	TASK,
	CTX,
	EMPTY_PLUS,
	TUPLE, // A product: a tuple, a record or a struct.
	SUM, // T? but of a class, and an enum with payloads.
	ENUM, // A closed enum, by its number.
	OTHER,
};

// A part of a value, `offset` slots into it.
struct Part {
	std::string name; // The field's, `_0`, ... in a tuple; empty where nothing names it.
	k::TyId type;
	uint32_t offset;
	uint32_t width;
};

// One of the forms that a value of a type takes: an arm of a `case` on it.
struct Case {
	std::string tag;
	int64_t value; // What the tag slot holds. The last case stands for every other value.
	std::vector<Part> parts;
};

struct Form {
	uint32_t width = NO_FORM; // In slots; NO_FORM where the executor has no form for the type.
	ValueKind kind = ValueKind::OTHER;
	k::TyId inner = NO_TYPE; // The A of Ticket[A] and Empty+A.
	// What a `case` on a value takes it apart into, in the order of Core-K's
	// arms: `fields` alone of a product, the tags of a sum. Empty of a value
	// that no `case` takes.
	std::vector<Case> cases;
	uint32_t tag = 0; // The slot that tells the cases apart, where there is more than one.
	bool tagged = false; // That slot is the tag's own, after the parts of the widest case.
	bool spare = false; // No value has 0 in slot 0, so that T? needs no tag of its own.

	// Where there is no form: the type that has none, this one or one that it
	// has parts of, and why.
	enum Why {
		UNKNOWN,
		ENDLESS, // It has parts of its own type, and Core-K does not say yet who frees such a value.
		WIDE,
	};
	k::TyId missing = NO_TYPE;
	Why why = UNKNOWN;

	const Case &case_of(const Slot *p_value) const;
	const Case *find(const std::string &p_tag) const;
};

// The forms of the program's types, by TyId. False, with why in `r_error`,
// where a type refers to one that does not come before it.
bool make_forms(const k::Artifact &p_source, std::vector<Form> &r_forms, std::string &r_error);

} // namespace petrichor::exec
