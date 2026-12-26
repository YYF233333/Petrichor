#pragma once

#include "exec/kformat.gen.h"
#include "exec/type_record.h"

#include <cstdint>
#include <string>
#include <vector>

// The types of a program as slots. src/exec/widths.txt has the values without
// parts and the rules for those with parts.

namespace petrichor::exec {

constexpr k::TyId NO_TYPE = 0xFFFFFFFF;

// What a type of a program is: its record, and what only the program can say.
struct Form {
	const TypeRecord *record = nullptr; // Null where the executor has no form for the type.
	const TypeRecord *stored = nullptr; // Empty+A if this type is used as storage content.
	k::TyId inner = NO_TYPE; // The A of Ticket[A].
	std::vector<std::vector<k::TyId>> parts; // The program's types for the parts of each case of the record.

	// Where there is no record: the type that has none, this one or one that
	// it has parts of, and why.
	enum Why {
		UNKNOWN,
		ENDLESS, // It has parts of its own type, and Core-K does not say yet who frees such a value.
		WIDE,
	};
	k::TyId missing = NO_TYPE;
	Why why = UNKNOWN;
};

// The forms of the program's types, by TyId, with the records of the host.
// `p_domain` is the number of the domain whose scripts have the classes and
// interfaces. False, with why in `r_error`, where a type refers to one that
// does not come before it.
bool make_forms(const k::Artifact &p_source, uint32_t p_domain, TypeRecords &p_records, std::vector<Form> &r_forms, std::string &r_error);

} // namespace petrichor::exec
