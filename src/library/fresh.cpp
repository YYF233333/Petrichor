#include "library/item.h"
#include "library/rows.gen.h"

#include <algorithm>

// New values: value.default (spec §2.2), and arrays of what a program has
// given one after the other.

using namespace godot;

namespace petrichor::library {

using exec::ValueKind;

bool has_default(const Type &p_type) {
	switch (p_type.kind) {
		case ValueKind::INT: // An open enum of the engine too, which has 0 in its range.
		case ValueKind::BOOL:
		case ValueKind::FLOAT:
		case ValueKind::ENGINE:
		case ValueKind::ARRAY:
		case ValueKind::DICTIONARY:
			return true;
		case ValueKind::ENUM:
			return std::any_of(p_type.cases.begin(), p_type.cases.end(), [](const exec::Case &p_case) { return p_case.value == 0; });
		default:
			// A struct has the expressions of its fields, which are code of the program.
			return is_option(p_type);
	}
}

FaultKind rows::value_default(const Type &T, Slot *r0) {
	std::fill_n(r0, T.width, Slot(0));
	if (is_option(T)) {
		OptionOut{ T, r0 }.set(false);
	} else if (T.kind == ValueKind::ARRAY) {
		give(r0, new_array(*T.args[0]));
	} else if (T.kind == ValueKind::DICTIONARY) {
		give(r0, new_dictionary(*T.args[0], *T.args[1]));
	} else if (T.kind == ValueKind::ENGINE) {
		Variant made;
		GDExtensionCallError error;
		gdextension_interface::variant_construct(GDExtensionVariantType(T.engine), made._native_ptr(), nullptr, 0, &error);
		take_item(T, made, r0);
	}
	// Else 0, false, 0.0, the case of number 0: no bit is set.
	return FaultKind::NONE;
}

} // namespace petrichor::library
