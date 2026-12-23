#include "library/rows.gen.h"

// The rows on texts: text.* of src/ops/library.e.

using namespace godot;

namespace petrichor::library {

int64_t rows::text_length(const String &a0) {
	return a0.length();
}

bool rows::text_eq(const String &a0, const String &a1) {
	return a0 == a1;
}

// By code points, as the engine orders texts (core/string/ustring.cpp:445-447;
// 6b1d992).
bool rows::text_less(const String &a0, const String &a1) {
	return a0 < a1;
}

String rows::text_concat(const String &a0, const String &a1) {
	return a0 + a1;
}

StringName rows::text_name(const String &a0) {
	return StringName(a0);
}

NodePath rows::text_path(const String &a0) {
	return NodePath(a0);
}

String rows::text_of_name(const StringName &a0) {
	return String(a0);
}

String rows::text_of_path(const NodePath &a0) {
	return String(a0);
}

// spec §3.5.3: a Unicode scalar value.
Or<String> rows::text_char(int64_t a0) {
	if (a0 < 0 || a0 > 0x10FFFF || (a0 >= 0xD800 && a0 <= 0xDFFF)) {
		return FaultKind::CharCode;
	}
	return String::chr(a0);
}

Or<int64_t> rows::text_ord(const String &a0) {
	if (a0.length() != 1) {
		return FaultKind::OrdLength;
	}
	return int64_t(a0[0]);
}

// spec §4.5.1: a negative index counts from the end.
Or<String> rows::text_at(const String &a0, int64_t a1) {
	const int64_t length = a0.length();
	const int64_t index = a1 < 0 ? a1 + length : a1;
	if (index < 0 || index >= length) {
		return FaultKind::IndexOutOfRange;
	}
	return String::chr(a0[index]);
}

// spec §3.5.1. The engine's operator says whether the text and the arguments
// agree, and prints nothing (core/variant/variant_op.h:802-811; 6b1d992).
Or<String> rows::text_format(const String &a0, List a1) {
	Variant result;
	bool valid = false;
	Variant::evaluate(Variant::OP_MODULE, a0, a1.shared(), result, valid);
	if (!valid) {
		return FaultKind::FormatArgs;
	}
	return String(result);
}

} // namespace petrichor::library
