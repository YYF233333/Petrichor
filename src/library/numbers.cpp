#include "library/rows.gen.h"

#include <cmath>

// Primitives on numbers without a proof in lean/Ops.

using namespace godot;

namespace petrichor::library {

// The engine's own `**`: another C library can round the last digit otherwise.
double rows::powFloat(double a0, double a1) {
	static const GDExtensionPtrOperatorEvaluator power = gdextension_interface::variant_get_ptr_operator_evaluator(GDEXTENSION_VARIANT_OP_POWER, GDEXTENSION_VARIANT_TYPE_FLOAT, GDEXTENSION_VARIANT_TYPE_FLOAT);
	double result = 0;
	power(&a0, &a1, &result);
	return result;
}

// As the engine's snapped() (core/math/math_funcs.cpp:121-126; 6b1d992).
double rows::snapFloat(double a0, double a1) {
	return a1 != 0 ? std::floor(a0 / a1 + 0.5) * a1 : a0;
}

// A case's value is its number.
int64_t rows::enum_int(const Type &, Lent a0) {
	return int64_t(*a0.at);
}

} // namespace petrichor::library
