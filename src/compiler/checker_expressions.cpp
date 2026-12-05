#include "compiler/checker_internal.h"

namespace petrichor::compiler::checking {

// What awaiting a signal gives, and its task (spec §9.5, §9.6): nothing
// without parameters, the one, or a struct of them.
static Type awaited(const Type &p_signal) {
	if (p_signal.args.size() > 1) {
		return Type::arguments(p_signal);
	}
	return p_signal.args.empty() ? Type::of(TypeKind::Void) : p_signal.args[0];
}

const char *operator_name(TokenKind p_op) {
	switch (p_op) {
		case TokenKind::Plus:
			return "+";
		case TokenKind::Minus:
			return "-";
		case TokenKind::Star:
			return "*";
		case TokenKind::StarStar:
			return "**";
		case TokenKind::Slash:
			return "/";
		case TokenKind::Percent:
			return "%";
		case TokenKind::EqualEqual:
			return "==";
		case TokenKind::BangEqual:
			return "!=";
		case TokenKind::Less:
			return "<";
		case TokenKind::LessEqual:
			return "<=";
		case TokenKind::Greater:
			return ">";
		case TokenKind::GreaterEqual:
			return ">=";
		case TokenKind::ShiftLeft:
			return "<<";
		case TokenKind::ShiftRight:
			return ">>";
		case TokenKind::Ampersand:
			return "&";
		case TokenKind::Pipe:
			return "|";
		case TokenKind::Caret:
			return "^";
		default:
			return "";
	}
}

// Whether the engine has `p_op` with null on one side and a value of type
// `p_other` on the other, which GDScript then evaluates; without it GDScript
// fails there (core/variant/variant_op.cpp:487-1032, 1049-1054; ed1daf0).
static bool null_operator(TokenKind p_op, const Type &p_other, bool p_null_left) {
	const std::string name = operator_name(p_op);
	const std::string other = p_other.builtin_name();
	const builtin::Class *type = builtin::find_class(p_null_left ? "Nil" : other);
	for (uint32_t i = 0; type && i < type->operator_count; i++) {
		const std::string right = type->operators[i].right_type;
		if (name == type->operators[i].name && (right == "Variant" || right == (p_null_left ? other : "Nil"))) {
			return true;
		}
	}
	return false;
}

// The engine's operator on values of the two types, from its table; null
// for none.
static const builtin::Operator *table_operator(TokenKind p_op, const Type &p_left, const Type &p_right) {
	const std::string left = p_left.builtin_name();
	const std::string right = p_right.builtin_name();
	const builtin::Class *type = left.empty() ? nullptr : builtin::find_class(left);
	const std::string name = operator_name(p_op);
	for (uint32_t i = 0; type && !right.empty() && i < type->operator_count; i++) {
		if (name == type->operators[i].name && right == type->operators[i].right_type) {
			return &type->operators[i];
		}
	}
	return nullptr;
}

/* Operators (spec §5.1) */

Type Checker::check_unary(Expr &r_expr) {
	const Type operand = as_int(check_value(*r_expr.left));
	if (operand.is_error()) {
		return set(r_expr, operand);
	}
	if (r_expr.op != TokenKind::Minus && r_expr.op != TokenKind::Tilde) {
		if (operand.kind == TypeKind::Bool) {
			return set(r_expr, operand);
		}
		error(r_expr.range, "\"not\" requires bool, found " + operand.to_string() + "." + truth_hint(operand, true));
		return set(r_expr, fix_truth({ { unparenthesized(r_expr.range), r_expr.left.get() } }, true));
	}
	if (operand.kind == TypeKind::Variant) {
		fail(r_expr, std::string("Cannot use ") + token_name(r_expr.op) + " on a Variant." + variant_hint());
		about(r_expr.range, { typed_by(*r_expr.left) });
		return r_expr.type;
	}
	if (r_expr.op == TokenKind::Minus) {
		if (operand.is_numeric()) {
			return set(r_expr, operand);
		}
		if (operand.kind == TypeKind::Builtin) {
			const builtin::Class *type = builtin::find_class(operand.name);
			for (uint32_t i = 0; type && i < type->operator_count; i++) {
				if (std::string(type->operators[i].name) == "unary-") {
					return set(r_expr, api_type(type->operators[i].return_type, false));
				}
			}
		}
		return fail(r_expr, "Cannot negate a value of type " + operand.to_string() + ".");
	}
	return operand.kind == TypeKind::Int ? set(r_expr, operand) : fail(r_expr, "\"~\" requires int, found " + operand.to_string() + ".");
}

// GDScript's truth test of a value of the type, written out for `p_value`
// (spec §5.4): `x != 0`, or with `p_negated` `x == 0` for `not x`. Empty for
// a Variant, whose exact test bool(type_convert(v, TYPE_BOOL)) is no idiom
// (core/variant/variant_utility.cpp:849-854; ed1daf0), and for the T? of the
// other value types.
std::string Checker::truth_test(const Type &p_type, bool p_negated, const std::string &p_value) {
	const Type type = as_int(p_type);
	const std::string compared = p_negated ? " == " : " != ";
	const std::string empty_unless = p_negated ? "" : "not ";
	const auto zero = [](const Type &p_value_type) {
		if (p_value_type.kind == TypeKind::String) {
			return std::string("\"\"");
		}
		return p_value_type.is_numeric() ? std::string("0") : std::string();
	};
	if (!zero(type).empty()) {
		return p_value + compared + zero(type);
	}
	if (type.kind == TypeKind::Option && type.args[0].kind == TypeKind::Bool) {
		return p_value + (p_negated ? " != " : " == ") + "true"; // None is false, as null is.
	}
	if (type.kind == TypeKind::Option) {
		const std::string inner = zero(type.args[0]);
		return inner.empty() ? inner : p_value + ".unwrap_or(" + inner + ")" + compared + inner;
	}
	if (type.nullable) {
		return p_value + compared + "None";
	}
	if (type.kind == TypeKind::Object) {
		return (p_negated ? "not " : "") + ("is_instance_valid(" + p_value + ")");
	}
	const std::string name = type.builtin_name();
	if (name == "Callable" || name == "Signal") {
		return empty_unless + p_value + ".is_null()";
	}
	if (name == "Array" || name == "Dictionary" || name == "StringName" || name == "NodePath" || name.rfind("Packed", 0) == 0) {
		return empty_unless + p_value + ".is_empty()";
	}
	// The others are false at their default value.
	return type.kind == TypeKind::Builtin ? p_value + compared + name + "()" : std::string();
}

// What an error that a value of the type is not a bool adds.
std::string Checker::truth_hint(const Type &p_type, bool p_negated) {
	const std::string test = truth_test(p_type, p_negated, "x");
	return test.empty() ? test : " Test it explicitly, for example " + test + ".";
}

// The test `p_test` of an @onready member that a setter reads, which may
// run before the node is ready, where GDScript reads null and this language
// fails (spec §6.5): first whether the node is ready, or with `p_negated` the
// negation of both. Empty for another value.
std::string Checker::once_ready(const Expr &p_value, const std::string &p_test, bool p_negated) const {
	const bool onready = p_value.kind == ExprKind::Name && p_value.target == Target::Member && cls.all_members[size_t(p_value.index)]->is_onready;
	if (!onready || p_test.empty() || !function || function->accessor_of.empty()) {
		return std::string();
	}
	return p_negated ? "not (is_node_ready() and " + p_test + ")" : "is_node_ready() and " + p_test;
}

// Gives the error reported last the fix that writes the truth test of each
// value over its tokens, when each has one. The type of what is tested then:
// bool, as the check goes on, or Error without the fix.
Type Checker::fix_truth(const std::vector<std::pair<TokenRange, const Expr *>> &p_values, bool p_negated) {
	std::vector<Write> writes;
	for (const auto &[range, value] : p_values) {
		const std::string ready = once_ready(*value, truth_test(value->type, false, operand(*value)), p_negated);
		writes.push_back({ range, ready.empty() ? truth_test(value->type, p_negated, operand(*value)) : ready });
		if (writes.back().second.empty()) {
			return Type::of(TypeKind::Error);
		}
	}
	fix(writes, FixKind::TruthTest);
	return Type::of(TypeKind::Bool);
}

// The result of `p_left op p_right` (spec §5.1), or Error after reporting;
// with `r_compared`, the type both sides of == are compared as, where they
// convert to it: Variant, or the deeper T? (§5.2).
Type Checker::binary_type(TokenKind p_op, const Type &p_left, const Type &p_right, const TokenRange &p_at, Type *r_compared) {
	if (p_left.is_error() || p_right.is_error()) {
		return Type::of(TypeKind::Error);
	}
	// Formats a value of any type, which enters the engine as anywhere else
	// (spec §5.1, §10.1).
	if (p_op == TokenKind::Percent && is_string_like(p_left)) {
		if (!assignable(p_right, Type::of(TypeKind::Variant))) {
			error(p_at, "Cannot format a value of type " + p_right.to_string() + "." + variant_refusal(p_right));
			return Type::of(TypeKind::Error);
		}
		return Type::of(TypeKind::String);
	}
	const bool ordering = p_op == TokenKind::Less || p_op == TokenKind::LessEqual || p_op == TokenKind::Greater || p_op == TokenKind::GreaterEqual;
	const bool equality = p_op == TokenKind::EqualEqual || p_op == TokenKind::BangEqual;
	// Ordered by LESS (spec §3.6, §5.2), the types of both sides being one:
	// `<` does not wrap a T into T?.
	if (ordering && p_left == p_right && (p_left.kind == TypeKind::Struct || p_left.kind == TypeKind::PayloadEnum || p_left.kind == TypeKind::Option || (is_typed_container(p_left) && p_left.name == "Array"))) {
		if (!has_less(p_left)) {
			error(p_at, "Values of type " + p_left.to_string() + " are not ordered: a struct or an enum with payloads is when all its fields are, T? and Array[T] when T is.");
			return Type::of(TypeKind::Error);
		}
		return Type::of(TypeKind::Bool);
	}
	// The side with fewer levels of T? is wrapped (spec §5.2).
	if (equality && (p_left.kind == TypeKind::Option || p_right.kind == TypeKind::Option)) {
		const bool left_deeper = option_depth(p_left) >= option_depth(p_right);
		if (wraps_to(left_deeper ? p_right : p_left, left_deeper ? p_left : p_right)) {
			if (r_compared) {
				*r_compared = left_deeper ? p_left : p_right;
			}
			return Type::of(TypeKind::Bool);
		}
	}
	if (p_left.kind == TypeKind::Option || p_right.kind == TypeKind::Option) {
		const Type &optional = p_left.kind == TypeKind::Option ? p_left : p_right;
		error(p_at, "The value may be None (" + optional.to_string() + "); unwrap it first.");
		return Type::of(TypeKind::Error);
	}
	// Only == and != take a Variant, by the engine's operator table when
	// the program runs (spec §3.13, §5.2).
	if (p_left.kind == TypeKind::Variant || p_right.kind == TypeKind::Variant) {
		const Type &other = p_left.kind == TypeKind::Variant ? p_right : p_left;
		if (equality && assignable(other, Type::of(TypeKind::Variant))) {
			if (r_compared) {
				*r_compared = Type::of(TypeKind::Variant);
			}
			return Type::of(TypeKind::Bool);
		}
		error(p_at, equality ? "Cannot compare a Variant with " + other.to_string() + "." : std::string("Cannot use ") + token_name(p_op) + " on a Variant." + variant_hint());
		return Type::of(TypeKind::Error);
	}
	// Objects and tasks by identity (spec §5.2), when one could be the other:
	// two classes that do not extend one another never share an object.
	if (equality && p_left.kind == p_right.kind && (p_left.kind == TypeKind::Object || p_left.kind == TypeKind::Task)) {
		Type left = p_left;
		Type right = p_right;
		left.nullable = right.nullable = false;
		if (left.is_interface || right.is_interface || assignable(left, right) || assignable(right, left)) {
			return Type::of(TypeKind::Bool);
		}
		const bool object = left.kind == TypeKind::Object;
		error(p_at, left.to_string() + " and " + right.to_string() + (object ? " are never the same object, since neither class extends the other." : " are never the same task, since neither result type is the other."));
		return Type::of(TypeKind::Error);
	}
	if (p_left.kind == TypeKind::Enum || p_right.kind == TypeKind::Enum) {
		return binary_type(p_op, as_int(p_left), as_int(p_right), p_at);
	}
	if (p_left.is_primitive() && p_right.is_primitive()) {
		return primitive_binary_type(p_op, p_left, p_right, p_at);
	}
	// Structs compare field by field (spec §3.6), enums with payloads by
	// variant and then so (§3.7).
	if ((p_left.kind == TypeKind::Struct || p_left.kind == TypeKind::PayloadEnum) && equality && p_left == p_right) {
		return Type::of(TypeKind::Bool);
	}
	// Other value types follow the engine's operator table.
	const std::string left = p_left.builtin_name();
	const std::string right = p_right.builtin_name();
	// The sum of two arrays typed alike is typed so too, in the engine and in
	// GDScript's static checks (core/variant/variant_op.h:665-667,
	// modules/gdscript/gdscript_analyzer.cpp:6301-6307).
	if (p_op == TokenKind::Plus && left == "Array" && right == "Array" && !p_left.args.empty() && p_left.args == p_right.args) {
		return p_left;
	}
	if (equality && left == "Array" && right == "Array" && !p_left.args.empty() && !p_right.args.empty() && p_left.args[0] != p_right.args[0]) {
		// The engine compares elements only of the same type (spec §5.2).
		error(p_at, p_left.to_string() + " and " + p_right.to_string() + " are equal only when both are empty, so comparing them is an error.");
		return Type::of(TypeKind::Error);
	}
	if (const builtin::Operator *op = table_operator(p_op, p_left, p_right)) {
		return api_type(op->return_type, false);
	}
	error(p_at, std::string("Invalid operands ") + p_left.to_string() + " and " + p_right.to_string() + " for " + token_name(p_op) + ".");
	return Type::of(TypeKind::Error);
}

Type Checker::primitive_binary_type(TokenKind p_op, const Type &p_left, const Type &p_right, const TokenRange &p_at) {
	const bool numeric = p_left.is_numeric() && p_right.is_numeric();
	const bool both_int = p_left.kind == TypeKind::Int && p_right.kind == TypeKind::Int;
	const Type number = Type::of(both_int ? TypeKind::Int : TypeKind::Float);
	switch (p_op) {
		case TokenKind::Plus:
			if (p_left.kind == TypeKind::String && p_right.kind == TypeKind::String) {
				return p_left;
			}
			[[fallthrough]];
		case TokenKind::Minus:
		case TokenKind::Star:
		case TokenKind::StarStar:
		case TokenKind::Slash:
			if (numeric) {
				return number;
			}
			break;
		case TokenKind::Percent:
			if (both_int) {
				return number;
			}
			if (numeric) {
				error(p_at, "\"%\" requires int operands; use fmod() for float.");
				return Type::of(TypeKind::Error);
			}
			break;
		case TokenKind::ShiftLeft:
		case TokenKind::ShiftRight:
		case TokenKind::Ampersand:
		case TokenKind::Pipe:
		case TokenKind::Caret:
			if (both_int) {
				return number;
			}
			break;
		case TokenKind::Less:
		case TokenKind::LessEqual:
		case TokenKind::Greater:
		case TokenKind::GreaterEqual:
			// Strings, and bools by < and >, as the engine orders them.
			if (numeric || table_operator(p_op, p_left, p_right)) {
				return Type::of(TypeKind::Bool);
			}
			break;
		case TokenKind::EqualEqual:
		case TokenKind::BangEqual:
			if (numeric || (p_left == p_right && (p_left.kind == TypeKind::Bool || p_left.kind == TypeKind::String))) {
				return Type::of(TypeKind::Bool);
			}
			error(p_at, "Cannot compare " + p_left.to_string() + " with " + p_right.to_string() + ".");
			return Type::of(TypeKind::Error);
		default:
			break;
	}
	error(p_at, std::string("Invalid operands ") + p_left.to_string() + " and " + p_right.to_string() + " for " + token_name(p_op) + ".");
	return Type::of(TypeKind::Error);
}

Type Checker::check_binary(Expr &r_expr) {
	const bool equality = r_expr.op == TokenKind::EqualEqual || r_expr.op == TokenKind::BangEqual;
	if (equality && (r_expr.left->kind == ExprKind::NoneLiteral || r_expr.right->kind == ExprKind::NoneLiteral)) {
		return check_none_comparison(r_expr);
	}
	if (r_expr.op == TokenKind::In) {
		return check_in(r_expr);
	}
	const Type left = check_value(*r_expr.left);
	Type right;
	if (r_expr.op == TokenKind::And || r_expr.op == TokenKind::Or) {
		// The right side runs only when the left is true (and) or false
		// (or), and narrows accordingly (spec §5.4).
		const Facts facts = facts_of(*r_expr.left);
		narrowed.push_back(r_expr.op == TokenKind::And ? facts.when_true : facts.when_false);
		right = check_value(*r_expr.right);
		narrowed.pop_back();
		if (left.is_error() || right.is_error()) {
			return set(r_expr, Type::of(TypeKind::Error));
		}
		if (left.kind == TypeKind::Bool && right.kind == TypeKind::Bool) {
			return set(r_expr, left);
		}
		std::vector<std::pair<TokenRange, const Expr *>> tested;
		std::string hint;
		for (const Expr *side : { r_expr.left.get(), r_expr.right.get() }) {
			if (side->type.kind != TypeKind::Bool) {
				tested.push_back({ side->range, side });
				hint = hint.empty() ? truth_hint(side->type, false) : hint;
			}
		}
		error(r_expr.range, std::string(token_name(r_expr.op)) + " requires bool operands, found " + left.to_string() + " and " + right.to_string() + "." + hint);
		about_variant(r_expr.range, *r_expr.left, *r_expr.right);
		return set(r_expr, fix_truth(tested, false));
	} else if (r_expr.op == TokenKind::Percent && is_string_like(left)) {
		// The values to format, of any types (spec §5.1).
		right = check_value(*r_expr.right, Type::builtin("Array"));
	} else {
		// Ok(v) and Err(e) take their type from the Result they are compared
		// with (spec §3.5).
		right = check_value(*r_expr.right, left.is_result() ? left : Type::of(TypeKind::Error));
	}
	keep_numbers(r_expr.op, *r_expr.left, left, *r_expr.right, right);
	Type compared = Type::of(TypeKind::Error);
	const size_t reported = errors.size();
	const Type type = binary_type(r_expr.op, left, right, r_expr.range, &compared);
	if (errors.size() > reported) {
		about_variant(r_expr.range, *r_expr.left, *r_expr.right);
	}
	// A T? that GDScript fails on as null there, as the unwrap does.
	const std::string message = errors.size() > reported ? errors.back().message : std::string();
	const bool unwrap_first = message.size() > 16 && message.compare(message.size() - 16, 16, "unwrap it first.") == 0;
	for (std::unique_ptr<Expr> *side : { &r_expr.left, &r_expr.right }) {
		const Type &other = (side == &r_expr.left ? r_expr.right : r_expr.left)->type;
		const Type taken = other.kind == TypeKind::Option ? other.args[0] : other;
		if (unwrap_first && (*side)->type.kind == TypeKind::Option && !taken.builtin_name().empty() && !null_operator(r_expr.op, taken, side == &r_expr.left)) {
			fix_unwrap(*side);
		}
	}
	const bool variant = compared.kind == TypeKind::Variant;
	r_expr.target = variant ? Target::VariantEqual : Target::None;
	r_expr.param_types = variant || compared.is_error() ? std::vector<Type>() : std::vector<Type>{ compared, compared };
	return set(r_expr, type);
}

// Whether reading the value does nothing else: a name, or a member of one,
// without a call or an index.
bool Checker::plain_read(const Expr &p_value) {
	if (p_value.kind == ExprKind::Name || p_value.kind == ExprKind::Self) {
		return true;
	}
	return p_value.kind == ExprKind::Member && p_value.base && plain_read(*p_value.base);
}

// `x == None` and `x != None` (spec §5.2), which narrow x (§5.4).
Type Checker::check_none_comparison(Expr &r_expr) {
	Expr &value = r_expr.left->kind == ExprKind::NoneLiteral ? *r_expr.right : *r_expr.left;
	Expr &literal = r_expr.left->kind == ExprKind::NoneLiteral ? *r_expr.left : *r_expr.right;
	const Type type = check_value(value);
	set(literal, type);
	if (type.is_error()) {
		return set(r_expr, type);
	}
	if (!type.is_optional() && type.kind != TypeKind::Variant) {
		const std::string hint = type.kind == TypeKind::Object ? " Check whether it is alive with is_instance_valid(x), or make its type " + type.to_string() + "?." : "";
		error(r_expr.range, "A value of type " + type.to_string() + " is never None." + hint);
		if (type.kind == TypeKind::Object) {
			// GDScript's x == null is true of a freed object too
			// (core/variant/variant_op.h:484-488; ed1daf0).
			const std::string valid = "is_instance_valid(" + cls.source->text_of(value.range) + ")";
			const std::string ready = once_ready(value, valid, r_expr.op != TokenKind::BangEqual);
			fix({ { unparenthesized(r_expr.range), ready.empty() ? (r_expr.op == TokenKind::BangEqual ? "" : "not ") + valid : ready } }, FixKind::InstanceValid);
			if (const TypeRef *written = type_written_for(value)) {
				fix_optional(*written);
			}
			return set(r_expr, Type::of(TypeKind::Bool));
		}
		// GDScript's == null is false of a built-in value, and != true
		// (core/variant/variant_op.cpp:533-571, 655-693; ed1daf0), as written
		// where reading the value does nothing else.
		const bool builtin = type.kind == TypeKind::Bool || type.kind == TypeKind::Int || type.kind == TypeKind::Float || type.kind == TypeKind::String || type.kind == TypeKind::Builtin || type.kind == TypeKind::Enum;
		if (builtin && plain_read(value)) {
			fix({ { unparenthesized(r_expr.range), r_expr.op == TokenKind::BangEqual ? "true" : "false" } }, FixKind::NeverNone);
			return set(r_expr, Type::of(TypeKind::Bool));
		}
		return set(r_expr, Type::of(TypeKind::Error));
	}
	if (literal.op == TokenKind::Null && type.is_two_level()) {
		const std::string op = r_expr.op == TokenKind::BangEqual ? " != " : " == ";
		const bool get = value.kind == ExprKind::Call && value.target == Target::GetOrNone;
		error(r_expr.range, "In GDScript, null here stands for both levels of the " + type.to_string() + ". Test the outer level with x" + op + "None, or both with " + (get ? "d.get(k, null)" : "x.unwrap_or(null)") + op + "null.");
		const uint32_t begin = cls.source->begin(value.range);
		const std::string text = cls.source->text_of(value.range);
		const size_t key_end = get ? cls.source->end(value.args.back()->range) - begin : 0;
		fix({ { value.range, get ? text.substr(0, key_end) + ", null" + text.substr(key_end) : operand(value) + ".unwrap_or(null)" } }, FixKind::BothLevels);
		return set(r_expr, Type::of(TypeKind::Bool));
	}
	r_expr.target = Target::NoneComparison;
	return set(r_expr, Type::of(TypeKind::Bool));
}

// `x in c` (spec §5.1): c.has(x) of an Array, a Dictionary or a packed
// array, c.contains(x) of a String or StringName, so x takes the type
// those take; or, on an object, whether the engine finds a member named x.
Type Checker::check_in(Expr &r_expr) {
	const Type container = check_value(*r_expr.right);
	if (container.is_error()) {
		check_value(*r_expr.left);
		return set(r_expr, Type::of(TypeKind::Error));
	}
	if (container.kind == TypeKind::Variant) {
		check_value(*r_expr.left);
		fail(r_expr, "Cannot look for a value in a Variant." + variant_hint());
		about(r_expr.range, { typed_by(*r_expr.right) });
		return r_expr.type;
	}
	if (container.kind == TypeKind::Object) {
		const Type name = check_value(*r_expr.left);
		if (container.nullable) {
			fail(r_expr, "The value may be None (" + container.to_string() + "); unwrap it first.");
			// GDScript fails there as the unwrap does: the engine has no `in`
			// with null on the right (core/variant/variant_op.cpp:922-1032; ed1daf0).
			fix_unwrap(r_expr.right);
			return r_expr.type;
		}
		if (!name.is_error() && !is_string_like(name)) {
			error(r_expr.left->range, "\"in\" on an object looks for a member by name, a String or StringName, not " + name.to_string() + ".");
			return set(r_expr, Type::of(TypeKind::Error));
		}
		r_expr.target = Target::HasMember;
		return set(r_expr, Type::of(TypeKind::Bool));
	}
	const std::string base = container.kind == TypeKind::String ? std::string("String") : container.builtin_name();
	const bool text = base == "String" || base == "StringName";
	const bool listed = base == "Array" || base == "Dictionary" || base.rfind("Packed", 0) == 0;
	const builtin::Class *type = text || listed ? builtin::find_class(base) : nullptr;
	const builtin::Method *method = type ? builtin::find_method(*type, text ? "contains" : "has") : nullptr;
	if (!method || method->argument_count != 1) {
		const Type value = check_value(*r_expr.left);
		if (container.kind == TypeKind::Option) {
			fail(r_expr, "The value may be None (" + container.to_string() + "); unwrap it first.");
			fix_unwrap(r_expr.right);
			return r_expr.type;
		}
		return value.is_error() ? set(r_expr, value) : fail(r_expr, "Invalid operands " + value.to_string() + " and " + container.to_string() + " for \"in\".");
	}
	r_expr.engine_params = { api_type(method->arguments[0].type, false) };
	Type element = r_expr.engine_params[0];
	if ((base == "Array" || base == "Dictionary") && !container.args.empty()) {
		element = container.args[0]; // The element or key type (spec §3.8).
	}
	const Type value = check_value(*r_expr.left, element);
	if (!value.is_error() && !assignable(value, element)) {
		std::string message = "\"in\" looks for a value of type " + element.to_string() + " in " + container.to_string() + ", not " + value.to_string() + ".";
		if (value.kind == TypeKind::Float && element.kind == TypeKind::Int) {
			message += " Convert explicitly with int(x).";
		}
		error(r_expr.left->range, message);
		return set(r_expr, Type::of(TypeKind::Error));
	}
	r_expr.target = Target::Contains;
	r_expr.owner = base;
	r_expr.text = method->name;
	r_expr.param_types = { element };
	// Through an untyped view, checked as the program runs (spec §3.8).
	r_expr.checks_elements = (base == "Array" || base == "Dictionary") && container.args.empty();
	return set(r_expr, Type::of(TypeKind::Bool));
}

// `x is T` (spec §5.4).
Type Checker::check_type_test(Expr &r_expr) {
	const Type value = check_value(*r_expr.left);
	const Type tested = resolve(r_expr.cast_type, false);
	if (value.is_error() || tested.is_error()) {
		return set(r_expr, Type::of(TypeKind::Error));
	}
	// What a Variant holds, or of an untyped container, whether it is typed
	// so (spec §3.8, §3.13).
	const bool untyped = value.kind == TypeKind::Builtin && value.args.empty() && is_typed_container(tested) && tested.name == value.name;
	if (value.kind == TypeKind::Variant || untyped) {
		const bool object = tested.kind == TypeKind::Object && !tested.nullable;
		if (!object && !testable(tested)) {
			return fail(r_expr, "is tests classes and built-in types, not " + tested.to_string() + ".");
		}
		r_expr.tested = tested;
		return set(r_expr, Type::of(TypeKind::Bool));
	}
	// get(k) of an untyped Dictionary gives None for a missing key, which
	// GDScript's gives as null, as get(k, null) does (spec §3.8); is then
	// tests what is there.
	const Expr &get = *r_expr.left;
	const bool testable_type = (tested.kind == TypeKind::Object && !tested.nullable) || testable(tested);
	if (value.kind == TypeKind::Option && value.args[0].kind == TypeKind::Variant && get.kind == ExprKind::Call && get.target == Target::GetOrNone && get.args.size() == 1 && testable_type) {
		fail(r_expr, "get(k) gives a Variant?, None for a missing key, whose value is cannot test; test get(k, null), which gives null for it as GDScript's get() does.");
		fix({ { get.args[0]->range, cls.source->text_of(get.args[0]->range) + ", null" } }, FixKind::GetNull);
		r_expr.tested = tested;
		return set(r_expr, Type::of(TypeKind::Bool));
	}
	if (tested.kind != TypeKind::Object || tested.nullable) {
		return fail(r_expr, "is tests classes, not " + tested.to_string() + ".");
	}
	if (value.kind != TypeKind::Object) {
		return fail(r_expr, "is tests objects, not " + value.to_string() + ".");
	}
	if (!related(value, tested)) {
		return fail(r_expr, value.name + " and " + tested.name + " are unrelated classes; is would always be false.");
	}
	r_expr.tested = tested;
	return set(r_expr, Type::of(TypeKind::Bool));
}

// A built-in type whose values a Variant tells by their engine type, a
// container by the types the engine keeps for it (spec §3.8).
bool Checker::testable(const Type &p_type) {
	if (p_type.is_primitive()) {
		return true;
	}
	if (p_type.kind != TypeKind::Builtin || is_boxed(p_type)) {
		return false;
	}
	return std::none_of(p_type.args.begin(), p_type.args.end(), [](const Type &p_arg) { return p_arg.is_interface || is_typed_container(p_arg); });
}

/* Narrowing (spec §5.4) */

Checker::Facts Checker::facts_of(const Expr &p_condition) const {
	Facts facts;
	if (p_condition.type.is_error()) {
		return facts;
	}
	switch (p_condition.kind) {
		case ExprKind::Binary:
			if (p_condition.target == Target::NoneComparison) {
				const Expr &value = p_condition.left->kind == ExprKind::NoneLiteral ? *p_condition.right : *p_condition.left;
				const int local = tested_local(value);
				if (local >= 0) {
					(p_condition.op == TokenKind::BangEqual ? facts.when_true : facts.when_false)[local] = value.type.unwrapped();
				}
			} else if (p_condition.op == TokenKind::And) {
				facts.when_true = facts_of(*p_condition.left).when_true;
				for (const auto &fact : facts_of(*p_condition.right).when_true) {
					facts.when_true[fact.first] = fact.second;
				}
			} else if (p_condition.op == TokenKind::Or) {
				facts.when_false = facts_of(*p_condition.left).when_false;
				for (const auto &fact : facts_of(*p_condition.right).when_false) {
					facts.when_false[fact.first] = fact.second;
				}
			}
			break;
		case ExprKind::Unary:
			if (p_condition.op == TokenKind::Not) {
				const Facts inner = facts_of(*p_condition.left);
				facts.when_true = inner.when_false;
				facts.when_false = inner.when_true;
			}
			break;
		case ExprKind::TypeTest: {
			const int local = tested_local(*p_condition.left);
			if (local >= 0) {
				(p_condition.bool_value ? facts.when_false : facts.when_true)[local] = p_condition.tested;
			}
			break;
		}
		case ExprKind::Name:
			// An object's T? is an error here, which its fix `x != None` makes
			// right. Narrowed as by that, what the fix makes right goes too.
			if (tested_local(p_condition) >= 0 && p_condition.type.kind == TypeKind::Object && p_condition.type.nullable) {
				facts.when_true[tested_local(p_condition)] = p_condition.type.unwrapped();
			}
			break;
		default:
			break;
	}
	return facts;
}

// The narrowed type of a local, if any; the innermost fact wins.
const Type *Checker::narrowed_in(const std::vector<std::unordered_map<int, Type>> &p_narrowed, int p_local) {
	for (auto map = p_narrowed.rbegin(); map != p_narrowed.rend(); ++map) {
		const auto found = map->find(p_local);
		if (found != map->end()) {
			return &found->second;
		}
	}
	return nullptr;
}

// An assignment ends what was known about the local, also in the
// enclosing blocks.
void Checker::forget(int p_local) {
	for (auto &map : narrowed) {
		map.erase(p_local);
	}
}

// A Callable that a function value goes into is of that function's type.
void Checker::narrow_by_value(int p_local, const Type &p_value) {
	if (p_value.kind == TypeKind::Function && function->locals[p_local].type == Type::builtin("Callable")) {
		narrowed.back()[p_local] = p_value;
	}
}

void Checker::add_facts(const std::unordered_map<int, Type> &p_facts) {
	for (const auto &fact : p_facts) {
		narrowed.back()[fact.first] = fact.second;
	}
}

// Before a loop: what its body assigns is not known on the next iteration.
void Checker::forget_assigned(const Block &p_block) {
	for (const auto &stmt : p_block) {
		if (stmt->kind == StmtKind::Assign && stmt->target->kind == ExprKind::Name) {
			const int local = find_local(stmt->target->text);
			if (local >= 0) {
				forget(local);
			}
		}
		forget_assigned(stmt->body);
		forget_assigned(stmt->else_body);
		for (const MatchBranch &branch : stmt->branches) {
			forget_assigned(branch.body);
		}
	}
}

// Ends on every path with return, or, when `p_or_jump`, also with break or
// continue, so that it leaves the block.
bool Checker::always_ends(const Block &p_block, bool p_or_jump) {
	if (p_block.empty()) {
		return false;
	}
	const Stmt &last = *p_block.back();
	if (last.kind == StmtKind::Return || (p_or_jump && (last.kind == StmtKind::Break || last.kind == StmtKind::Continue))) {
		return true;
	}
	if (last.kind == StmtKind::Match) {
		// Some branch takes every value, and every branch leaves.
		for (const MatchBranch &branch : last.branches) {
			if (!always_ends(branch.body, p_or_jump)) {
				return false;
			}
		}
		return last.exhaustive;
	}
	return last.kind == StmtKind::If && always_ends(last.body, p_or_jump) && always_ends(last.else_body, p_or_jump);
}

/* Lambdas (spec §3.11) */

// `func(x): body` (spec §3.11): code of the function around it, checked
// as a function of its own. Its parameters take the types of the function
// type it goes to, unless written, and its return type is what it returns
// (§4.6). Checked once, also when a call checks its arguments again.
Type Checker::check_lambda(Expr &r_expr, const Type &p_expected) {
	FuncDecl &lambda = *r_expr.function;
	if (lambda.checked) {
		return r_expr.type;
	}
	lambda.checked = true;
	if (in_constant) {
		return fail(r_expr, "A lambda is not a constant expression.");
	}
	lambda.is_static = function ? function->is_static : static_initializing >= 0;
	// A function type has no rest parameter (spec §4.6). Those after the
	// type's parameters have default values.
	const bool typed_by_expected = p_expected.kind == TypeKind::Function && p_expected.args.size() <= lambda.params.size() + 1 && !lambda.has_rest();
	for (size_t i = 0; i < lambda.params.size(); i++) {
		ParamDecl &param = lambda.params[i];
		if (param.declared_type) {
			param.type = resolve(*param.declared_type, false);
		} else if (typed_by_expected && i + 1 < p_expected.args.size()) {
			param.type = p_expected.args[i + 1];
		} else if (!param.infers_type) {
			untyped(param, ": nothing the lambda goes to gives one");
		}
	}
	lambda.inference = FuncDecl::Inference::Done;
	check_rest(lambda);
	check_defaults(lambda);
	Returns inferred;
	if (typed_by_expected) {
		inferred.expected = p_expected.args[0];
	}
	if (lambda.return_type_ref) {
		lambda.return_type = resolve(*lambda.return_type_ref, true);
	}
	CheckContext inner;
	inner.function = &lambda;
	inner.scopes = { {} };
	inner.structure = structure;
	inner.structure_type = structure_type;
	inner.field_default = field_default;
	inner.returns = lambda.return_type_ref ? nullptr : &inferred;
	enclosing.push_back({ std::exchange(context(), std::move(inner)), &r_expr, p_expected });
	declare_params(lambda, true);
	check_block(lambda.body);
	if (!lambda.return_type_ref) {
		lambda.return_type = inferred.type.value_or(Type::of(TypeKind::Void));
		if (inferred.type && inferred.bare) {
			error(r_expr.range, function_label() + " returns a value on some paths and none on others.");
		}
		if (partial(lambda.return_type)) {
			const Type &left = lambda.return_type;
			const std::string missing = !left.is_result() ? "which T? None is" : (left.args[0].is_error() ? "what Ok(...) holds" : "what Err(...) holds");
			error(r_expr.range, function_label() + " needs a return type: what it returns does not say " + missing + ".");
			lambda.return_type = Type::of(TypeKind::Error);
		}
		for (Expr *value : inferred.values) {
			if (partial(value->type)) {
				set(*value, lambda.return_type);
			}
			expect_scene_fits(*value, lambda.return_type);
		}
	}
	if (lambda.return_type.kind != TypeKind::Void && !lambda.return_type.is_error() && !always_ends(lambda.body, false)) {
		error(r_expr.range, "Not all paths of " + (lambda.name.empty() ? std::string("the lambda") : "the lambda \"" + lambda.name + "\"") + " return a value.");
	}
	// Its task keeps the result as the engine does (§9.8).
	const std::string loss = lambda.is_async ? encoding_loss(lambda.return_type, "the engine", false) : std::string();
	if (!loss.empty()) {
		error(r_expr.range, function_label() + " returns " + lambda.return_type.to_string() + ", but " + loss);
	}
	context() = std::move(enclosing.back());
	enclosing.pop_back();

	return set(r_expr, function_type(lambda));
}

// The lambda or method value with a rest parameter that the value is, a
// Callable (spec §4.6).
const FuncDecl *Checker::rest_function(const Expr &p_value) {
	const bool method = p_value.target == Target::MethodValue || p_value.target == Target::StaticValue || p_value.target == Target::StructMethodValue || p_value.target == Target::NewValue;
	const FuncDecl *declared = p_value.kind == ExprKind::Lambda ? p_value.function.get() : (method ? p_value.callee : nullptr);
	return declared && declared->has_rest() ? declared : nullptr;
}

// A function connected to a signal takes what the signal passes (spec §4.7).
void Checker::check_handler(const Expr &p_handler, const Type &p_signal) {
	const Type &handler = p_handler.type;
	if (handler.is_error()) {
		return;
	}
	// A method, or one with arguments bound after those the signal passes.
	const Expr &method = p_handler.target == Target::BindArguments ? *p_handler.base : p_handler;
	const FuncDecl *callee = method.target == Target::MethodValue || method.target == Target::StaticValue ? method.callee : nullptr;
	for (size_t i = 0; callee && i < p_signal.args.size() && i < callee->params.size(); i++) {
		flow(callee->params[i].slot, p_signal.args[i], p_handler.range);
	}
	// A Callable is checked by its declaration.
	const FuncDecl *declared = rest_function(p_handler);
	if (!declared && handler.kind != TypeKind::Function) {
		error(p_handler.range, "A signal is connected to a function value, such as a method name, whose parameters it can check; found " + handler.to_string() + ".");
		// Callable(obj, "m") is the method itself, obj.m, which GDScript reads
		// as that Callable (core/variant/callable.cpp:392,
		// modules/gdscript/gdscript.cpp:1660-1662; ed1daf0).
		const auto method_itself = [&](const Expr &p_callable) {
			const bool named = p_callable.kind == ExprKind::Call && p_callable.target == Target::NamedCallable && p_callable.args.size() == 2 && p_callable.args[1]->kind == ExprKind::StringLiteral;
			const Expr *object = named ? p_callable.args[0].get() : nullptr;
			return !named ? std::string() : (object->kind == ExprKind::Self ? std::string() : operand(*object) + ".") + p_callable.args[1]->text;
		};
		if (const std::string itself = method_itself(p_handler); !itself.empty()) {
			fix({ { p_handler.range, itself } }, FixKind::MemberItself);
		}
		// So does a local declared with one and not assigned again, which then
		// holds the method as a function value.
		const Stmt *declared = nullptr;
		bool again = false;
		const auto walk = [&](const Block &p_block, const auto &p_self) -> void {
			for (const std::unique_ptr<Stmt> &stmt : p_block) {
				const bool names = (stmt->kind == StmtKind::Var || stmt->kind == StmtKind::For) && stmt->name == p_handler.text;
				declared = names && stmt->local == p_handler.index && !declared ? stmt.get() : declared;
				again = again || (names && stmt.get() != declared) || (stmt->kind == StmtKind::Assign && stmt->target->kind == ExprKind::Name && stmt->target->text == p_handler.text);
				p_self(stmt->body, p_self);
				p_self(stmt->else_body, p_self);
				for (const MatchBranch &branch : stmt->branches) {
					p_self(branch.body, p_self);
				}
			}
		};
		if (p_handler.kind == ExprKind::Name && p_handler.target == Target::Local && function) {
			walk(function->body, walk);
		}
		const std::string itself = declared && !again && declared->kind == StmtKind::Var && declared->value ? method_itself(*declared->value) : std::string();
		if (!itself.empty()) {
			fix({ { { declared->name_token, declared->value->range.last }, declared->name + " := " + itself } }, FixKind::MemberItself);
		}
		return;
	}
	const Signature taking = declared ? signature_of(*declared) : Signature::of(handler);
	const std::string shown = declared ? signature_text(*declared) : handler.to_string();
	Signature passed;
	passed.params = p_signal.args;
	const Misfit misfit = compiler::misfit(taking, passed, [&](const Type &p_from, const Type &p_to) { return assignable(p_from, p_to); });
	if (misfit.counts) {
		error(p_handler.range, p_signal.to_string() + " passes " + std::to_string(p_signal.args.size()) + " argument(s), but " + shown + " takes " + argument_count(taking) + ".");
	} else if (!misfit.arguments.empty()) {
		const size_t i = misfit.arguments[0];
		error(p_handler.range, p_signal.to_string() + " passes " + p_signal.args[i].to_string() + " as argument " + std::to_string(i + 1) + ", which " + shown + " does not take.");
		const FuncDecl *function = method.kind == ExprKind::Lambda ? method.function.get() : callee;
		fix_taking_none(p_signal.args[i], function && i < function->params.size() ? &function->params[i] : nullptr, method.owner);
	}
}

/* Option and Result (spec §3.4, §3.5) */

// A signature of LANGUAGE_FUNCTIONS, with T and E, and T? and E?, spelled as
// the types the receiver holds; E stays without `p_e`.
static std::string spelled(const char *p_text, const Type &p_t, const Type *p_e) {
	std::string text;
	for (const char *c = p_text; *c; c++) {
		const Type *named = *c == 'T' ? &p_t : (*c == 'E' ? p_e : nullptr);
		if (!named || (c > p_text && std::isalnum(static_cast<unsigned char>(c[-1]))) || std::isalnum(static_cast<unsigned char>(c[1]))) {
			text += *c;
			continue;
		}
		const bool optional = c[1] == '?';
		text += optional ? optional_of(*named).to_string() : named->to_string();
		c += optional;
	}
	return text;
}

// A method of T? or Result[T, E] (spec §3.4, §3.5), as Rust's, typed by what
// it gives on each side. One that takes a function calls it only on the side
// it is for. ok_or() takes the error type from the Result expected, if any.
Type Checker::check_language_method(Expr &r_expr, const Type &p_base, const Type &p_expected) {
	const std::string &name = r_expr.text;
	const bool of_result = p_base.is_result();
	const LanguageFunction *method = language_function(of_result ? LanguageFunction::Of::Result : LanguageFunction::Of::Option, name);
	if (!method && of_result) {
		return fail_receiver(r_expr, p_base.to_string() + " has no method \"" + name + "()\".");
	}
	if (!method) {
		fail_receiver(r_expr, "The value may be None (" + p_base.to_string() + "); check it before calling \"" + name + "()\".");
		// The check goes on with what it gives unwrapped (architecture §2.1).
		Type given = Type::of(TypeKind::Error);
		fix_owner(*r_expr.base, builtin::MemberName::Kind::Method, name);
		fix_parent(*r_expr.base, builtin::MemberName::Kind::Method, name);
		fix_unwrap(r_expr.base, [&] {
			given = type_method_call(r_expr, p_expected);
			return true;
		});
		// GDScript calls a method that the class does not have by name.
		const Type inner = p_base.unwrapped();
		const ClassDecl *decl = is_script_path(inner.script) ? script_decl(inner.script) : nullptr;
		const bool known = inner.kind == TypeKind::Object && ((decl && find_named(decl->all_functions, name)) || engine.find_method(inner.engine_class(), name));
		if (inner.kind == TypeKind::Variant || (inner.kind == TypeKind::Object && !known)) {
			call_by_name(r_expr);
		}
		return set(r_expr, given);
	}
	refer(r_expr.name_token, language_id(of_result ? "Result" : "Option", name));
	r_expr.target = Target::LanguageMethod;
	r_expr.language = method;
	// What each side holds: T, then E or nothing.
	const Type held[2] = { of_result ? p_base.args[0] : p_base.unwrapped(), of_result ? p_base.args[1] : Type::of(TypeKind::Void) };
	const Type &value = held[0];
	const std::string takes = spelled(method->takes, value, of_result ? &held[1] : nullptr);
	hint(r_expr, [&](int p_current) { return signature(name, *method->takes ? std::vector<std::string>{ takes } : std::vector<std::string>(), false, p_current, spelled(method->returns, value, of_result ? &held[1] : nullptr)); });
	// The side that calls the function passed, if one does.
	const int side = method->sides[0] == Gives::Called || method->sides[0] == Gives::WrappedCalled || method->sides[0] == Gives::Filtered ? 0 : 1;
	const Gives gives = method->sides[side];
	const Gives other = method->sides[1 - side];
	if (method->sides[1] == Gives::WrappedArgument) {
		// ok_or()
		const Type wanted = p_expected.is_result() ? p_expected.args[1] : Type::of(TypeKind::Error);
		if (r_expr.args.size() != 1) {
			return fail_call(r_expr, "Function \"ok_or()\" takes 1 argument(s), " + std::to_string(r_expr.args.size()) + " given.");
		}
		Expr &arg = *r_expr.args[0];
		Type failure = check_value(arg, wanted);
		if (!wanted.is_error()) {
			expect_assignable(arg, failure, wanted, "pass");
			failure = wanted;
		}
		if (failure.kind == TypeKind::None) {
			return fail(r_expr, "ok_or(None) needs the Result type it makes, from where it goes.");
		}
		r_expr.param_types.push_back(failure);
		return set(r_expr, failure.is_error() ? failure : Type::result(value, failure));
	}
	if (gives != Gives::Called && gives != Gives::WrappedCalled && gives != Gives::Filtered) {
		// What a side holds, as a T? for ok() and err(), or the receiver;
		// unwrap_or() and or() take one more of it, expect() a message.
		const bool to_option = of_result && (method->sides[0] == Gives::Default || method->sides[1] == Gives::Default);
		const Type result = method->sides[0] == Gives::Self ? p_base : (to_option ? optional_of(held[method->sides[0] == Gives::Default]) : value);
		const std::vector<Type> params = method->sides[1] == Gives::Argument ? std::vector<Type>{ result } : (*method->takes ? std::vector<Type>{ Type::of(TypeKind::String) } : std::vector<Type>());
		check_arguments(r_expr, params, int(params.size()), false);
		if (!of_result && method->sides[1] == Gives::Default && !value.is_optional()) {
			return fail_call(r_expr, p_base.to_string() + " has no method \"flatten()\", which makes a T?? into a T?.");
		}
		return set(r_expr, result);
	}
	// The function, called on the side it is for, of what the side holds, or
	// of nothing on None. What it returns when the method says: the type the
	// other side gives, some U? as and_then() of T? returns, or a Result that
	// keeps the other side's type; which its returns say.
	const std::vector<Type> params = of_result || side == 0 ? std::vector<Type>{ held[side] } : std::vector<Type>();
	Type wanted = Type::of(TypeKind::Error);
	if (gives == Gives::Filtered) {
		wanted = Type::of(TypeKind::Bool);
	} else if (gives == Gives::Called) {
		const Type open = Type::of(TypeKind::Error);
		wanted = other == Gives::Inner ? value : (other == Gives::Self ? p_base : (other == Gives::Default ? Type::option(open) : (side == 0 ? Type::result(open, held[1]) : Type::result(value, open))));
	}
	const std::optional<Type> returned = check_function_argument(r_expr, params, wanted);
	if (!returned || returned->is_error()) {
		return set(r_expr, Type::of(TypeKind::Error));
	}
	const size_t kept = wanted.is_result() && wanted.args[0].is_error() ? 1 : 0;
	const bool fits = wanted.is_error() ? returned->kind != TypeKind::Void : (!partial(wanted) ? assignable(*returned, wanted) : (wanted.is_result() ? returned->is_result() && returned->args[kept] == wanted.args[kept] : returned->is_optional()));
	if (!fits) {
		error(r_expr.args[0]->range, "The function passed to " + name + "() returns " + returned->to_string() + ", not " + takes.substr(takes.find("-> ") + 3) + ".");
		return set(r_expr, Type::of(TypeKind::Error));
	}
	if (gives == Gives::Filtered) {
		return set(r_expr, p_base);
	}
	if (gives == Gives::WrappedCalled) {
		return set(r_expr, !of_result && other == Gives::Default ? optional_of(*returned) : (side == 0 ? Type::result(*returned, held[1]) : Type::result(value, *returned)));
	}
	return set(r_expr, partial(wanted) ? *returned : wanted);
}

// `Some(v)` (spec §3.4): of the T? it goes to, which says what v is, or of
// v's type.
Type Checker::check_some(Expr &r_expr, const Type &p_expected) {
	const Type inner = p_expected.is_optional() ? p_expected.unwrapped() : Type::of(TypeKind::Error);
	hint(r_expr, [&](int p_current) { return signature("Some", { "value: " + (inner.is_error() ? std::string("T") : inner.to_string()) }, false, p_current, inner.is_error() ? std::string("T?") : p_expected.to_string()); });
	if (!r_expr.arg_names.empty() || r_expr.args.size() != 1) {
		for (auto &arg : r_expr.args) {
			check_value(*arg);
		}
		return fail_call(r_expr, "Some(...) takes one value by position, as in Some(x).");
	}
	refer(r_expr.name_token, language_id("Option", "Some"));
	Expr &arg = *r_expr.args[0];
	const Type given = check_value(arg, inner);
	if (given.is_error()) {
		return set(r_expr, given);
	}
	if (!inner.is_error()) {
		expect_assignable(arg, given, inner, "pass");
	} else if (given.kind == TypeKind::None || given.kind == TypeKind::Void) {
		return fail_call(r_expr, std::string("Some(") + (given.kind == TypeKind::None ? "None" : "...") + ") does not say which type it holds; declare the type it goes to.");
	}
	const Type value = inner.is_error() ? given : inner;
	r_expr.target = Target::Some;
	r_expr.param_types = { value };
	return set(r_expr, optional_of(value));
}

// `Ok(v)` and `Err(e)` (spec §3.5): of the Result they go to, which says
// what v or e is.
Type Checker::check_result_construction(Expr &r_expr, const Type &p_expected) {
	const Type result = p_expected.kind == TypeKind::Option ? p_expected.args[0] : p_expected;
	if (!result.is_result() || !r_expr.arg_names.empty()) {
		if (!r_expr.arg_names.empty()) {
			return fail_call(r_expr, r_expr.text + "(...) takes its value by position, as in " + r_expr.text + "(x).");
		}
		if (!result.is_error()) {
			return fail_call(r_expr, r_expr.text + "(...) makes a Result, but a value of type " + result.to_string() + " goes here.");
		}
		return fail_call(r_expr, r_expr.text + "(...) takes its type from where it goes, as in `var r: Result[int, String] = " + r_expr.text + "(...)`; nothing here gives one.");
	}
	const int variant = r_expr.text == "Ok" ? 0 : 1;
	refer(r_expr.name_token, language_id("Result", r_expr.text));
	r_expr.target = Target::VariantConstructor;
	r_expr.index = variant;
	r_expr.arg_fields.assign(r_expr.args.size(), 0); // By position, into the one field.
	// Returned by a lambda going to and_then() or or_else(), whose Result
	// leaves this side to what the lambda returns (spec §4.6).
	if (result.args[variant].is_error() && r_expr.args.size() == 1) {
		const Type given = check_value(*r_expr.args[0]);
		if (given.kind == TypeKind::None || given.kind == TypeKind::Void) {
			return fail_call(r_expr, r_expr.text + "(" + (given.kind == TypeKind::None ? "None" : "...") + ") does not say which type it holds; declare the lambda's return type.");
		}
		r_expr.param_types.push_back(given);
		Type made = result;
		made.args[variant] = given;
		return given.is_error() ? set(r_expr, given) : set(r_expr, Type::result(made.args[0], made.args[1]));
	}
	hint(r_expr, [&](int p_current) { return signature(r_expr.text, { (variant == 0 ? "value: " : "error: ") + result.args[variant].to_string() }, false, p_current, result.to_string()); });
	check_arguments(r_expr, { result.args[variant] }, 1, false);
	return set(r_expr, result);
}

// The one argument of map() and the like: a function whose parameters take
// `p_params`, none or one, which a lambda's parameters then have unless
// written, as its returned values take `p_returns` when known; what it
// returns, or nullopt after reporting.
std::optional<Type> Checker::check_function_argument(Expr &r_call, const std::vector<Type> &p_params, const Type &p_returns) {
	if (r_call.args.size() != 1) {
		for (auto &arg : r_call.args) {
			check_value(*arg);
		}
		error(r_call.range, "Function \"" + r_call.text + "()\" takes 1 argument(s), " + std::to_string(r_call.args.size()) + " given.");
		return std::nullopt;
	}
	Expr &arg = *r_call.args[0];
	const Type function = check_value(arg, Type::function(p_returns, p_params));
	if (function.is_error()) {
		return std::nullopt;
	}
	Signature taken;
	taken.params = p_params;
	if (function.kind != TypeKind::Function || function.is_async || !compiler::misfit(Signature::of(function), taken, [&](const Type &p_from, const Type &p_to) { return assignable(p_from, p_to); }).takes_arguments()) {
		const std::string wanted = p_params.empty() ? "without parameters" : "of one parameter, which takes " + p_params[0].to_string();
		error(arg.range, "\"" + r_call.text + "()\" takes a function " + wanted + "; found " + function.to_string() + ".");
		return std::nullopt;
	}
	r_call.param_types.push_back(function);
	return function.args[0];
}

/* Conditional expressions, subscripts, literals, casts and super */

// The type both branches fit: one of them, or for objects the nearest
// class both extend, for scenes of their roots (spec §3.14); Error if there
// is none.
Type Checker::common_type(const Type &p_a, const Type &p_b) const {
	if (assignable(p_a, p_b)) {
		return p_b;
	}
	if (assignable(p_b, p_a)) {
		return p_a;
	}
	if (is_typed_scene(p_a) && is_typed_scene(p_b)) {
		const Type root = common_type(p_a.args[0], p_b.args[0]);
		Type scene = root.is_error() ? root : Type::scene(root);
		scene.nullable = !root.is_error() && (p_a.nullable || p_b.nullable);
		return scene;
	}
	if (p_a.kind == TypeKind::Object && p_b.kind == TypeKind::Object && p_a.args.empty() && p_b.args.empty() && !p_a.is_interface && !p_b.is_interface) {
		for (std::string path = p_a.script; is_script_path(path);) {
			const ClassDecl *header = script_header(path);
			if (!header) {
				break;
			}
			if (extends_script(p_b.script, path)) {
				Type result = script_class_type(*header, path);
				result.nullable = p_a.nullable || p_b.nullable;
				return result;
			}
			path = classes.base_path(*header, path);
		}
		for (std::string cls = p_a.engine_class(); !cls.empty(); cls = engine.parent_class(cls)) {
			if (engine.inherits(p_b.engine_class(), cls)) {
				return Type::object(cls, p_a.nullable || p_b.nullable);
			}
		}
	}
	return Type::of(TypeKind::Error);
}

// `a if c else b` (spec §5.5).
Type Checker::check_conditional(Expr &r_expr, const Type &p_expected) {
	expect_condition(*r_expr.base);
	const Facts facts = facts_of(*r_expr.base);
	narrowed.push_back(facts.when_true);
	Type a = check_value(*r_expr.left, p_expected);
	narrowed.back() = facts.when_false;
	Type b = check_value(*r_expr.right, p_expected);
	narrowed.pop_back();
	if (a.is_error() || b.is_error()) {
		return set(r_expr, Type::of(TypeKind::Error));
	}
	// As Ok(x) if c else Err(e), returned by a lambda going to and_then().
	if (a.is_result() && partial(a) && !partial(b)) {
		a = set(*r_expr.left, completed(a, b));
	} else if (b.is_result() && partial(b) && !partial(a)) {
		b = set(*r_expr.right, completed(b, a));
	}
	if (!p_expected.is_error() && !partial(p_expected) && assignable(a, p_expected) && assignable(b, p_expected)) {
		expect_implemented(*r_expr.left, a, p_expected);
		expect_implemented(*r_expr.right, b, p_expected);
		return set(r_expr, p_expected);
	}
	Type result = common_type(a, b);
	if (result.is_error() && (a.kind == TypeKind::None) != (b.kind == TypeKind::None)) {
		result = optional_of(a.kind == TypeKind::None ? b : a);
	}
	if (result.is_error()) {
		return fail(r_expr, "The branches have types " + a.to_string() + " and " + b.to_string() + ", which have no common type; declare the type.");
	}
	return set(r_expr, result);
}

// `a[i]`, or `d[k]` (spec §3.8); `p_written` when it is only assigned to.
Type Checker::check_subscript(Expr &r_expr) {
	const Type base = check_value(*r_expr.base);
	const std::optional<std::pair<Type, Type>> entries = base.is_error() ? std::nullopt : entries_of(base);
	const Type index = check_value(*r_expr.right, entries ? entries->first : Type::of(TypeKind::Error));
	if (base.is_error() || index.is_error()) {
		return set(r_expr, Type::of(TypeKind::Error));
	}
	if (base.is_optional()) {
		fail(r_expr, "The value may be None (" + base.to_string() + "); check it before indexing it.");
		fix_unwrap(r_expr.base);
		return set(r_expr, Type::of(TypeKind::Error));
	}
	if (base.kind == TypeKind::Variant) {
		fail(r_expr, "Cannot index a Variant." + variant_hint());
		about(r_expr.range, { typed_by(*r_expr.base) });
		return r_expr.type;
	}
	if (base.is_arguments()) {
		// A literal index names a field (spec §9.6), which the check goes on
		// reading as the fix writes it.
		const Expr &at = *r_expr.right;
		if (at.kind != ExprKind::IntLiteral || at.int_value < 0 || uint64_t(at.int_value) >= base.names.size()) {
			std::string names;
			for (const std::string &name : base.names) {
				names += (names.empty() ? "" : ", ") + name;
			}
			return fail(r_expr, "A signal's arguments are read by name (" + names + "), not by index.");
		}
		const std::string field = operand(*r_expr.base) + "." + base.names[size_t(at.int_value)];
		error(r_expr.range, "A signal's arguments are read by name, as " + field + ", not by index.");
		fix({ { r_expr.range, field } }, FixKind::ArgumentField);
		return set(r_expr, base.args[size_t(at.int_value)]);
	}
	if (entries) {
		// A key of another type still reads an element, as an argument of
		// another type still gives the call's result.
		if (!assignable(index, entries->first)) {
			error(r_expr.right->range, "The keys of " + base.to_string() + " are " + entries->first.to_string() + ", not " + index.to_string() + ".");
		}
		r_expr.param_types = { entries->first };
		untyped_element(r_expr, base);
		return set(r_expr, entries->second);
	}
	// A String's elements are its characters, each a String.
	std::optional<Type> element = base.kind == TypeKind::String ? Type::of(TypeKind::String) : element_of(base);
	if (!element) {
		element = part_of(base);
	}
	if (!element) {
		return fail(r_expr, "Values of type " + base.to_string() + " cannot be indexed.");
	}
	if (!assignable(index, Type::of(TypeKind::Int))) {
		error(r_expr.right->range, "An index must be int, found " + index.to_string() + ".");
		if (index.kind == TypeKind::Float) {
			// GDScript indexes with the float made an int, toward zero
			// (core/variant/variant_setget.cpp:1270-1272; ed1daf0).
			fix({ { r_expr.right->range, "int(" + cls.source->text_of(r_expr.right->range) + ")" } }, FixKind::IntConversion);
			return set(r_expr, *element);
		}
		if (index.kind == TypeKind::Option && index.args[0].kind == TypeKind::Int) {
			fix_unwrap(r_expr.right, [&] { return check_value(*r_expr.right).kind == TypeKind::Int; });
		}
		return set(r_expr, Type::of(TypeKind::Error));
	}
	untyped_element(r_expr, base);
	return set(r_expr, *element);
}

// `[a, b]` takes its type from where it goes, an Array or a packed array
// (spec §3.13, §4.3).
Type Checker::check_array_literal(Expr &r_expr, const Type &p_expected) {
	// Into a Variant, as in an untyped Array, it is an untyped Array.
	const Type wanted = p_expected.kind == TypeKind::Option ? p_expected.args[0] : p_expected;
	const Type expected = wanted.kind == TypeKind::Variant ? Type::builtin("Array") : wanted;
	const std::optional<Type> place_element = element_of(expected);
	if (!place_element) {
		if (r_expr.args.empty()) {
			fail(r_expr, "An empty array needs a declared type, for example var a: Array[int] = [].");
			fix_untyped(r_expr);
			return untyped_or_error(r_expr, "Array");
		}
		// Otherwise its elements' common type gives it (spec §4.3).
		const std::optional<Type> element = common_element(r_expr, 0, 1, "elements");
		if (!element) {
			return untyped_or_error(r_expr, "Array");
		}
		r_expr.param_types.assign(r_expr.args.size(), *element);
		return set(r_expr, Type::array(*element));
	}
	const Type &element = *place_element;
	for (auto &arg : r_expr.args) {
		const Type type = check_value(*arg, element);
		r_expr.param_types.push_back(element);
		if (!assignable(type, element)) {
			error(arg->range, "Cannot put a value of type " + type.to_string() + " in " + expected.to_string() + ".");
			if (type.is_optional() && assignable(type.unwrapped(), element)) {
				fix({ { arg->range, operand(*arg) + ".unwrap()" } }, FixKind::Unwrap);
			}
		} else {
			expect_implemented(*arg, type, element);
			expect_scene_fits(*arg, element);
		}
	}
	return set(r_expr, expected);
}

// A literal whose elements have no type: the untyped container where its
// errors give the fix that declares it so, as the check goes on as if it
// were applied (fix_untyped()); otherwise an error.
Type Checker::untyped_or_error(Expr &r_literal, const char *p_container) {
	if (&r_literal != untyped_value || !untyped_fixed) {
		return set(r_literal, Type::of(TypeKind::Error));
	}
	r_literal.param_types.assign(r_literal.args.size(), Type::of(TypeKind::Variant));
	return set(r_literal, Type::builtin(p_container));
}

// The common type of the values at `p_first`, `p_first + p_step`… of a
// literal, which have no type to go to; nullopt after reporting.
std::optional<Type> Checker::common_element(Expr &r_literal, size_t p_first, size_t p_step, const std::string &p_what) {
	std::vector<std::unique_ptr<Expr>> &r_values = r_literal.args;
	std::optional<Type> common;
	bool ok = true;
	for (size_t i = p_first; i < r_values.size(); i += p_step) {
		const Type type = check_value(*r_values[i]);
		if (type.is_error() || !ok) {
			ok = false;
			continue;
		}
		if (type.kind == TypeKind::None) {
			error(r_values[i]->range, "None does not say which T? the " + p_what + " are; declare the type.");
			fix_untyped(r_literal);
			ok = false;
			continue;
		}
		const Type next = common ? common_type(*common, type) : type;
		if (next.is_error()) {
			error(r_values[i]->range, "The " + p_what + " have types " + common->to_string() + " and " + type.to_string() + ", which have no common type; declare the type.");
			fix_untyped(r_literal);
			ok = false;
			continue;
		}
		common = next;
	}
	if (!ok) {
		return std::nullopt;
	}
	for (size_t i = p_first; i < r_values.size(); i += p_step) {
		expect_scene_fits(*r_values[i], *common);
	}
	return common;
}

// `{k: v}` takes its type from where it goes, as `[a, b]` does, or from
// its keys and values. A key written as a name is a StringName, as in
// GDScript (modules/gdscript/gdscript_parser.cpp:3330-3336).
Type Checker::check_dictionary_literal(Expr &r_expr, const Type &p_expected) {
	const Type wanted = p_expected.kind == TypeKind::Option ? p_expected.args[0] : p_expected;
	const Type expected = wanted.kind == TypeKind::Variant ? Type::builtin("Dictionary") : wanted;
	const std::optional<std::pair<Type, Type>> entries = entries_of(expected);
	if (!entries && r_expr.args.empty()) {
		fail(r_expr, "An empty dictionary needs a declared type, for example var d: Dictionary[String, int] = {}.");
		fix_untyped(r_expr);
		return untyped_or_error(r_expr, "Dictionary");
	}
	if (!entries) {
		const std::optional<Type> key = r_expr.bool_value ? std::optional<Type>(Type::builtin("StringName")) : common_element(r_expr, 0, 2, "keys");
		if (r_expr.bool_value) {
			for (size_t i = 0; i < r_expr.args.size(); i += 2) {
				check_value(*r_expr.args[i], *key);
			}
		}
		const std::optional<Type> value = common_element(r_expr, 1, 2, "values");
		if (!key || !value) {
			return untyped_or_error(r_expr, "Dictionary");
		}
		for (size_t i = 0; i + 1 < r_expr.args.size(); i += 2) {
			r_expr.param_types.push_back(*key);
			r_expr.param_types.push_back(*value);
		}
		return set(r_expr, Type::dictionary(*key, *value));
	}
	const Type name_key = entries->first.kind == TypeKind::Variant ? Type::builtin("StringName") : entries->first;
	for (size_t i = 0; i + 1 < r_expr.args.size(); i += 2) {
		const Type &want_key = r_expr.bool_value ? name_key : entries->first;
		const Type key = check_value(*r_expr.args[i], want_key);
		const Type value = check_value(*r_expr.args[i + 1], entries->second);
		r_expr.param_types.push_back(want_key);
		r_expr.param_types.push_back(entries->second);
		if (!assignable(key, want_key)) {
			error(r_expr.args[i]->range, "The keys of " + expected.to_string() + " are " + entries->first.to_string() + ", not " + key.to_string() + ".");
		} else {
			expect_implemented(*r_expr.args[i], key, want_key);
			expect_scene_fits(*r_expr.args[i], want_key);
		}
		if (!assignable(value, entries->second)) {
			error(r_expr.args[i + 1]->range, "Cannot put a value of type " + value.to_string() + " in " + expected.to_string() + ".");
		} else {
			expect_implemented(*r_expr.args[i + 1], value, entries->second);
			expect_scene_fits(*r_expr.args[i + 1], entries->second);
		}
	}
	return set(r_expr, expected);
}

// `x as T` (spec §5.3). GDScript gives a literal the container type it is
// cast to (modules/gdscript/gdscript_analyzer.cpp:3808-3815; ed1daf0), which
// it takes here from a place that expects that type.
Type Checker::check_cast(Expr &r_expr, const Type &p_expected) {
	const Type to = resolve(r_expr.cast_type, false);
	const bool literal = r_expr.left->kind == ExprKind::ArrayLiteral || r_expr.left->kind == ExprKind::DictionaryLiteral;
	const Type from = check_value(*r_expr.left, literal ? to : Type::of(TypeKind::Error));
	if (from.is_error() || to.is_error()) {
		return set(r_expr, Type::of(TypeKind::Error));
	}
	if (to.kind != TypeKind::Object) {
		const std::string name = to.unwrapped().to_string();
		fail(r_expr, "as only converts objects; convert to " + name + " with " + name + "(x) or " + name + ".try_from(x).");
		if (literal && to == p_expected.unwrapped()) {
			fix({ { r_expr.range, cls.source->text_of(r_expr.left->range) } }, FixKind::LiteralCast);
			return set(r_expr, to);
		}
		if (!literal) {
			if (std::optional<Fix> kept = kept_cast_fix(r_expr, from, to, p_expected)) {
				fix(std::move(kept));
			} else if (fix_construct(r_expr, from, to)) {
				return set(r_expr, to);
			}
		}
		return r_expr.type;
	}
	if (from.kind == TypeKind::Variant) {
		// None also when it holds no object (spec §5.3).
		r_expr.tested = to;
		Type result = to;
		result.nullable = true;
		return set(r_expr, result);
	}
	if (from.kind != TypeKind::Object) {
		return fail(r_expr, "as only converts objects, not " + from.to_string() + ".");
	}
	if (!related(from, to)) {
		return fail(r_expr, from.name + " and " + to.name + " are unrelated classes; as would always give None.");
	}
	r_expr.tested = to;
	// Already a T: nothing to convert.
	Type result = to;
	result.nullable = from.nullable || !is_a(from, to);
	return set(r_expr, result);
}

// T(x) for `x as T` of a built-in T, which GDScript constructs from x, and
// stops on a value it cannot construct it from
// (modules/gdscript/gdscript_byte_codegen.cpp:1041-1048,
// modules/gdscript/gdscript_vm.cpp:1627-1650; ed1daf0); then the strict
// T.try_from(x) (spec §5.3). A value type, a packed array, an untyped Array
// or Dictionary, or an enum of the engine, which keeps any int; not a typed
// container nor this language's enum, whose conversions check more, nor of an
// object, which no built-in type is constructed from, nor of a T?, whose None
// GDScript fails on.
bool Checker::fix_construct(const Expr &p_cast, const Type &p_from, const Type &p_to) {
	if (p_from.kind == TypeKind::Object || p_from.is_optional()) {
		return false;
	}
	const bool engine_enum = p_to.kind == TypeKind::Enum && p_to.values && p_to.values->is_engine;
	const bool value = p_to.kind == TypeKind::Bool || p_to.kind == TypeKind::Int || p_to.kind == TypeKind::Float || p_to.kind == TypeKind::String;
	if (!engine_enum && !value && !(p_to.kind == TypeKind::Builtin && !is_typed_container(p_to))) {
		return false;
	}
	const std::string type = engine_enum ? enum_spelling(p_to) : cls.source->text_of(p_cast.cast_type.range);
	const std::string from = cls.source->text_of(p_cast.left->range);
	fix({ { p_cast.range, type + "(" + from + ")" } }, FixKind::Construct);
	fix({ { p_cast.range, type + ".try_from(" + from + ")" } }, FixKind::TryFrom);
	return true;
}

// The value itself for `x as T` to a type not a class, which GDScript
// constructs from it, keeping it as it is (modules/gdscript/gdscript_byte_codegen.cpp:1041-1048,
// modules/gdscript/gdscript_vm.cpp:1627-1643,
// core/variant/variant_construct.cpp:204; ed1daf0): where it is a T, and
// where it is an Array of a class that the elements of an Array[T] extend
// and no place expects a type. The loop variable of a for over that Array
// then takes the elements' class, which each iteration checks (spec §5.7),
// as GDScript checks a variable written so
// (modules/gdscript/gdscript_analyzer.cpp:2353-2356).
std::optional<Fix> Checker::kept_cast_fix(const Expr &p_cast, const Type &p_from, const Type &p_to, const Type &p_expected) const {
	const auto element = [](const Type &p_array) { return p_array.kind == TypeKind::Builtin && p_array.name == "Array" && p_array.args.size() == 1 ? &p_array.args[0] : nullptr; };
	const Type *from = element(p_from);
	const Type *to = element(p_to);
	const bool same = p_from == p_to;
	const bool subclass = from && to && from->kind == TypeKind::Object && to->kind == TypeKind::Object && !to->nullable && !to->is_interface && to->args.empty() && assignable(*to, *from);
	if (!same && !(subclass && (p_expected.is_error() || p_expected.kind == TypeKind::Variant))) {
		return std::nullopt;
	}
	std::vector<Write> writes;
	if (!same && iterating && iterating->value.get() == &p_cast && p_cast.cast_type.args.size() == 1) {
		writes.push_back({ { iterating->name_token, iterating->name_token }, iterating->name + ": " + cls.source->text_of(p_cast.cast_type.args[0].range) });
	}
	writes.push_back({ p_cast.range, operand(*p_cast.left) });
	return writing(writes, FixKind::NoConversion);
}

Type Checker::check_super(Expr &r_expr) {
	if (!function) {
		return fail_call(r_expr, "super is only valid inside a function.");
	}
	if (!r_expr.base) {
		// `super()` names no function.
		r_expr.text = function->name;
		r_expr.name_token = NO_TOKEN;
	}
	const FuncDecl *callee = base_function(r_expr.text);
	if (const auto message = callee ? broken_in(*cls.base, *callee, &ClassDecl::functions) : std::nullopt) {
		return fail_call(r_expr, *message);
	}
	if (callee && callee->is_abstract) {
		return fail_call(r_expr, "\"" + callee->name + "()\" is abstract in the base class, which has no body to call.");
	}
	if (callee) {
		const ClassDecl &owner = declaring(*cls.base, *callee, &ClassDecl::functions);
		refer(r_expr.name_token, script_id(owner.path, callee->name));
		if (!callee->is_static && refuse_in_static(r_expr, "super." + r_expr.text)) {
			return fail_call(r_expr);
		}
		const Type result = call_declared(r_expr, *callee, owner, callee->return_type);
		r_expr.target = Target::SuperMethod;
		return result;
	}
	if (r_expr.text == "_init") {
		if (refuse_in_static(r_expr, "super._init")) {
			return fail_call(r_expr);
		}
		check_arguments(r_expr, {}, 0, false);
		r_expr.target = Target::Noop;
		refer(r_expr.name_token, engine_id("Object", "_init"));
		return set(r_expr, Type::of(TypeKind::Void));
	}
	const auto method = engine.find_method(cls.native_base, r_expr.text);
	if (!method || method->is_virtual) {
		return fail_call(r_expr, missing("No base implementation of \"" + r_expr.text + "()\".", options.path));
	}
	if (!method->is_static && refuse_in_static(r_expr, r_expr.text)) {
		return fail_call(r_expr);
	}
	r_expr.base.reset();
	return check_engine_call(r_expr, *method);
}

/* await, tasks and ? (spec §8.2, §9) */

// Why await cannot be written here; empty where it can.
std::string Checker::no_await() const {
	if (in_assert) {
		return "await cannot appear in an assert: it would vanish with the assertion in release builds.";
	}
	if (in_predelete) {
		return "await is not allowed in the PREDELETE branch.";
	}
	if (!function || !function->is_async || initializing >= 0) {
		return "await requires an async function and cannot appear in an initializer.";
	}
	return std::string();
}

// `Task.of(signal)`, `Task.delay(seconds)`, `Task.any([...])` and
// `Task.all([...])` (spec §9.5): tasks the runtime makes, which an await
// owns when it starts them, as a call. A signal gives what an await of it
// gives as a value (§9.6).
Type Checker::check_task_function(Expr &r_expr) {
	refer(r_expr.base->name_token, language_id("Task", std::string()));
	const std::string &name = r_expr.text;
	if (name != "of" && name != "delay" && name != "any" && name != "all") {
		return fail_call(r_expr, "Task has no function \"" + name + "()\".");
	}
	refer(r_expr.name_token, language_id("Task", name));
	r_expr.is_async = true;
	if (name == "any" || name == "all") {
		return check_task_join(r_expr);
	}
	if (name == "delay") {
		check_arguments(r_expr, { Type::of(TypeKind::Float) }, 1, false);
		r_expr.target = Target::TaskDelay;
		return set(r_expr, Type::task(Type::of(TypeKind::Void)));
	}
	if (r_expr.args.size() != 1) {
		return fail_call(r_expr, "Task.of() takes one signal.");
	}
	const Type signal = check_value(*r_expr.args[0]);
	std::optional<Type> result;
	if (signal.kind == TypeKind::Signal) {
		result = awaited(signal);
	} else if (signal.builtin_name() == "Signal") {
		result = Type::of(TypeKind::Variant);
	} else if (!signal.is_error()) {
		error(r_expr.args[0]->range, "Task.of() takes a signal, not " + signal.to_string() + ".");
	}
	if (!result) {
		return set(r_expr, Type::of(TypeKind::Error));
	}
	r_expr.param_types.push_back(signal);
	r_expr.target = Target::TaskOf;
	return set(r_expr, Type::task(*result));
}

// The tasks of Task.any() or Task.all(), listed in brackets, where a task
// started is the join's own, or in an Array[Task[T]] (spec §9.5). any gives
// the index of the first to finish; all gives nothing, as tuples could give
// the results (BACKLOG).
Type Checker::check_task_join(Expr &r_expr) {
	const bool any = r_expr.text == "any";
	if (r_expr.args.size() != 1) {
		return fail_call(r_expr, "Task." + r_expr.text + "() takes one list of tasks, as Task." + r_expr.text + "([a, f()]).");
	}
	Expr &list = *r_expr.args[0];
	if (list.kind == ExprKind::ArrayLiteral) {
		if (any && list.args.empty()) {
			error(list.range, "Task.any() needs a task to wait for.");
		}
		for (auto &member : list.args) {
			const Type type = check_value(*member);
			if (!type.is_error() && (type.kind != TypeKind::Task || type.nullable)) {
				error(member->range, "Task." + r_expr.text + "() takes tasks, not " + type.to_string() + ".");
			}
		}
		set(list, Type::builtin("Array"));
	} else {
		const Type tasks = check_value(list);
		if (!tasks.is_error() && (!is_typed_container(tasks) || tasks.name != "Array" || tasks.args[0].kind != TypeKind::Task || tasks.args[0].nullable)) {
			error(list.range, "Task." + r_expr.text + "() takes tasks in brackets or an Array[Task[T]], not " + tasks.to_string() + ".");
		}
	}
	r_expr.target = any ? Target::TaskAny : Target::TaskAll;
	return set(r_expr, Type::task(Type::of(any ? TypeKind::Int : TypeKind::Void)));
}

// Gives the error reported last the fix that makes `r_function` async (spec
// §9.1), as GDScript's with an await is a coroutine: where the lambda goes,
// or as a method whose signature then has no more errors than it has. An
// override is made async with the methods it overrides, and the other
// overrides then need the fix too (architecture §6.6). A setter can be async
// and a getter cannot (§4.4), and a stray block has no `func` to write it
// before.
void Checker::fix_async(FuncDecl &r_function) {
	const auto getter = [&](const VarDecl &p_variable) { return !p_variable.getter.empty() && p_variable.getter == r_function.name; };
	if (completion || trying_async || std::any_of(cls.members.begin(), cls.members.end(), getter) || std::any_of(cls.static_vars.begin(), cls.static_vars.end(), getter)) {
		return;
	}
	if (r_function.name.rfind("@set_", 0) == 0) {
		fix({ { { r_function.name_token, r_function.name_token }, "async set" } }, FixKind::Async);
		return;
	}
	const uint32_t keyword = r_function.is_lambda && r_function.name.empty() ? r_function.name_token : r_function.name_token - 1;
	if (keyword >= cls.source->tokens.size() || cls.source->tokens[keyword].kind != TokenKind::Func) {
		return;
	}
	if (r_function.is_lambda) {
		const Type &to = enclosing.back().expected;
		if (to.kind != TypeKind::Function || to.is_async) {
			fix({ { { keyword, keyword }, "async func" } }, FixKind::Async);
		}
		return;
	}
	Fix async = writing({ { { keyword, keyword }, "async func" } }, FixKind::Async);
	for (const ClassDecl *owner = r_function.name == "_init" ? nullptr : cls.base; owner;) {
		const auto base = std::find_if(owner->all_functions.begin(), owner->all_functions.end(), [&](const FuncDecl *p_function) { return p_function->name == r_function.name; });
		if (base == owner->all_functions.end()) {
			break;
		}
		// An engine virtual method that returns a value cannot be async.
		if ((*base)->is_override && (*base)->return_type.kind != TypeKind::Void) {
			return;
		}
		// Its edit replaces the text from the keyword through the name, which
		// identifies the declaration, as pub_fix() does.
		const ClassDecl &declarer = declaring(*owner, **base, &ClassDecl::functions);
		const Token &word = declarer.source->tokens[(*base)->name_token - 1];
		if (!(*base)->is_async) {
			if (word.kind != TokenKind::Func) {
				return;
			}
			const std::string path = script_file(declarer.path);
			const std::string text = declarer.source->text.substr(word.offset, declarer.source->tokens[(*base)->name_token].end() - word.offset);
			async.edits.push_back({ in_this_file(path) ? std::string() : path, { word.offset, word.offset + uint32_t(text.size()), text, "async " + text } });
		}
		owner = declarer.base;
	}
	const ClassScope scope(*this);
	trying_async = true;
	const auto reported = [&](bool p_async) {
		const Tentative tried(*this);
		const size_t before = errors.size();
		r_function.is_async = p_async;
		check_signature(r_function);
		r_function.is_async = false;
		return errors.size() - before;
	};
	const bool fits = reported(true) <= reported(false);
	trying_async = false;
	if (fits && std::none_of(cls.interface_methods.begin(), cls.interface_methods.end(), [&](const FuncDecl *p_method) { return p_method->name == r_function.name && !p_method->is_async; })) {
		fix(std::move(async));
	}
}

Type Checker::check_await(Expr &r_expr) {
	const std::string refused = no_await();
	if (!refused.empty()) {
		const Type failed = fail(r_expr, refused);
		if (!in_assert && !in_predelete && function && initializing < 0) {
			fix_async(*function);
		}
		return failed;
	}
	Expr &operand = *r_expr.left;
	operand.awaited = true;
	const Type type = check_expr(operand);
	if (type.is_error()) {
		return set(r_expr, type);
	}
	if (type.kind == TypeKind::Task) {
		if (type.nullable) {
			return fail(r_expr, "Unwrap the optional Task before awaiting it.");
		}
		return set(r_expr, type.args[0]);
	}
	if (type.kind == TypeKind::Signal) {
		return set(r_expr, awaited(type));
	}
	if (type.builtin_name() == "Signal") {
		return set(r_expr, Type::of(TypeKind::Variant));
	}
	if (operand.kind == ExprKind::Call && (operand.is_foreign || (operand.base && operand.base->type == Type::builtin("Callable") && (operand.text == "call" || operand.text == "callv")))) {
		return set(r_expr, type);
	}
	return fail(r_expr, "await expects a Task, a signal or a call to GDScript.");
}

// A partial type that a lambda returns, completed by another it returns.
Type Checker::completed(const Type &p_partial, const Type &p_other) {
	if (p_partial.is_result()) {
		return p_other.is_result() ? Type::result(p_partial.args[0].is_error() ? p_other.args[0] : p_partial.args[0], p_partial.args[1].is_error() ? p_other.args[1] : p_partial.args[1]) : p_partial;
	}
	if (p_other.kind == TypeKind::None || (p_other.kind == TypeKind::Option && p_other.args[0].is_error())) {
		return p_partial;
	}
	return p_other.is_optional() ? p_other : optional_of(p_other);
}

// A type that a lambda without a return type returns, whose return type is
// the type all of them fit (spec §4.6).
void Checker::add_returned(Type p_value, const TokenRange &p_at) {
	if (!returns->type || p_value.is_error() || returns->type->is_error()) {
		returns->type = returns->type ? Type::of(TypeKind::Error) : p_value;
		return;
	}
	Type known = *returns->type;
	if (partial(known)) {
		known = completed(known, p_value);
	}
	if (partial(p_value)) {
		p_value = completed(p_value, known);
	}
	const Type common = common_type(known, p_value);
	if (common.is_error()) {
		error(p_at, function_label() + " returns " + returned_text(*returns->type) + " and " + returned_text(p_value) + "; declare its return type.");
	}
	returns->type = common;
}

// A type a lambda returns, as a diagnostic shows it, even if partial.
std::string Checker::returned_text(const Type &p_type) {
	if (p_type.kind == TypeKind::None || p_type.kind == TypeKind::Option) {
		return p_type.kind == TypeKind::None || p_type.args[0].is_error() ? std::string("None") : p_type.to_string();
	}
	return p_type.is_result() && partial(p_type) ? (p_type.args[0].is_error() ? "Err(" + p_type.args[1].to_string() + ")" : "Ok(" + p_type.args[0].to_string() + ")") : p_type.to_string();
}

// `x?` (spec §8.2): the value inside x, or the function returns the Err or
// the None x holds. So it returns a Result with the same error type, or a
// T?; between the two, ok() and ok_or() convert.
Type Checker::check_try(Expr &r_expr) {
	const Type type = check_value(*r_expr.left);
	if (type.is_error()) {
		return set(r_expr, type);
	}
	const bool result = type.is_result();
	if (!result && !type.is_optional()) {
		return fail(r_expr, "? takes apart a Result or a T?, not " + type.to_string() + ".");
	}
	const std::string found = result ? "the Err(...) of " + type.to_string() : "the None of " + type.to_string();
	if (in_assert) {
		return fail(r_expr, "? cannot appear in an assert: it would vanish with the assertion in release builds.");
	}
	if (!function || initializing >= 0 || static_initializing >= 0) {
		return fail(r_expr, "? returns " + found + " from the function, and cannot appear in an initializer.");
	}
	if (returns && returns->expected.is_error()) {
		return fail(r_expr, "? returns " + found + " from the lambda, whose return type is then needed; write it, as in `func(x) -> " + (result ? "Result[int, " + type.args[1].to_string() + "]" : std::string("int?")) + ":`.");
	}
	// A lambda returns what the function type it goes to does.
	const Type to = returns ? returns->expected : function->return_type;
	if (to.is_error()) {
		return set(r_expr, Type::of(TypeKind::Error));
	}
	if (result && to.is_result() && to.args[1] != type.args[1]) {
		return fail(r_expr, "? returns " + found + ", but " + function_label() + " returns " + to.to_string() + "; convert the error with map_err().");
	}
	if (result ? !to.is_result() : !to.is_optional()) {
		const std::string convert = to.is_optional() ? "; convert it with ok()" : (to.is_result() ? "; convert it with ok_or()" : "");
		return fail(r_expr, "? returns " + found + ", but " + function_label() + " returns " + to.to_string() + convert + ".");
	}
	if (returns) {
		add_returned(to, r_expr.range);
	}
	return set(r_expr, result ? type.args[0] : type.unwrapped());
}

/* Values, places and assignability (spec §3.14) */

// Types an expression and computes its value when it is a constant
// expression (spec §4.5).
Type Checker::check_expr(Expr &r_expr, const Type &p_expected) {
	const Type type = type_expr(r_expr, p_expected);
	if (type.is_error()) {
		return type;
	}
	if (!r_expr.constant) {
		r_expr.constant = fold(r_expr);
	}
	return type;
}

void Checker::report_constant_error(const Expr &p_expr) {
	if (p_expr.constant_error_at) {
		error(p_expr.constant_error_at->range, p_expr.constant_error);
	} else if (p_expr.kind == ExprKind::Binary && p_expr.op_token != NO_TOKEN) {
		error(p_expr.op_token, p_expr.constant_error);
	} else {
		error(p_expr.range, p_expr.constant_error);
	}
}

// The part of an expression that keeps it from being a constant expression.
const Expr &Checker::not_constant_part(const Expr &p_expr) {
	for (const Expr *child : { p_expr.base.get(), p_expr.left.get(), p_expr.right.get() }) {
		if (child && !child->constant && !child->type.is_error()) {
			return not_constant_part(*child);
		}
	}
	for (const auto &arg : p_expr.args) {
		if (!arg->constant && !arg->type.is_error()) {
			return not_constant_part(*arg);
		}
	}
	return p_expr;
}

// Reports why an expression whose value must be a constant is not one.
void Checker::require_constant(const Expr &p_expr) {
	const Expr &part = not_constant_part(p_expr);
	if (!part.constant_error.empty()) {
		report_constant_error(part);
		return;
	}
	std::string what = "This is not a constant expression";
	switch (part.kind) {
		case ExprKind::Call:
			what = "\"" + part.text + "()\" is not a constant expression: of calls, only constructors of built-in types and math functions are";
			break;
		case ExprKind::Name:
		case ExprKind::Member:
			if (part.target == Target::Local || part.target == Target::Member || part.target == Target::StaticVar || part.target == Target::SelfProperty || part.target == Target::ObjectProperty) {
				what = "\"" + part.text + "\" is a variable, not a constant";
			}
			break;
		case ExprKind::Self:
			what = "self is not a constant expression";
			break;
		case ExprKind::Cast:
		case ExprKind::TypeTest:
			what = "as and is are not supported in constant expressions";
			break;
		default:
			break;
	}
	error(part.range, what + ".");
}

// The string type a string literal is built as: the one it goes to, when
// it converts to that (spec §10.7), otherwise its own.
Type Checker::literal_type(const Expr &p_literal, const Type &p_to) const {
	const Type own = p_literal.op == TokenKind::StringName ? Type::builtin("StringName") : (p_literal.op == TokenKind::NodePath ? Type::builtin("NodePath") : Type::of(TypeKind::String));
	const Type to = p_to.kind == TypeKind::Option ? p_to.args[0] : p_to;
	return is_text(to) && assignable(own, to) ? to : own;
}

// `p_expected` is the type the value goes to, if known; literals of arrays,
// dictionaries, strings and None take their type from it.
Type Checker::type_expr(Expr &r_expr, const Type &p_expected) {
	if (completion && (r_expr.kind == ExprKind::Name || r_expr.kind == ExprKind::Member || r_expr.kind == ExprKind::Call || r_expr.kind == ExprKind::GetNode) && at_cursor(r_expr.text)) {
		r_expr.kind == ExprKind::GetNode ? complete_node_path(r_expr) : complete(r_expr, p_expected);
		return set(r_expr, Type::of(TypeKind::Error));
	}
	switch (r_expr.kind) {
		case ExprKind::IntLiteral:
			if (r_expr.int_overflows) {
				return fail(r_expr, "Integer literal is too large for int.");
			}
			return set(r_expr, Type::of(TypeKind::Int));
		case ExprKind::FloatLiteral:
			return set(r_expr, Type::of(TypeKind::Float));
		case ExprKind::StringLiteral:
			return set(r_expr, literal_type(r_expr, p_expected));
		case ExprKind::BoolLiteral:
			return set(r_expr, Type::of(TypeKind::Bool));
		case ExprKind::Name:
			return check_name(r_expr);
		case ExprKind::Await:
			return check_await(r_expr);
		case ExprKind::Self:
			return check_self(r_expr);
		case ExprKind::Unary:
			return check_unary(r_expr);
		case ExprKind::Binary:
			return check_binary(r_expr);
		case ExprKind::Call:
			return check_call(r_expr, p_expected);
		case ExprKind::Member:
			return check_member_access(r_expr);
		case ExprKind::GetNode:
			return check_get_node(r_expr);
		case ExprKind::Cast:
			return check_cast(r_expr, p_expected);
		case ExprKind::ArrayLiteral:
			return check_array_literal(r_expr, p_expected);
		case ExprKind::DictionaryLiteral:
			return check_dictionary_literal(r_expr, p_expected);
		case ExprKind::Subscript:
			return check_subscript(r_expr);
		case ExprKind::Conditional:
			return check_conditional(r_expr, p_expected);
		case ExprKind::NoneLiteral:
			// The T? it goes to, where that is known.
			if ((p_expected.is_optional() && !partial(p_expected)) || p_expected.kind == TypeKind::Variant) {
				return set(r_expr, p_expected);
			}
			return set(r_expr, Type::of(TypeKind::None));
		case ExprKind::TypeTest:
			return check_type_test(r_expr);
		case ExprKind::Lambda:
			return check_lambda(r_expr, p_expected);
		case ExprKind::Try:
			return check_try(r_expr);
		case ExprKind::Error:
			break;
	}
	return set(r_expr, Type::of(TypeKind::Error));
}

// Checks an expression whose value is stored, passed or returned.
Type Checker::check_value(Expr &r_expr, const Type &p_expected) {
	const Type type = check_expr(r_expr, p_expected);
	if (type.kind == TypeKind::Void) {
		error(r_expr.range, "This call returns void and has no value.");
		return Type::of(TypeKind::Error);
	}
	if (type.kind == TypeKind::Unsupported) {
		error(r_expr.range, "Values of type " + type.to_string() + " are not supported yet.");
		return Type::of(TypeKind::Error);
	}
	return type;
}

// What a Variant needs before it is used as a value of a type (spec §3.14).
std::string Checker::variant_hint(const Type &p_to) {
	if (p_to.kind == TypeKind::Object) {
		return " Convert it first with v as " + p_to.name + ", or narrow it with `if v is " + p_to.name + ":`.";
	}
	if (is_typed_container(p_to)) {
		return " Narrow it first with `if v is " + p_to.to_string() + ":`.";
	}
	if (p_to.is_error()) {
		// Data whose shape is known decodes into a struct once (spec §3.13).
		return " Convert it first with T(v), decode it into a struct with T.try_from(v), or narrow it with `if v is T:`.";
	}
	const std::string name = p_to.kind == TypeKind::Builtin || p_to.is_primitive() ? p_to.to_string() : "T";
	return " Convert it first with " + name + "(v), or narrow it with `if v is " + name + ":`.";
}

// Whether the expression is a place that can be written: a local, a
// member, a property, or a member of a built-in value in such a place,
// which is then written back (architecture §2.1).
bool Checker::check_place(const Expr &p_target) {
	const std::string constant = constant_root(p_target);
	if (!constant.empty()) {
		const bool whole = p_target.kind != ExprKind::Subscript && p_target.target != Target::Field && p_target.target != Target::StructField;
		error(p_target.range, whole ? "Cannot assign to the constant \"" + constant + "\"." : "\"" + constant + "\" is a constant, whose containers are read-only.");
		return false;
	}
	if (p_target.kind == ExprKind::Subscript) {
		if (p_target.base->type.kind == TypeKind::String) {
			error(p_target.range, "A String's characters cannot be assigned. Remove one with s = s.erase(i), or replace it with s = s.erase(i).insert(i, c).");
			return false;
		}
		// An Array, a Dictionary or a packed array changes in place; a packed
		// array a property may hand out as a copy is written back along the
		// chain (spec §3.8).
		return !writes_back(*p_target.base) || check_written_back(p_target);
	}
	switch (p_target.target) {
		case Target::Local:
			if (p_target.kind == ExprKind::Self) {
				error(p_target.range, "self is read-only in a struct's methods; return a changed copy instead.");
				return false;
			}
			if (is_capture(p_target.index)) {
				// It would change neither the variable outside nor the next call (spec §3.11).
				error(p_target.range, "Cannot assign to \"" + p_target.text + "\", which the lambda captures as a copy; keep what it shares in a member or a container.");
				return false;
			}
			return true;
		case Target::Member:
		case Target::StaticVar:
		case Target::Owner:
			return true;
		case Target::SelfProperty:
		case Target::ObjectProperty: {
			if (p_target.is_static) {
				error(p_target.range, "Cannot assign to the constant \"" + p_target.text + "\".");
				return false;
			}
			const std::string &owner = p_target.target == Target::SelfProperty ? cls.native_base : p_target.owner;
			const auto property = engine.find_property(owner, p_target.text);
			if (property && !property->writable) {
				error(p_target.range, "The property \"" + p_target.text + "\" is read-only.");
				return false;
			}
			const InterfaceProperty *required = p_target.base && p_target.base->type.is_interface ? interface_property(p_target.base->type, p_target.text) : nullptr;
			if (required && required->is_readonly) {
				error(p_target.range, "The property \"" + p_target.text + "\" of " + p_target.base->type.to_string() + " is @readonly.");
				return false;
			}
			return true;
		}
		case Target::Field:
		case Target::StructField:
			return check_written_back(p_target);
		default:
			if (!p_target.type.is_error()) {
				error(p_target.range, "Cannot assign to this expression.");
			}
			return false;
	}
}

// The constant an expression is or is a part of, as `C`, `C[i]` and `C.x`
// are; empty for anything else.
std::string Checker::constant_root(const Expr &p_expr) const {
	const bool name = p_expr.kind == ExprKind::Name || p_expr.kind == ExprKind::Member;
	if (name && (p_expr.target == Target::Constant || (p_expr.target == Target::Local && function && function->locals[p_expr.index].constant))) {
		return p_expr.text;
	}
	const bool part = p_expr.kind == ExprKind::Subscript || (p_expr.kind == ExprKind::Member && (p_expr.target == Target::Field || p_expr.target == Target::StructField));
	return part && p_expr.base ? constant_root(*p_expr.base) : std::string();
}

// A part of a value, changed in a copy written back along the chain (spec §3.6).
bool Checker::check_written_back(const Expr &p_target) {
	const ExprKind base = p_target.base->kind;
	if (base == ExprKind::Name || base == ExprKind::Member || base == ExprKind::Subscript || base == ExprKind::Self) {
		return check_place(*p_target.base);
	}
	error(p_target.range, p_target.kind == ExprKind::Subscript ? "Cannot assign to an element of a temporary value." : "Cannot assign to a member of a temporary value.");
	return false;
}

// A scene going to a PackedScene[T] or a PackedScene whose instantiate(...)
// asks for less (spec §7.4): T asks only for its members that must be
// assigned and are not exported, a PackedScene for none. A conditional not
// folded converts each branch.
void Checker::expect_scene_fits(const Expr &p_value, const Type &p_to) {
	if (p_to.kind != TypeKind::Object || p_to.name != "PackedScene") {
		return;
	}
	if (p_value.kind == ExprKind::Conditional && !p_value.constant) {
		expect_scene_fits(*p_value.left, p_to);
		expect_scene_fits(*p_value.right, p_to);
		return;
	}
	const std::optional<Scene> scene = known_scene(p_value);
	const Type from = p_value.type.unwrapped();
	if (scene || is_typed_scene(from)) {
		report_unfit_scene(scene ? &*scene : nullptr, from, p_to, [&](const std::string &p_why) { error(p_value.range, (scene ? scene->path : "A " + from.to_string()) + " " + p_why); });
	}
}

// Reports through `p_report` what a scene of type `p_from` leaves to
// instantiate(...) that `p_to` does not ask for, as the error says it after
// the scene: a scene statically known, `p_known`, the members of its root
// that it does not give; another, the members of its root's class that must
// be assigned and are not exported. Neither asks for what _init assigns.
// They may become T? if exported, as GDScript leaves them null, or @late.
void Checker::report_unfit_scene(const Scene *p_known, const Type &p_from, const Type &p_to, const std::function<void(const std::string &)> &p_report) {
	const SceneNode *root = p_known ? p_known->find_node(".") : nullptr;
	std::string script = p_known ? std::string() : p_from.args[0].script;
	if (root) {
		script = root->script.empty() ? root->instance_script : root->script;
	}
	const ClassDecl *made = is_script_path(script) ? script_decl(script) : nullptr;
	const Type *taken = is_typed_scene(p_to) ? &p_to.args[0] : nullptr;
	const ClassDecl *asks = taken && taken->kind == TypeKind::Object && !taken->is_interface && !taken->script.empty() ? script_decl(taken->script) : nullptr;
	std::vector<const VarDecl *> left;
	for (const VarDecl *member : made ? made->all_members : std::vector<const VarDecl *>()) {
		const bool asked = !member->is_export && asks && !init_assigns(*asks, member->name) && find_named(asks->all_members, member->name);
		const bool given = member->is_export && (!p_known || stored_value(*p_known, ".", member->name).value_or(false));
		if (member->must_assign && !init_assigns(*made, member->name) && !asked && !given) {
			left.push_back(member);
		}
	}
	if (left.empty()) {
		return;
	}
	std::string names;
	for (size_t i = 0; i < left.size(); i++) {
		names += (i == 0 ? "\"" : (i + 1 == left.size() ? " and \"" : ", \"")) + left[i]->name + "\"";
	}
	p_report("leaves " + names + " to instantiate(), but a " + p_to.to_string() + " does not ask for " + (left.size() == 1 ? "it." : "them."));
	Fix optional{ std::string(), FixKind::Optional, {} };
	Fix late{ left.size() == 1 ? "Mark it @late" : "Mark them @late", FixKind::Late, {} };
	for (const VarDecl *member : left) {
		const std::string owner = declaring(*made, *member, &ClassDecl::members).path;
		const std::string file = in_this_file(owner) ? std::string() : script_file(owner);
		const SourceFile &source = file.empty() ? *cls.source : *script_header(file)->source;
		if (member->is_export && member->declared_type) {
			optional.edits.push_back(optional_edit(source, *member->declared_type));
			optional.edits.back().file = file;
			optional.title += (optional.title.empty() ? "Write " : ", ") + optional.edits.back().change.new_text;
		}
		late.edits.push_back(late_edit(source, *member));
		late.edits.back().file = file;
	}
	if (!optional.edits.empty()) {
		fix(std::move(optional));
	}
	fix(std::move(late));
}

// Why the engine would lose a None of a value of the type (spec §10.1), as
// a sentence whose subject is `p_who`; empty when it would not. With
// `p_fix`, a T?? or Variant? itself is given the call that makes it fit.
// `p_what` names the value, as "its result", when it is not the subject's.
std::string Checker::encoding_loss(const Type &p_type, const std::string &p_who, bool p_fix, bool p_copied, const std::string &p_what) const {
	const std::optional<Type> lost = lost_in_encoding(p_type, *this, p_copied);
	if (!lost) {
		return std::string();
	}
	const bool variant = lost->args[0].kind == TypeKind::Variant;
	const bool whole = *lost == p_type;
	const std::string none = whole ? (p_what.empty() ? std::string("its None") : "the None of " + p_what) : "the None of the " + lost->to_string() + " inside" + (p_what.empty() ? std::string() : " " + p_what);
	std::string text = p_who + " cannot tell " + none + " from " + (variant ? "null" : "Some(None)");
	if (whole && p_fix) {
		text += "; pass x" + fitting_call(p_type);
	}
	return text + ".";
}

// The call that makes a T?? or a Variant? fit where the engine takes it
// (spec §10.1), as GDScript's null stands for both its levels.
std::string Checker::fitting_call(const Type &p_two_level) {
	return p_two_level.args[0].kind == TypeKind::Variant ? ".unwrap_or(null)" : ".flatten()";
}

// Why a value of the type does not go to a Variant or an untyped container
// as it is (spec §3.14), after the error that says so.
std::string Checker::variant_refusal(const Type &p_type) const {
	const std::string loss = encoding_loss(p_type, "A Variant", true);
	if (!loss.empty()) {
		return " " + loss;
	}
	if (is_typed_container(p_type) && is_boxed(p_type)) {
		return " Its elements exist only in this language; convert it explicitly with " + p_type.name + "(x), a copy with the elements encoded.";
	}
	return std::string();
}

// Why a function value does not go to a Callable or a Variant, whose
// calls encode as those of a pub function do (spec §10.1).
std::string Checker::callable_refusal(const Type &p_function) const {
	for (size_t i = 1; i <= p_function.args.size(); i++) {
		const size_t part = i % p_function.args.size(); // The result last.
		const std::string loss = encoding_loss(p_function.args[part], "The engine", false, false, part == 0 ? std::string("its result") : "its parameter " + std::to_string(part));
		if (!loss.empty()) {
			return " " + loss;
		}
	}
	return std::string();
}

// Whether a branch of the value, or of what it casts, is GDScript's null
// literal.
static bool null_branch(const Expr &p_value) {
	const auto null = [](const std::unique_ptr<Expr> &p_branch) { return p_branch && (p_branch->kind == ExprKind::NoneLiteral || null_branch(*p_branch)); };
	if (p_value.kind == ExprKind::Conditional) {
		return null(p_value.left) || null(p_value.right);
	}
	return p_value.kind == ExprKind::Cast && p_value.left && null_branch(*p_value.left);
}

// Whether `p_node` tests a value that `p_is` holds for, for null: by its
// truth, by == or != null, or with is_instance_valid().
template <typename Node, typename F>
static bool tests_null(const Node &p_node, const F &p_is) {
	const auto named = [&](const std::unique_ptr<Expr> &p_expr) { return p_expr && p_is(*p_expr); };
	bool found = false;
	if constexpr (std::is_same_v<Node, Stmt>) {
		found = (p_node.kind == StmtKind::If || p_node.kind == StmtKind::While) && named(p_node.condition);
	} else if constexpr (std::is_same_v<Node, Expr>) {
		const TokenKind op = p_node.op;
		const bool compared = (op == TokenKind::EqualEqual || op == TokenKind::BangEqual) && ((p_node.left && p_node.left->kind == ExprKind::NoneLiteral) || (p_node.right && p_node.right->kind == ExprKind::NoneLiteral));
		if (p_node.kind == ExprKind::Unary) {
			found = (op == TokenKind::Not || op == TokenKind::Bang) && named(p_node.left);
		} else if (p_node.kind == ExprKind::Binary) {
			found = (op == TokenKind::And || op == TokenKind::Or || compared) && (named(p_node.left) || named(p_node.right));
		} else if (p_node.kind == ExprKind::Conditional) {
			found = named(p_node.base);
		} else if (p_node.kind == ExprKind::Call) {
			found = !p_node.base && p_node.text == "is_instance_valid" && p_node.args.size() == 1 && named(p_node.args[0]);
		}
	}
	for_each_child(p_node, [&](const auto &p_child) { found = found || tests_null(p_child, p_is); });
	return found;
}

// Whether `p_node` tests the variable `p_name` for null after token `p_after`.
template <typename Node>
static bool tests_null(const Node &p_node, const std::string &p_name, uint32_t p_after) {
	return tests_null(p_node, [&](const Expr &p_expr) { return p_expr.kind == ExprKind::Name && p_expr.text == p_name && p_expr.range.first > p_after; });
}

// Whether the code tests for null what the class type written at
// `p_written` in this file is declared for: a local or a parameter after it
// in its function, a member in the class.
bool Checker::tested_for_null(const TypeRef &p_written) const {
	const std::vector<Token> &tokens = cls.source->tokens;
	const uint32_t first = p_written.range.first;
	if (first < 2 || tokens[first - 1].kind != TokenKind::Colon || tokens[first - 2].kind != TokenKind::Identifier) {
		return false;
	}
	const auto in = [&](const FuncDecl &p_function) { return p_function.range.first <= first && first <= p_function.range.last; };
	const FuncDecl *scope = function && in(*function) ? function : nullptr;
	for (const FuncDecl &each : cls.functions) {
		scope = scope ? scope : (in(each) ? &each : nullptr);
	}
	const std::string &name = tokens[first - 2].text;
	if (!scope) {
		return tests_null(cls, name, 0);
	}
	return std::any_of(scope->body.begin(), scope->body.end(), [&](const std::unique_ptr<Stmt> &p_stmt) { return tests_null(*p_stmt, name, first); });
}

// Gives the error reported last, at the member `p_name` of `p_base`, the fix
// that declares @owner(T) (spec §7.3) when `p_base` reads `owner` of a file's
// class without it. T is the nearest class of the owners that the scenes give
// its nodes, which has the member: of each, the root of the scene that stores
// it, or of each scene that instances that one where it is the root. None
// when it is the root of a scene used as a root, or when the class tests
// `owner` for null, which the read with @owner(T) fails on instead.
void Checker::fix_owner(const Expr &p_base, builtin::MemberName::Kind p_kind, const std::string &p_name) {
	if (!options.project || p_base.kind != ExprKind::Name || p_base.text != "owner" || p_base.target != Target::SelfProperty || cls.owner_ref || !cls.name.empty() || tests_null(cls, "owner", 0)) {
		return;
	}
	fix_requirement(FixKind::Owner, p_kind, p_name, [&](const Scene &p_scene, const ViewNode &p_placed) -> std::optional<const ViewNode *> {
		const ViewNode *owner = p_placed.owner.empty() ? nullptr : view_node(p_scene, p_placed.owner);
		return owner || classes.root_use(p_scene.path).empty() ? std::optional<const ViewNode *>(owner) : std::nullopt;
	});
}

// Whether `p_expr` gives this node's parent, which @parent(T) types (spec
// §7.3): get_parent(), $".." or get_node(".."), or a local of the function
// that one of them gives and that nothing assigns again.
bool Checker::reads_parent(const Expr &p_expr) const {
	const bool on_self = !p_expr.base || p_expr.base->kind == ExprKind::Self;
	if (p_expr.kind == ExprKind::Call) {
		const bool up = p_expr.text == "get_node" && p_expr.args.size() == 1 && p_expr.args[0]->kind == ExprKind::StringLiteral && p_expr.args[0]->text == "..";
		return on_self && ((p_expr.text == "get_parent" && p_expr.args.empty()) || up);
	}
	if (p_expr.kind == ExprKind::GetNode) {
		return p_expr.text == "..";
	}
	if (p_expr.kind != ExprKind::Name || p_expr.target != Target::Local || !function) {
		return false;
	}
	const Expr *value = nullptr;
	bool assigned = false;
	const auto visit = [&](const auto &p_self, const auto &p_node) -> void {
		if constexpr (std::is_same_v<std::decay_t<decltype(p_node)>, Stmt>) {
			if (p_node.kind == StmtKind::Var && p_node.local == p_expr.index) {
				value = p_node.value.get();
			}
			const Expr *target = p_node.kind == StmtKind::Assign ? p_node.target.get() : nullptr;
			assigned = assigned || (target && target->kind == ExprKind::Name && target->target == Target::Local && target->index == p_expr.index);
		}
		for_each_child(p_node, [&](const auto &p_child) { p_self(p_self, p_child); });
	};
	for (const std::unique_ptr<Stmt> &stmt : function->body) {
		visit(visit, *stmt);
	}
	return value && value->kind != ExprKind::Name && !assigned && reads_parent(*value);
}

// Gives the error reported last, at the member `p_name` of `p_base`, which
// Node lacks, the fix that declares @parent(T) (spec §7.3) when `p_base`
// reads the parent of a file's class without it. T is the nearest class of
// the parents that the scenes give its nodes, which has the member: of each,
// its parent in the scene that stores it, or in each scene that instances
// that one where it is the root. None when it is the root of a scene used as
// a root, whose parent the program gives, or when the class tests the parent
// for null, which @parent(T) fails on as it becomes ready instead.
void Checker::fix_parent(const Expr &p_base, builtin::MemberName::Kind p_kind, const std::string &p_name) {
	if (!options.project || cls.parent_ref || !cls.name.empty() || !reads_parent(p_base) || named_member(Type::object("Node"), p_kind, p_name).found) {
		return;
	}
	const bool tested = tests_null(cls, [&](const Expr &p_expr) { return p_expr.kind != ExprKind::Name && reads_parent(p_expr); });
	if (tested || (p_base.kind == ExprKind::Name && function && std::any_of(function->body.begin(), function->body.end(), [&](const std::unique_ptr<Stmt> &p_stmt) { return tests_null(*p_stmt, p_base.text, 0); }))) {
		return;
	}
	fix_requirement(FixKind::Parent, p_kind, p_name, [&](const Scene &p_scene, const ViewNode &p_placed) -> std::optional<const ViewNode *> {
		const ViewNode *parent = p_placed.path == "." ? nullptr : view_node(p_scene, parent_path(p_placed.path));
		return parent || classes.root_use(p_scene.path).empty() ? std::optional<const ViewNode *>(parent) : std::nullopt;
	});
}

// Gives the error reported last the fix that declares @owner(T) or
// @parent(T), where the scenes place the file's class, of the class of the
// nodes that `p_required` gives for each of its placements, which must have
// the member `p_name`: none for a placement whose node only the program
// gives, null for one that another scene gives.
void Checker::fix_requirement(FixKind p_fix, builtin::MemberName::Kind p_kind, const std::string &p_name, const std::function<std::optional<const ViewNode *>(const Scene &, const ViewNode &)> &p_required) {
	const auto placed = [&](const SceneNode &p_node) { return extends_script(p_node.script.empty() ? p_node.instance_script : p_node.script, options.path); };
	std::optional<Type> common;
	for (const Scene &scene : classes.scenes_placing(options.path)) {
		for (const SceneNode &node : scene.nodes) {
			const ViewNode *at = placed(node) ? view_node(scene, node.path) : nullptr;
			const std::optional<const ViewNode *> required = at ? p_required(scene, *at) : std::optional<const ViewNode *>(nullptr);
			if (!required) {
				return;
			}
			if (!*required) {
				continue;
			}
			const SceneNode &found = (*required)->node;
			const std::string &script = found.script.empty() ? found.instance_script : found.script;
			const ClassDecl *header = is_script_path(script) ? script_header(script) : nullptr;
			const Type type = header ? script_class_type(*header, script) : (script.empty() ? Type::object(found.type) : Type::of(TypeKind::Error));
			common = common ? common_type(*common, type) : type;
			if (common->is_error()) {
				return;
			}
		}
	}
	// Before the keyword of the header that comes first, class_name or extends,
	// which a class with `owner` or a parent has unless a syntax error hid it.
	const uint32_t name = std::min(cls.class_name_token, cls.extends_token);
	const std::string written = common ? common->to_string() : std::string();
	if (!common || name == NO_TOKEN || written.find(".pet") != std::string::npos || !named_member(*common, p_kind, p_name).found) {
		return;
	}
	const std::string annotation = std::string(p_fix == FixKind::Owner ? "@owner(" : "@parent(") + written + ")";
	const uint32_t header = name - 1;
	Fix declared = writing({ { TokenRange{ header, header }, annotation + "\n" + cls.source->tokens[header].text } }, p_fix);
	declared.title = "Write " + annotation;
	fix(std::move(declared));
}

// The built-in type that GDScript converts a value of `p_from` to where a
// `p_to` is written, by its constructor, as it may convert one without loss
// of kind (core/variant/variant.cpp:532-800,
// modules/gdscript/gdscript_vm.cpp:1425-1438, 2812-2826; ed1daf0), and that
// constructor takes it here too; empty for another. float to int is
// IntConversion, an Array to a packed array PackedArray.
std::string Checker::strict_conversion(const Type &p_from, const Type &p_to) {
	static const std::set<std::pair<std::string, std::string>> strict = {
		{ "bool", "int" }, { "bool", "float" }, { "int", "bool" }, { "float", "bool" },
		{ "String", "NodePath" }, { "String", "StringName" }, { "StringName", "String" }, { "NodePath", "String" },
		{ "Vector2", "Vector2i" }, { "Vector2i", "Vector2" }, { "Vector3", "Vector3i" }, { "Vector3i", "Vector3" },
		{ "Vector4", "Vector4i" }, { "Vector4i", "Vector4" }, { "Rect2", "Rect2i" }, { "Rect2i", "Rect2" },
		{ "Transform2D", "Transform3D" }, { "Quaternion", "Basis" }, { "Basis", "Quaternion" }, { "Transform3D", "Transform2D" },
		{ "Transform3D", "Quaternion" }, { "Transform3D", "Basis" }, { "Transform3D", "Projection" }, { "Projection", "Transform3D" },
		{ "Color", "String" }, { "Color", "int" }
	};
	const std::string from = p_from.args.empty() ? p_from.builtin_name() : std::string();
	const std::string to = p_to.args.empty() ? p_to.builtin_name() : std::string();
	const bool packed = from.rfind("Packed", 0) == 0 && from.size() > 11 && from.compare(from.size() - 5, 5, "Array") == 0;
	if (from.empty() || to.empty() || !(strict.count({ to, from }) || (to == "Array" && packed))) {
		return std::string();
	}
	const builtin::Class *made = builtin::find_class(to);
	for (uint32_t i = 0; made && i < made->constructor_count; i++) {
		if (made->constructors[i].argument_count == 1 && from == made->constructors[i].arguments[0].type) {
			return to;
		}
	}
	return std::string();
}

// `p_written` is the type of where the value goes, as written for a variable
// or a parameter in this file or else in that of the class at `p_owner`;
// `p_converts`, whether GDScript converts the value to its type there.
void Checker::expect_assignable(const Expr &p_value, const Type &p_from, const Type &p_to, const char *p_action, const TypeRef *p_written, bool p_converts, const std::string &p_owner) {
	if (p_to.kind == TypeKind::Float) {
		keep(p_value);
	}
	if (assignable(p_from, p_to)) {
		expect_implemented(p_value, p_from, p_to);
		expect_scene_fits(p_value, p_to);
		return;
	}
	// GDScript holds the null there that the code gives or tests for, not
	// failing where an unwrap would (architecture §6.6).
	const bool here = p_owner.empty() || in_this_file(p_owner);
	if (p_written && p_to.kind == TypeKind::Object && !p_to.is_optional() && (null_branch(p_value) || (p_from.is_optional() && here && tested_for_null(*p_written)))) {
		write_optional(*p_written, p_owner);
	}
	std::string message = std::string("Cannot ") + p_action + " a value of type " + p_from.to_string() + " as " + p_to.to_string() + ".";
	if (p_from.kind == TypeKind::Float && p_to.kind == TypeKind::Int && p_converts) {
		message += " Convert explicitly with int(x).";
	}
	const Type &to = p_to.unwrapped();
	if (to.kind == TypeKind::Enum && (p_from.kind == TypeKind::Int || p_from.kind == TypeKind::Enum)) {
		message += " Convert explicitly with " + enum_spelling(to) + "(x)" + (to.values->is_engine ? "." : ", which checks that it is one of the values.");
	}
	const bool untyped_view = p_to.kind == TypeKind::Builtin && p_to.args.empty() && p_to.name == p_from.name;
	if (p_to.kind == TypeKind::Variant || untyped_view) {
		message += variant_refusal(p_from);
	}
	if (p_from.kind == TypeKind::Function && (p_to.kind == TypeKind::Variant || p_to == Type::builtin("Callable"))) {
		message += callable_refusal(p_from);
	}
	if (p_from.kind == TypeKind::Variant) {
		message += variant_hint(p_to.unwrapped());
	}
	if (is_typed_container(p_to) && p_from.kind == TypeKind::Builtin && p_from.args.empty() && p_from.name == p_to.name) {
		message += " Its elements may be of any type; narrow it with `if x is " + p_to.to_string() + ":`, or copy them in with assign().";
	}
	error(p_value.range, message);
	about(p_value.range, { typed_by(p_value) });
	if (p_from.kind == TypeKind::Variant && p_value.kind == ExprKind::Subscript) {
		needs_element(*p_value.base, p_to);
	}
	if (p_to.kind == TypeKind::Variant && lost_in_encoding(p_from, *this, false) == p_from) {
		fix({ { p_value.range, operand(p_value) + fitting_call(p_from) } }, FixKind::BothLevels);
	} else if (p_from.is_arguments() && p_to.unwrapped() == Type::builtin("Array")) {
		// The Array that GDScript gives (spec §9.6).
		fix({ { p_value.range, "Array(" + cls.source->text_of(p_value.range) + ")" } }, FixKind::ArgumentsArray);
	} else if (p_from.kind == TypeKind::Float && p_to.kind == TypeKind::Int && p_converts) {
		// GDScript converts it as int(x) does, toward zero
		// (modules/gdscript/gdscript_byte_codegen.cpp:934-939, 992-997,
		// gdscript_vm.cpp:1433-1438, core/variant/variant_construct.cpp:69;
		// ed1daf0).
		fix({ { p_value.range, "int(" + cls.source->text_of(p_value.range) + ")" } }, FixKind::IntConversion);
	} else if (p_from.kind == TypeKind::Builtin && p_from.name == "Array" && p_to.kind == TypeKind::Builtin && p_to.name.rfind("Packed", 0) == 0) {
		// GDScript takes it and converts it element by element, as the
		// engine's constructor does (core/variant/variant.cpp:814-819,
		// 2076-2084, 2185-2191, core/variant/variant_construct.h:637-655;
		// ed1daf0).
		fix({ { p_value.range, p_to.name + "(" + cls.source->text_of(p_value.range) + ")" } }, FixKind::PackedArray);
	} else if (const std::string made = p_converts ? strict_conversion(p_from, p_to) : std::string(); !made.empty()) {
		fix({ { p_value.range, made + "(" + cls.source->text_of(p_value.range) + ")" } }, FixKind::Conversion);
	} else if ((p_from.kind == TypeKind::Int || p_from.kind == TypeKind::Enum) && to.kind == TypeKind::Enum) {
		// GDScript takes the int as it is (modules/gdscript/gdscript_analyzer.cpp:
		// 6397-6400; ed1daf0), and the int of another enum where the value has
		// no type, as Project-Heartbeat's file_dialog.mode =
		// FileDialog.FILE_MODE_OPEN_FILE. E(x) keeps it so for an enum of the
		// engine, which is open, and for one of the values; it checks any other
		// (spec §3.7).
		const bool kept = to.values->is_engine || (p_value.constant && p_value.constant->kind == ConstValue::Kind::Int && to.values->has(p_value.constant->i));
		fix({ { p_value.range, enum_spelling(to) + "(" + cls.source->text_of(p_value.range) + ")" } }, kept ? FixKind::Enum : FixKind::CheckedEnum);
	} else if (p_from.kind == TypeKind::None && p_written) {
		fix_optional(*p_written, p_owner); // As GDScript holds the null.
	} else if (p_from.kind == TypeKind::Option && p_from.args[0].is_optional() && p_to.is_optional() && assignable(p_from.args[0], p_to)) {
		// Some(None) becomes None, as GDScript's one null is both.
		fix({ { p_value.range, operand(p_value) + ".flatten()" } }, FixKind::Flatten);
	} else if (p_from.is_optional() && !p_to.is_optional() && assignable(p_from.unwrapped(), p_to)) {
		// It fails here, not where GDScript uses the null later (spec §1.2).
		// The None of a missing key goes in a T? first, as GDScript keeps the
		// null that get() gives where the code may test it.
		const bool missing_key = p_value.kind == ExprKind::Call && p_value.target == Target::GetOrNone && p_written;
		if (missing_key) {
			fix_optional(*p_written, p_owner);
		}
		fix({ { p_value.range, operand(p_value) + ".unwrap()" } }, FixKind::Unwrap);
		if (p_written && !missing_key) {
			fix_optional(*p_written, p_owner);
		}
	} else if (is_untyped_scenes(p_from) && p_from.kind == TypeKind::Object && is_typed_scene(p_to.unwrapped())) {
		read_wide(p_value, p_to); // A scene of unknown root, which the roots that flow in may type (architecture §6.6).
	} else if (downcast(p_from, p_to)) {
		// GDScript checks it as the program runs (architecture §6.6): its null
		// goes through, and a value of another class fails where unwrap()
		// does. A name that reads without calling anything is tested for None
		// first; another value that may be None gives None for any class.
		read_wide(p_value, p_to);
		const std::string cast = operand(p_value) + " as " + p_to.unwrapped().to_string();
		const bool plain = p_value.kind == ExprKind::Name && (p_value.target == Target::Local || (p_value.target == Target::Member && cls.all_members[size_t(p_value.index)]->getter.empty()));
		std::string written = "(" + cast + ").unwrap()";
		if (p_from.is_optional() && p_to.is_optional() && plain) {
			written += " if " + p_value.text + " != None else None";
		} else if (p_from.is_optional()) {
			written = cast;
		}
		if (cast.find(".pet") == std::string::npos) {
			fix({ { p_value.range, written } }, FixKind::Cast);
		}
	}
}

// Whether a value of a class goes where a subclass of it is expected.
bool Checker::downcast(const Type &p_from, const Type &p_to) const {
	const Type from = p_from.unwrapped();
	const Type to = p_to.unwrapped();
	const auto plain = [](const Type &p_class) { return p_class.kind == TypeKind::Object && !p_class.is_interface && p_class.args.empty(); };
	return plain(from) && plain(to) && assignable(to, from);
}

void Checker::expect_condition(Expr &r_condition) {
	const Type type = check_value(r_condition);
	if (type.is_error() || type.kind == TypeKind::Bool) {
		return;
	}
	error(r_condition.range, "A condition must be bool, found " + type.to_string() + "." + truth_hint(type, false));
	if (type.kind == TypeKind::Variant) {
		about(r_condition.range, { typed_by(r_condition) });
	}
	fix_truth({ { r_condition.range, &r_condition } }, false);
}

} // namespace petrichor::compiler::checking
