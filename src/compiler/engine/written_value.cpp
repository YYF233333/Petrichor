#include "compiler/engine/written_value.h"

#include "compiler/syntax/token.h"

#include <cctype>
#include <charconv>
#include <cstring>
#include <limits>
#include <optional>
#include <string>
#include <utility>
#include <vector>

namespace petrichor::compiler::engine {

namespace wire = front::wire;
using wire::Builtin;
using wire::ConstVal;
using wire::View;

namespace {

ConstVal later() {
	return { ConstVal::Later{} };
}

ConstVal float_of(double p_value, bool p_single) {
	const double value = p_single ? double(float(p_value)) : p_value;
	ConstVal::Float made;
	std::memcpy(&made.bits, &value, sizeof(value));
	return { made };
}

ConstVal parts(Builtin p_type, std::vector<ConstVal> p_values) {
	return { ConstVal::Parts{ p_type, std::move(p_values) } };
}

enum class Holds : uint8_t {
	Floats, // In the width of the type.
	Ints,
	Texts,
};

// How a math type is written: the numbers of the members that hold it, one member after
// the other (Front.storedMembers).
struct Shape {
	const char *name;
	Builtin type;
	std::optional<Builtin> member; // None where the members are the numbers themselves.
	size_t members;
	size_t numbers; // Of each member.
	Holds holds = Holds::Floats;
};
const Shape SHAPES[] = {
	{ "Vector2", Builtin::Vector2, std::nullopt, 1, 2 },
	{ "Vector2i", Builtin::Vector2i, std::nullopt, 1, 2, Holds::Ints },
	{ "Vector3", Builtin::Vector3, std::nullopt, 1, 3 },
	{ "Vector3i", Builtin::Vector3i, std::nullopt, 1, 3, Holds::Ints },
	{ "Vector4", Builtin::Vector4, std::nullopt, 1, 4 },
	{ "Vector4i", Builtin::Vector4i, std::nullopt, 1, 4, Holds::Ints },
	{ "Quaternion", Builtin::Quaternion, std::nullopt, 1, 4 },
	{ "Color", Builtin::Color, std::nullopt, 1, 4 },
	{ "Rect2", Builtin::Rect2, Builtin::Vector2, 2, 2 },
	{ "Rect2i", Builtin::Rect2i, Builtin::Vector2i, 2, 2, Holds::Ints },
	{ "AABB", Builtin::Aabb, Builtin::Vector3, 2, 3 },
	{ "Transform2D", Builtin::Transform2D, Builtin::Vector2, 3, 2 },
	{ "Projection", Builtin::Projection, Builtin::Vector4, 4, 4 },
};

// Of math values the numbers of all of them, one after the other.
struct Packed {
	const char *name;
	Builtin type;
	std::optional<Builtin> element; // Of math values.
	Holds holds = Holds::Floats;
};
const Packed PACKED[] = {
	{ "PackedInt32Array", Builtin::PackedInt32Array, std::nullopt, Holds::Ints },
	{ "PackedInt64Array", Builtin::PackedInt64Array, std::nullopt, Holds::Ints },
	{ "PackedFloat32Array", Builtin::PackedFloat32Array, std::nullopt },
	{ "PackedFloat64Array", Builtin::PackedFloat64Array, std::nullopt },
	{ "PackedStringArray", Builtin::PackedStringArray, std::nullopt, Holds::Texts },
	{ "PackedVector2Array", Builtin::PackedVector2Array, Builtin::Vector2 },
	{ "PackedVector3Array", Builtin::PackedVector3Array, Builtin::Vector3 },
	{ "PackedVector4Array", Builtin::PackedVector4Array, Builtin::Vector4 },
	{ "PackedColorArray", Builtin::PackedColorArray, Builtin::Color },
};

using Values = std::optional<std::vector<ConstVal>>;
using Entries = std::optional<std::vector<std::pair<ConstVal, ConstVal>>>;

class Written {
public:
	Written(std::string_view p_text, const WrittenTypes &p_types) :
			rest_(p_text), types_(p_types) {}

	bool at_end() {
		blanks();
		return rest_.empty();
	}

	// Later where it cannot be read.
	ConstVal value(const View *p_type) {
		if (at_end()) {
			return later();
		}
		const char first = rest_[0];
		if (first == '"' || first == '&') {
			return text(p_type);
		}
		if (first == '[') {
			return array(std::nullopt);
		}
		if (first == '{') {
			return dictionary(std::nullopt);
		}
		return first == '-' || std::isdigit(uint8_t(first)) ? number(p_type) : named();
	}

private:
	void blanks() {
		while (!rest_.empty() && std::isspace(uint8_t(rest_[0]))) {
			rest_.remove_prefix(1);
		}
	}

	bool eat(char p_sign) {
		if (at_end() || rest_[0] != p_sign) {
			return false;
		}
		rest_.remove_prefix(1);
		return true;
	}

	// A name or a number.
	std::string_view word() {
		blanks();
		size_t size = 0;
		while (size < rest_.size() && (std::isalnum(uint8_t(rest_[size])) || std::strchr("_+-.", rest_[size]))) {
			size++;
		}
		const std::string_view found = rest_.substr(0, size);
		rest_.remove_prefix(size);
		return found;
	}

	std::optional<std::string> quoted() {
		if (!eat('"')) {
			return std::nullopt;
		}
		static constexpr std::string_view ESCAPES = "abfnrtv'\"\\";
		static constexpr std::string_view MEANINGS = "\a\b\f\n\r\t\v'\"\\";
		std::string text;
		while (!rest_.empty() && rest_[0] != '"') {
			char next = rest_[0];
			if (next == '\\') {
				rest_.remove_prefix(1);
				const size_t escape = rest_.empty() ? std::string_view::npos : ESCAPES.find(rest_[0]);
				if (escape == std::string_view::npos) {
					return std::nullopt;
				}
				next = MEANINGS[escape];
			}
			text += next;
			rest_.remove_prefix(1);
		}
		return eat('"') ? std::optional<std::string>(std::move(text)) : std::nullopt;
	}

	ConstVal text(const View *p_type) {
		const bool name = eat('&');
		std::optional<std::string> found = quoted();
		if (!found) {
			return later();
		}
		const View::Builtin *type = p_type ? p_type->if_is<View::Builtin>() : nullptr;
		if (name || (type && type->b == Builtin::StringName)) {
			return { ConstVal::StringName{ std::move(*found) } };
		}
		if (type && type->b == Builtin::NodePath) {
			return { ConstVal::NodePath{ std::move(*found) } };
		}
		return { ConstVal::String{ std::move(*found) } };
	}

	static std::optional<double> float_in(std::string_view p_word) {
		const bool minus = !p_word.empty() && p_word[0] == '-';
		const std::string_view digits = p_word.substr(minus);
		double value = 0;
		if (digits == "inf") {
			value = std::numeric_limits<double>::infinity();
		} else if (digits == "nan") {
			value = std::numeric_limits<double>::quiet_NaN();
		} else if (!digits.empty() && std::isdigit(uint8_t(digits[0]))) {
			value = syntax::float_value(digits);
		} else {
			return std::nullopt;
		}
		return minus ? -value : value;
	}

	ConstVal number(const View *p_type) {
		const std::string_view found = word();
		const View::Builtin *type = p_type ? p_type->if_is<View::Builtin>() : nullptr;
		int64_t whole = 0;
		const auto [end, error] = std::from_chars(found.data(), found.data() + found.size(), whole);
		if (error == std::errc() && end == found.data() + found.size() && !(type && type->b == Builtin::Float)) {
			const View::Enum *of = p_type ? p_type->if_is<View::Enum>() : nullptr;
			return of ? ConstVal{ ConstVal::Enum{ of->e, whole } } : ConstVal{ ConstVal::Int{ whole } };
		}
		const std::optional<double> value = float_in(found);
		return value ? float_of(*value, false) : later();
	}

	Values list(char p_open, char p_close, const View *p_element) {
		std::vector<ConstVal> values;
		if (!eat(p_open)) {
			return std::nullopt;
		}
		while (!eat(p_close)) {
			if (!values.empty() && !eat(',')) {
				return std::nullopt;
			}
			values.push_back(value(p_element));
			if (values.back().if_is<ConstVal::Later>()) {
				return std::nullopt;
			}
		}
		return values;
	}

	ConstVal array(std::optional<View> p_of) {
		Values values = list('[', ']', p_of ? &*p_of : nullptr);
		return values ? ConstVal{ ConstVal::Array{ std::move(p_of), std::move(*values) } } : later();
	}

	ConstVal dictionary(std::optional<std::pair<View, View>> p_of) {
		ConstVal::Dict made;
		if (!eat('{')) {
			return later();
		}
		while (!eat('}')) {
			if (!made.kvs.empty() && !eat(',')) {
				return later();
			}
			ConstVal key = value(p_of ? &p_of->first : nullptr);
			if (key.if_is<ConstVal::Later>() || !eat(':')) {
				return later();
			}
			ConstVal of = value(p_of ? &p_of->second : nullptr);
			if (of.if_is<ConstVal::Later>()) {
				return later();
			}
			made.kvs.emplace_back(std::move(key), std::move(of));
		}
		made.of = std::move(p_of);
		return { std::move(made) };
	}

	// The numbers in the brackets after a name.
	std::optional<std::vector<double>> numbers() {
		std::vector<double> found;
		if (!eat('(')) {
			return std::nullopt;
		}
		while (!eat(')')) {
			if (!found.empty() && !eat(',')) {
				return std::nullopt;
			}
			const std::optional<double> value = float_in(word());
			if (!value) {
				return std::nullopt;
			}
			found.push_back(*value);
		}
		return found;
	}

	// `p_count` numbers of a value of the type `p_type`.
	ConstVal::Parts held(Builtin p_type, const double *p_numbers, size_t p_count, Holds p_holds) const {
		ConstVal::Parts made{ p_type, {} };
		for (size_t i = 0; i < p_count; i++) {
			made.vs.push_back(p_holds == Holds::Ints ? ConstVal{ ConstVal::Int{ int64_t(p_numbers[i]) } } : float_of(p_numbers[i], types_.single(p_type)));
		}
		return made;
	}

	ConstVal shaped(const Shape &p_shape, const std::vector<double> &p_numbers) const {
		if (p_numbers.size() != p_shape.members * p_shape.numbers) {
			return later();
		}
		if (!p_shape.member) {
			return { held(p_shape.type, p_numbers.data(), p_numbers.size(), p_shape.holds) };
		}
		std::vector<ConstVal> members;
		for (size_t i = 0; i < p_shape.members; i++) {
			members.push_back({ held(*p_shape.member, p_numbers.data() + i * p_shape.numbers, p_shape.numbers, p_shape.holds) });
		}
		return parts(p_shape.type, std::move(members));
	}

	// The engine writes a basis by rows, and its members `x`, `y` and `z` are the columns.
	ConstVal basis(const std::vector<double> &p_numbers) const {
		std::vector<ConstVal> columns;
		for (size_t i = 0; i < 3; i++) {
			const double column[] = { p_numbers[i], p_numbers[3 + i], p_numbers[6 + i] };
			columns.push_back({ held(Builtin::Vector3, column, 3, Holds::Floats) });
		}
		return parts(Builtin::Basis, std::move(columns));
	}

	ConstVal packed(const Packed &p_packed) {
		if (p_packed.holds == Holds::Texts) {
			Values values = list('(', ')', nullptr);
			return values ? parts(p_packed.type, std::move(*values)) : later();
		}
		const std::optional<std::vector<double>> found = numbers();
		if (!found) {
			return later();
		}
		if (!p_packed.element) {
			return { held(p_packed.type, found->data(), found->size(), p_packed.holds) };
		}
		const size_t each = *p_packed.element == Builtin::Vector2 ? 2 : (*p_packed.element == Builtin::Vector3 ? 3 : 4);
		if (found->size() % each != 0) {
			return later();
		}
		std::vector<ConstVal> elements;
		for (size_t at = 0; at < found->size(); at += each) {
			elements.push_back({ held(*p_packed.element, found->data() + at, each, Holds::Floats) });
		}
		return parts(p_packed.type, std::move(elements));
	}

	// What stands between the square brackets of a typed container.
	std::optional<View> element(char p_after) {
		const std::string_view name = word();
		return !name.empty() && eat(p_after) ? std::optional<View>(types_.named(name)) : std::nullopt;
	}

	ConstVal named() {
		const std::string_view name = word();
		if (name == "null") {
			return { ConstVal::None{} };
		}
		if (name == "true" || name == "false") {
			return { ConstVal::Bool{ name == "true" } };
		}
		if (name == "inf" || name == "nan") {
			return float_of(*float_in(name), false);
		}
		if (name == "NodePath") {
			std::optional<std::string> path = eat('(') ? quoted() : std::nullopt;
			return path && eat(')') ? ConstVal{ ConstVal::NodePath{ std::move(*path) } } : later();
		}
		// With something in it, the first three have a number of this run of the engine, and
		// the bytes are written as Base64.
		for (const auto &[empty, type] : { std::make_pair("Callable", Builtin::BareCallable), std::make_pair("Signal", Builtin::BareSignal), std::make_pair("RID", Builtin::Rid), std::make_pair("PackedByteArray", Builtin::PackedByteArray) }) {
			if (name == empty) {
				return eat('(') && eat(')') ? parts(type, {}) : later();
			}
		}
		for (const Packed &of : PACKED) {
			if (name == of.name) {
				return packed(of);
			}
		}
		if (name == "Array") {
			const std::optional<View> of = eat('[') ? element(']') : std::nullopt;
			ConstVal found = of && eat('(') ? array(of) : later();
			return found.if_is<ConstVal::Later>() || eat(')') ? found : later();
		}
		if (name == "Dictionary") {
			const std::optional<View> key = eat('[') ? element(',') : std::nullopt;
			const std::optional<View> of = key ? element(']') : std::nullopt;
			ConstVal found = of && eat('(') ? dictionary(std::make_pair(*key, *of)) : later();
			return found.if_is<ConstVal::Later>() || eat(')') ? found : later();
		}
		const std::optional<std::vector<double>> found = numbers();
		if (!found) {
			return later();
		}
		for (const Shape &shape : SHAPES) {
			if (name == shape.name) {
				return shaped(shape, *found);
			}
		}
		if (name == "Basis" && found->size() == 9) {
			return basis(*found);
		}
		if (name == "Transform3D" && found->size() == 12) {
			return parts(Builtin::Transform3D, { basis(*found), { held(Builtin::Vector3, found->data() + 9, 3, Holds::Floats) } });
		}
		if (name == "Plane" && found->size() == 4) {
			return parts(Builtin::Plane, { { held(Builtin::Vector3, found->data(), 3, Holds::Floats) }, float_of((*found)[3], types_.single(Builtin::Plane)) });
		}
		return later();
	}

	std::string_view rest_;
	const WrittenTypes &types_;
};

} // namespace

ConstVal written_value(std::string_view p_text, const View &p_type, const WrittenTypes &p_types) {
	Written written(p_text, p_types);
	ConstVal value = written.value(&p_type);
	return written.at_end() ? value : later();
}

} // namespace petrichor::compiler::engine
