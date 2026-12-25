#include "compiler/scene/scene_facts.h"
#include "compiler/syntax/token.h"

#include <algorithm>
#include <cctype>
#include <charconv>
#include <optional>
#include <string>
#include <string_view>
#include <unordered_map>
#include <utility>
#include <vector>

// The engine's text format, as VariantParser reads it
// (core/variant/variant_parser.cpp:163-1836 at 6b1d992) and ResourceLoaderText asks for
// it (scene/resources/resource_format_text.cpp:152-860).

namespace petrichor::compiler::scene {

using base::Span;

namespace {

enum class TokenKind : uint8_t {
	End,
	Sign, // One of `{}[](),.:=`.
	Name,
	Number,
	Text,
	TextName, // &"…"
	Color,
	Error,
};

struct Token {
	TokenKind kind = TokenKind::End;
	char sign = 0;
	bool whole = false; // A number without a point and an exponent.
	std::string text; // Of a name, and of a text without its quotes and escapes.
	int64_t integer = 0;
	double real = 0.0;
	Span span; // Of a text what is between its quotes.

	bool is(char p_sign) const { return kind == TokenKind::Sign && sign == p_sign; }
};

// Containers in containers. The engine writes at most 100 of them (MAX_RECURSION,
// core/typedefs.h:260 at 6b1d992), each two of these if it is typed.
constexpr int DEEPEST = 256;

// The names by which a file may call a type of today.
const std::unordered_map<std::string_view, std::string_view> OLD_NAMES = {
	{ "Matrix32", "Transform2D" },
	{ "Quat", "Quaternion" },
	{ "Rect3", "AABB" },
	{ "Matrix3", "Basis" },
	{ "Transform", "Transform3D" },
	{ "PoolByteArray", "PackedByteArray" },
	{ "ByteArray", "PackedByteArray" },
	{ "PackedIntArray", "PackedInt32Array" },
	{ "PoolIntArray", "PackedInt32Array" },
	{ "IntArray", "PackedInt32Array" },
	{ "PackedRealArray", "PackedFloat32Array" },
	{ "PoolRealArray", "PackedFloat32Array" },
	{ "FloatArray", "PackedFloat32Array" },
	{ "PoolStringArray", "PackedStringArray" },
	{ "StringArray", "PackedStringArray" },
	{ "PoolVector2Array", "PackedVector2Array" },
	{ "Vector2Array", "PackedVector2Array" },
	{ "PoolVector3Array", "PackedVector3Array" },
	{ "Vector3Array", "PackedVector3Array" },
	{ "PoolVector4Array", "PackedVector4Array" },
	{ "Vector4Array", "PackedVector4Array" },
	{ "PoolColorArray", "PackedColorArray" },
	{ "ColorArray", "PackedColorArray" },
};
const std::string_view CONSTRUCTORS[] = { "Vector2", "Vector2i", "Rect2", "Rect2i", "Vector3", "Vector3i", "Vector4", "Vector4i", "Transform2D", "Plane", "Quaternion", "AABB", "Basis", "Transform3D", "Projection", "Color", "RID", "Signal", "Callable", "PackedByteArray", "PackedInt32Array", "PackedInt64Array", "PackedFloat32Array", "PackedFloat64Array", "PackedStringArray", "PackedVector2Array", "PackedVector3Array", "PackedVector4Array", "PackedColorArray" };

bool is_digit(char p_char) {
	return p_char >= '0' && p_char <= '9';
}

bool in_name(char p_char) {
	return (p_char >= 'a' && p_char <= 'z') || (p_char >= 'A' && p_char <= 'Z') || p_char == '_' || is_digit(p_char);
}

void put_utf8(std::string &r_text, uint32_t p_char) {
	if (p_char < 0x80) {
		r_text += char(p_char);
	} else if (p_char < 0x800) {
		r_text += { char(0xC0 | (p_char >> 6)), char(0x80 | (p_char & 0x3F)) };
	} else if (p_char < 0x10000) {
		r_text += { char(0xE0 | (p_char >> 12)), char(0x80 | ((p_char >> 6) & 0x3F)), char(0x80 | (p_char & 0x3F)) };
	} else {
		r_text += { char(0xF0 | (p_char >> 18)), char(0x80 | ((p_char >> 12) & 0x3F)), char(0x80 | ((p_char >> 6) & 0x3F)), char(0x80 | (p_char & 0x3F)) };
	}
}

class Tokens {
public:
	explicit Tokens(std::string_view p_text) :
			text_(p_text) {}

	uint32_t at() const { return uint32_t(std::min(at_, text_.size())); }
	std::string_view text() const { return text_; }
	void back_to(uint32_t p_at) { at_ = p_at; }

	char peek() {
		skip();
		return at_ < text_.size() ? text_[at_] : '\0';
	}

	Token next() {
		skip();
		Token token;
		token.span = { at(), at() };
		if (at_ >= text_.size() || text_[at_] == '\0') {
			return token;
		}
		const char first = text_[at_];
		if (std::string_view("{}[](),.:=").find(first) != std::string_view::npos) {
			token.kind = TokenKind::Sign;
			token.sign = first;
			at_++;
		} else if (first == '#') {
			token.kind = TokenKind::Color;
			do {
				at_++;
			} while (at_ < text_.size() && std::isxdigit(uint8_t(text_[at_])));
		} else if (first == '"') {
			quoted(token, TokenKind::Text);
			return token;
		} else if (first == '&' || first == '@') {
			at_++;
			if (at_ < text_.size() && text_[at_] == '"') {
				quoted(token, TokenKind::TextName);
				return token;
			}
			token.kind = TokenKind::Error;
		} else if (is_digit(first) || (first == '-' && at_ + 1 < text_.size() && is_digit(text_[at_ + 1]))) {
			number(token);
		} else if (in_name(first) || first == '-') {
			// `-inf` is a name too.
			token.kind = TokenKind::Name;
			do {
				at_++;
			} while (at_ < text_.size() && in_name(text_[at_]));
			token.text = text_.substr(token.span.begin, at_ - token.span.begin);
		} else {
			token.kind = TokenKind::Error;
			at_++;
		}
		token.span.end = at();
		return token;
	}

	// The key before a `=`: the text in quotes, or everything without the blanks. None at
	// the next header and at the end.
	std::optional<std::string> key(Span &r_span, bool &r_wrong) {
		skip();
		std::string found;
		r_span = { at(), at() };
		while (at_ < text_.size()) {
			const char next = text_[at_];
			if (next == ';') {
				skip();
			} else if (next == '[' && found.empty()) {
				return std::nullopt;
			} else if (next == '=') {
				at_++;
				return found;
			} else if (next == '"') {
				const Token token = this->next();
				if (token.kind != TokenKind::Text) {
					break;
				}
				found = token.text;
				r_span = token.span;
			} else {
				if (uint8_t(next) > 32) {
					if (found.empty()) {
						r_span.begin = at();
					}
					found += next;
					r_span.end = at() + 1;
				}
				at_++;
			}
		}
		r_wrong = !found.empty();
		return std::nullopt;
	}

	// Past the bracket that closes the one before `at()`, whatever is between them.
	bool close() {
		for (int open = 1; open > 0;) {
			const Token token = next();
			if (token.kind == TokenKind::End || token.kind == TokenKind::Error) {
				return false;
			}
			open += token.is('(') ? 1 : (token.is(')') ? -1 : 0);
		}
		return true;
	}

private:
	// Blanks, and comments to the end of their lines.
	void skip() {
		while (at_ < text_.size() && (uint8_t(text_[at_] - 1) < 32 || text_[at_] == ';')) {
			if (text_[at_] == ';') {
				at_ = std::min(text_.find('\n', at_), text_.size());
			} else {
				at_++;
			}
		}
	}

	std::optional<uint32_t> hex(int p_digits) {
		uint32_t value = 0;
		for (int i = 0; i < p_digits; i++, at_++) {
			if (at_ >= text_.size() || !std::isxdigit(uint8_t(text_[at_]))) {
				return std::nullopt;
			}
			const char digit = char(std::tolower(uint8_t(text_[at_])));
			value = value * 16 + uint32_t(is_digit(digit) ? digit - '0' : digit - 'a' + 10);
		}
		return value;
	}

	// At the opening quote.
	void quoted(Token &r_token, TokenKind p_kind) {
		at_++;
		r_token.span.begin = at();
		r_token.kind = TokenKind::Error;
		uint32_t lead = 0; // The first half of a pair, `\uD83D\uDE00`.
		while (at_ < text_.size() && text_[at_] != '"') {
			// As much as has no escape, at once.
			const size_t end = std::min(text_.find_first_of("\"\\", at_), text_.size());
			if (end > at_) {
				if (lead) {
					return;
				}
				r_token.text += text_.substr(at_, end - at_);
				at_ = end;
				continue;
			}
			at_++;
			if (at_ >= text_.size()) {
				return;
			}
			const char escaped = text_[at_++];
			uint32_t meant = uint8_t(escaped);
			if (escaped == 'u' || escaped == 'U') {
				const std::optional<uint32_t> value = hex(escaped == 'U' ? 6 : 4);
				if (!value) {
					return;
				}
				meant = *value;
			} else if (const size_t known = std::string_view("btnfr").find(escaped); known != std::string_view::npos) {
				meant = uint8_t("\b\t\n\f\r"[known]);
			} else if (meant >= 0x80) {
				// The rest of the character follows as it stands.
				r_token.text += escaped;
				continue;
			}
			if ((meant & 0xFFFFFC00) == 0xD800 && !lead) {
				lead = meant;
				continue;
			}
			const bool trail = (meant & 0xFFFFFC00) == 0xDC00;
			if (trail != (lead != 0)) {
				return;
			}
			put_utf8(r_token.text, trail ? (lead << 10) + meant - ((0xD800u << 10) + 0xDC00 - 0x10000) : meant);
			lead = 0;
		}
		if (at_ >= text_.size() || lead) {
			return;
		}
		r_token.kind = p_kind;
		r_token.span.end = at();
		at_++;
	}

	void number(Token &r_token) {
		const auto digits = [&] {
			while (at_ < text_.size() && is_digit(text_[at_])) {
				at_++;
			}
		};
		r_token.kind = TokenKind::Number;
		r_token.whole = true;
		at_ += text_[at_] == '-';
		digits();
		if (at_ < text_.size() && text_[at_] == '.') {
			r_token.whole = false;
			at_++;
			digits();
		}
		if (at_ < text_.size() && (text_[at_] == 'e' || text_[at_] == 'E')) {
			r_token.whole = false;
			at_++;
			at_ += at_ < text_.size() && (text_[at_] == '-' || text_[at_] == '+');
			digits();
		}
		const std::string_view written = text_.substr(r_token.span.begin, at_ - r_token.span.begin);
		const bool minus = written[0] == '-';
		if (r_token.whole) {
			const std::from_chars_result read = std::from_chars(written.data(), written.data() + written.size(), r_token.integer);
			if (read.ec == std::errc::result_out_of_range) {
				r_token.integer = minus ? INT64_MIN : INT64_MAX;
			}
		} else {
			r_token.real = syntax::float_value(written.substr(minus)) * (minus ? -1 : 1);
		}
	}

	std::string_view text_;
	size_t at_ = 0;
};

class TextReader {
public:
	TextReader(SceneKey p_key, const base::SourceText &p_text) :
			tokens_(p_text.text()), model_(std::make_shared<SceneModel>()) {
		model_->key = std::move(p_key);
		model_->content = p_text.fingerprint();
		model_->origin = Origin::Text;
	}

	std::shared_ptr<const SceneModel> read() {
		Header header;
		if (!read_header(header)) {
			fail("a header such as `[gd_scene format=3]`");
			return std::move(model_);
		}
		if (header.name == "gd_scene") {
			model_->kind = ModelKind::Scene;
			model_->type = string("PackedScene");
		} else if (header.name == "gd_resource") {
			model_->kind = ModelKind::Resource;
			model_->type = text_of(header, "type");
			model_->script_class = text_of(header, "script_class");
		} else {
			fail("`gd_scene` or `gd_resource`");
			return std::move(model_);
		}
		while (!failed_ && tokens_.peek() == '[') {
			section();
		}
		if (!failed_ && tokens_.peek()) {
			fail("a header such as `[node name=\"Main\" type=\"Node\"]`");
		}
		return std::move(model_);
	}

private:
	struct Field {
		std::string name;
		uint32_t value;
	};
	struct Header {
		std::string name;
		std::vector<Field> fields;
		Span span;
	};

	uint32_t string(std::string_view p_text) {
		const auto [found, is_new] = numbers_.try_emplace(std::string(p_text), uint32_t(model_->strings.size()));
		if (is_new) {
			model_->strings.emplace_back(p_text);
		}
		return found->second;
	}

	// The engine takes nothing of a file with a mistake.
	bool fail(const std::string &p_wanted) {
		if (!failed_) {
			const uint32_t at = tokens_.at();
			model_->diagnostics.push_back({ base::Severity::Error, { model_->key.path, model_->content, { at, at } }, "The engine cannot read the file from here on. It expects " + p_wanted + ".", "", "", {} });
			failed_ = true;
		}
		return false;
	}

	uint32_t add(Value p_value, const std::vector<uint32_t> &p_children = {}) {
		p_value.first_child = uint32_t(model_->children.size());
		p_value.child_count = uint32_t(p_children.size());
		model_->children.insert(model_->children.end(), p_children.begin(), p_children.end());
		model_->values.push_back(p_value);
		return uint32_t(model_->values.size() - 1);
	}

	bool expect(char p_sign) {
		return tokens_.next().is(p_sign) || fail(std::string("`") + p_sign + "`");
	}

	/* Values */

	uint32_t value(int p_depth = 0) {
		const Token first = tokens_.next();
		Value made;
		made.span = first.span;
		switch (first.kind) {
			case TokenKind::Number:
				made.kind = first.whole ? ValueKind::Int : ValueKind::Float;
				made.integer = first.integer;
				made.real = first.real;
				return add(made);
			case TokenKind::Text:
			case TokenKind::TextName:
				made.kind = first.kind == TokenKind::Text ? ValueKind::String : ValueKind::StringName;
				made.text = string(first.text);
				return add(made);
			case TokenKind::Color:
				made.kind = ValueKind::Construct;
				made.text = string("Color");
				return add(made);
			case TokenKind::Name:
				return named(first, p_depth);
			case TokenKind::Sign:
				if (p_depth < DEEPEST && first.sign == '[') {
					return array(made, {}, p_depth);
				}
				if (p_depth < DEEPEST && first.sign == '{') {
					return dictionary(made, {}, p_depth);
				}
				break;
			case TokenKind::End:
			case TokenKind::Error:
				break;
		}
		tokens_.back_to(first.span.begin);
		fail("a value");
		return add({});
	}

	// After the opening bracket.
	uint32_t array(Value p_made, std::vector<uint32_t> p_types, int p_depth) {
		p_made.kind = ValueKind::Array;
		p_made.types = uint32_t(p_types.size());
		while (!failed_ && tokens_.peek() != ']') {
			p_types.push_back(value(p_depth + 1));
			if (tokens_.peek() != ']') {
				expect(',');
			}
		}
		p_made.span.end = failed_ ? tokens_.at() : tokens_.next().span.end;
		return add(p_made, p_types);
	}

	uint32_t dictionary(Value p_made, std::vector<uint32_t> p_types, int p_depth) {
		p_made.kind = ValueKind::Dictionary;
		p_made.types = uint32_t(p_types.size());
		while (!failed_ && tokens_.peek() != '}') {
			p_types.push_back(value(p_depth + 1));
			expect(':');
			p_types.push_back(value(p_depth + 1));
			if (tokens_.peek() != '}') {
				expect(',');
			}
		}
		p_made.span.end = failed_ ? tokens_.at() : tokens_.next().span.end;
		return add(p_made, p_types);
	}

	// The type in `Array[…]`: a name, or a script. `Resource` alone is the class.
	uint32_t type() {
		const Token name = tokens_.next();
		if (name.kind != TokenKind::Name) {
			fail("a type");
			return add({});
		}
		if (tokens_.peek() == '(') {
			return named(name, 0);
		}
		Value made;
		made.kind = ValueKind::Type;
		made.text = string(name.text);
		made.span = name.span;
		return add(made);
	}

	uint32_t named(const Token &p_name, int p_depth) {
		std::string_view name = p_name.text;
		if (const auto old = OLD_NAMES.find(name); old != OLD_NAMES.end()) {
			name = old->second;
		}
		Value made;
		made.span = p_name.span;
		if (name == "true" || name == "false") {
			made.kind = ValueKind::Bool;
			made.integer = name == "true";
			return add(made);
		}
		if (name == "null" || name == "nil") {
			return add(made);
		}
		if (name == "inf" || name == "-inf" || name == "inf_neg" || name == "nan") {
			made.kind = ValueKind::Float;
			made.real = name == "nan" ? std::numeric_limits<double>::quiet_NaN() : (name == "inf" ? 1 : -1) * std::numeric_limits<double>::infinity();
			return add(made);
		}
		const bool is_array = name == "Array";
		if (is_array || name == "Dictionary") {
			return typed(made, is_array, p_depth);
		}
		if (name == "NodePath" || name == "Resource" || name == "ExtResource" || name == "SubResource") {
			return reference(made, name);
		}
		if (name == "Object") {
			return object(made, p_depth);
		}
		if (std::find(std::begin(CONSTRUCTORS), std::end(CONSTRUCTORS), name) != std::end(CONSTRUCTORS)) {
			made.kind = ValueKind::Construct;
			made.text = string(name);
			if (expect('(') && !tokens_.close()) {
				fail("`)`");
			}
			made.span.end = tokens_.at();
			return add(made);
		}
		tokens_.back_to(p_name.span.begin);
		fail("a value");
		return add(made);
	}

	uint32_t typed(Value p_made, bool p_is_array, int p_depth) {
		std::vector<uint32_t> types;
		expect('[');
		types.push_back(type());
		if (!p_is_array) {
			expect(',');
			types.push_back(type());
		}
		expect(']');
		expect('(');
		expect(p_is_array ? '[' : '{');
		if (failed_ || p_depth >= DEEPEST) {
			fail("a value");
			return add({});
		}
		const uint32_t made = p_is_array ? array(p_made, std::move(types), p_depth) : dictionary(p_made, std::move(types), p_depth);
		expect(')');
		return made;
	}

	// The first text or number between the brackets. `Resource("uid://…", "res://…")` has two.
	uint32_t reference(Value p_made, std::string_view p_name) {
		p_made.kind = p_name == "NodePath" ? ValueKind::NodePath : (p_name == "Resource" ? ValueKind::File : (p_name == "ExtResource" ? ValueKind::ExtResource : ValueKind::SubResource));
		expect('(');
		const Token of = tokens_.next();
		if (of.kind != TokenKind::Text && !(of.kind == TokenKind::Number && p_made.kind != ValueKind::NodePath && p_made.kind != ValueKind::File)) {
			fail("a text");
			return add({});
		}
		p_made.text = string(of.kind == TokenKind::Text ? of.text : std::to_string(of.integer));
		p_made.span = of.span;
		if (p_made.kind == ValueKind::File && tokens_.peek() == ',') {
			tokens_.next();
			const Token other = tokens_.next();
			// The uid counts where it is known, so the path is what remains.
			if (other.kind == TokenKind::Text && other.text.rfind("uid://", 0) != 0) {
				p_made.text = string(other.text);
			}
		}
		expect(')');
		return add(p_made);
	}

	uint32_t object(Value p_made, int p_depth) {
		p_made.kind = ValueKind::Object;
		std::vector<uint32_t> properties;
		expect('(');
		const Token cls = tokens_.next();
		if (cls.kind != TokenKind::Name || p_depth >= DEEPEST) {
			fail("a class");
			return add({});
		}
		p_made.text = string(cls.text);
		expect(',');
		while (!failed_ && tokens_.peek() != ')') {
			const Token name = tokens_.next();
			if (name.kind != TokenKind::Text) {
				fail("the name of a property");
				break;
			}
			expect(':');
			Value property;
			property.kind = ValueKind::Property;
			property.text = string(name.text);
			property.span = name.span;
			properties.push_back(add(property, { value(p_depth + 1) }));
			if (tokens_.peek() != ')') {
				expect(',');
			}
		}
		p_made.span.end = failed_ ? tokens_.at() : tokens_.next().span.end;
		return add(p_made, properties);
	}

	/* Headers */

	// `[name field=value …]`
	bool read_header(Header &r_header) {
		if (tokens_.peek() != '[') {
			return false;
		}
		r_header.span.begin = tokens_.next().span.begin;
		const Token name = tokens_.next();
		if (name.kind != TokenKind::Name) {
			return false;
		}
		r_header.name = name.text;
		while (!failed_ && tokens_.peek() != ']') {
			const Token field = tokens_.next();
			if (field.kind != TokenKind::Name) {
				return fail("the name of a field, or `]`");
			}
			expect('=');
			// Of packed arrays only a header needs what is in them.
			const uint32_t at = tokens_.at();
			const uint32_t found = value();
			r_header.fields.push_back({ field.text, found });
			if (field.text == "node_paths") {
				texts_in(at, node_paths_);
			} else if (field.text == "parent_id_path" || field.text == "owner_uid_path" || field.text == "from_uid_path" || field.text == "to_uid_path") {
				std::vector<int32_t> &ids = id_paths_[field.text];
				ids.clear(); // The last one of a name counts.
				numbers_in(at, ids);
			}
		}
		r_header.span.end = failed_ ? tokens_.at() : tokens_.next().span.end;
		return !failed_;
	}

	template <typename F>
	void each_in(uint32_t p_at, F &&p_take) {
		const uint32_t end = tokens_.at();
		tokens_.back_to(p_at);
		while (tokens_.at() < end) {
			p_take(tokens_.next());
		}
	}
	void texts_in(uint32_t p_at, std::vector<std::string> &r_found) {
		each_in(p_at, [&](const Token &p_token) {
			if (p_token.kind == TokenKind::Text) {
				r_found.push_back(p_token.text);
			}
		});
	}
	void numbers_in(uint32_t p_at, std::vector<int32_t> &r_found) {
		each_in(p_at, [&](const Token &p_token) {
			if (p_token.kind == TokenKind::Number) {
				r_found.push_back(int32_t(p_token.integer));
			}
		});
	}

	const Value *field(const Header &p_header, std::string_view p_name) const {
		// The last one of a name counts.
		for (size_t i = p_header.fields.size(); i-- > 0;) {
			if (p_header.fields[i].name == p_name) {
				return &model_->values[p_header.fields[i].value];
			}
		}
		return nullptr;
	}
	uint32_t text_of(const Header &p_header, std::string_view p_name) {
		const Value *found = field(p_header, p_name);
		if (!found) {
			return NONE;
		}
		return found->kind == ValueKind::Int ? string(std::to_string(found->integer)) : found->text;
	}
	int32_t number_of(const Header &p_header, std::string_view p_name, int32_t p_default) const {
		const Value *found = field(p_header, p_name);
		if (!found || found->text == NONE) {
			return found ? int32_t(found->integer) : p_default;
		}
		// `index="0"`
		int32_t value = p_default;
		const std::string &text = model_->string(found->text);
		std::from_chars(text.data(), text.data() + text.size(), value);
		return value;
	}
	bool need(const Header &p_header, std::initializer_list<const char *> p_fields) {
		for (const char *name : p_fields) {
			if (!field(p_header, name)) {
				tokens_.back_to(p_header.span.begin);
				return fail(std::string("the field `") + name + "` in this header");
			}
		}
		return true;
	}

	void section() {
		Header header;
		node_paths_.clear();
		id_paths_.clear();
		if (!read_header(header)) {
			fail("the name of a section");
			return;
		}
		if (header.name == "ext_resource" && need(header, { "path", "type", "id" })) {
			model_->ext_resources.push_back({ text_of(header, "id"), text_of(header, "type"), text_of(header, "path"), text_of(header, "uid"), header.span });
		} else if (header.name == "sub_resource" && need(header, { "type", "id" })) {
			SubResource made;
			made.id = text_of(header, "id");
			made.type = text_of(header, "type");
			made.span = header.span;
			made.first_property = uint32_t(model_->properties.size());
			made.property_count = properties([](uint32_t, uint32_t) { return false; });
			model_->sub_resources.push_back(made);
		} else if (header.name == "resource" && model_->kind == ModelKind::Resource) {
			model_->own_span = header.span;
			model_->first_own_property = uint32_t(model_->properties.size());
			model_->own_property_count = properties([](uint32_t, uint32_t) { return false; });
		} else if (header.name == "node" && model_->kind == ModelKind::Scene && need(header, { "name" })) {
			node(header);
		} else if (header.name == "connection" && need(header, { "from", "to", "signal", "method" })) {
			connection(header);
		} else if (header.name == "editable" && need(header, { "path" })) {
			model_->editable_children.push_back(text_of(header, "path"));
		} else {
			tokens_.back_to(header.span.begin);
			fail("another section than `" + header.name + "`");
		}
	}

	// The `key = value` after a header. `p_take` says whether it has taken one for itself.
	template <typename F>
	uint32_t properties(F &&p_take) {
		uint32_t count = 0;
		Span span;
		bool wrong = false;
		while (!failed_) {
			const std::optional<std::string> key = tokens_.key(span, wrong);
			if (!key) {
				break;
			}
			const uint32_t name = string(*key);
			const uint32_t found = value();
			if (!p_take(name, found)) {
				model_->properties.push_back({ name, found, span, std::find(node_paths_.begin(), node_paths_.end(), *key) != node_paths_.end() });
				count++;
			}
		}
		if (wrong) {
			fail("`=`");
		}
		return count;
	}

	void node(const Header &p_header) {
		Node made;
		made.name = text_of(p_header, "name");
		made.parent_path = text_of(p_header, "parent");
		made.unique_id = number_of(p_header, "unique_id", 0);
		made.parent_id_path = id_paths_["parent_id_path"];
		made.type = text_of(p_header, "type");
		if (const Value *instance = field(p_header, "instance"); instance && instance->kind == ValueKind::ExtResource) {
			made.instance = instance->text;
		} else if (instance) {
			// The engine writes nothing else.
			tokens_.back_to(p_header.span.begin);
			fail("the scene of the instance as an ExtResource");
			return;
		}
		made.instance_placeholder = text_of(p_header, "instance_placeholder");
		made.owner_path = text_of(p_header, "owner");
		made.owner_id_path = id_paths_["owner_uid_path"];
		made.index = number_of(p_header, "index", -1);
		made.span = p_header.span;
		made.name_span = field(p_header, "name")->span;
		if (const Value *groups = field(p_header, "groups")) {
			for (uint32_t i = 0; i < groups->child_count; i++) {
				made.groups.push_back(model_->values[model_->children[groups->first_child + i]].text);
			}
		}
		const uint32_t script = string("script");
		made.first_property = uint32_t(model_->properties.size());
		made.property_count = properties([&](uint32_t p_name, uint32_t p_value) {
			if (p_name != script) {
				return false;
			}
			made.script = p_value;
			made.script_setting = model_->values[p_value].kind == ValueKind::Nil ? ScriptSetting::Cleared : ScriptSetting::Set;
			return true;
		});
		model_->nodes.push_back(std::move(made));
	}

	void connection(const Header &p_header) {
		Connection made;
		made.signal = text_of(p_header, "signal");
		made.from = text_of(p_header, "from");
		made.to = text_of(p_header, "to");
		made.method = text_of(p_header, "method");
		made.from_id_path = id_paths_["from_uid_path"];
		made.to_id_path = id_paths_["to_uid_path"];
		// Object::CONNECT_PERSIST
		made.flags = uint32_t(number_of(p_header, "flags", 2));
		made.unbinds = number_of(p_header, "unbinds", 0);
		if (const Value *binds = field(p_header, "binds")) {
			for (uint32_t i = binds->types; i < binds->child_count; i++) {
				made.binds.push_back(model_->children[binds->first_child + i]);
			}
		}
		made.span = p_header.span;
		made.signal_span = field(p_header, "signal")->span;
		made.method_span = field(p_header, "method")->span;
		model_->connections.push_back(std::move(made));
	}

	Tokens tokens_;
	std::shared_ptr<SceneModel> model_;
	std::unordered_map<std::string, uint32_t> numbers_;
	// Of the header that was read last, the paths of ids by their fields.
	std::vector<std::string> node_paths_;
	std::unordered_map<std::string, std::vector<int32_t>> id_paths_;
	bool failed_ = false;
};

} // namespace

std::shared_ptr<const SceneModel> read_text(SceneKey p_key, const base::SourceText &p_text) {
	return TextReader(std::move(p_key), p_text).read();
}

std::vector<std::string> paths_in(std::string_view p_text) {
	std::vector<std::string> found;
	const auto ends = [](std::string_view p_path, std::string_view p_end) { return p_path.size() > p_end.size() && p_path.substr(p_path.size() - p_end.size()) == p_end; };
	for (size_t at = p_text.find_first_of("\"'"); at != std::string_view::npos; at = p_text.find_first_of("\"'", at)) {
		const char quote = p_text[at++];
		const size_t end = p_text.find_first_of(quote == '"' ? "\"\n" : "'\n", at);
		if (end == std::string_view::npos) {
			break;
		}
		const std::string_view path = p_text.substr(at, end - at);
		if (p_text[end] == quote && (path.substr(0, 6) == "uid://" || ends(path, ".tscn") || ends(path, ".scn") || ends(path, ".tres") || ends(path, ".res"))) {
			found.emplace_back(path);
		}
		at = end + 1;
	}
	return found;
}

} // namespace petrichor::compiler::scene
