#include "adapter/editor/snapshot_json.h"

#include <charconv>
#include <filesystem>
#include <fstream>
#include <limits>
#include <set>
#include <system_error>

namespace petrichor::snapshot_io {

namespace {

constexpr size_t MAX_DEPTH = 256;

const char *kind_text(JsonKind p_kind) {
	switch (p_kind) {
		case JsonKind::Null:
			return "null";
		case JsonKind::Bool:
			return "a boolean";
		case JsonKind::Int:
			return "an integer";
		case JsonKind::String:
			return "a string";
		case JsonKind::Array:
			return "an array";
		case JsonKind::Object:
			return "an object";
	}
	return "";
}

void append_escaped(std::string &r_text, std::string_view p_string) {
	static const char HEX[] = "0123456789abcdef";
	r_text += '"';
	for (const char c : p_string) {
		switch (c) {
			case '"':
				r_text += "\\\"";
				break;
			case '\\':
				r_text += "\\\\";
				break;
			case '\b':
				r_text += "\\b";
				break;
			case '\f':
				r_text += "\\f";
				break;
			case '\n':
				r_text += "\\n";
				break;
			case '\r':
				r_text += "\\r";
				break;
			case '\t':
				r_text += "\\t";
				break;
			default:
				if (static_cast<unsigned char>(c) < 0x20) {
					r_text += "\\u00";
					r_text += HEX[static_cast<unsigned char>(c) >> 4];
					r_text += HEX[c & 0xF];
				} else {
					r_text += c;
				}
		}
	}
	r_text += '"';
}

void append_utf8(std::string &r_text, uint32_t p_code) {
	if (p_code < 0x80) {
		r_text += char(p_code);
	} else if (p_code < 0x800) {
		r_text += char(0xC0 | (p_code >> 6));
		r_text += char(0x80 | (p_code & 0x3F));
	} else if (p_code < 0x10000) {
		r_text += char(0xE0 | (p_code >> 12));
		r_text += char(0x80 | ((p_code >> 6) & 0x3F));
		r_text += char(0x80 | (p_code & 0x3F));
	} else {
		r_text += char(0xF0 | (p_code >> 18));
		r_text += char(0x80 | ((p_code >> 12) & 0x3F));
		r_text += char(0x80 | ((p_code >> 6) & 0x3F));
		r_text += char(0x80 | (p_code & 0x3F));
	}
}

// The length of the well-formed UTF-8 sequence at `p_at` that is not ASCII
// (Unicode 15, table 3-7: no overlong forms, surrogates or code points past
// U+10FFFF); 0 when there is none.
size_t utf8_length(std::string_view p_text, size_t p_at) {
	const unsigned char lead = p_text[p_at];
	size_t length = 0;
	unsigned char low = 0x80;
	unsigned char high = 0xBF;
	if (lead >= 0xC2 && lead <= 0xDF) {
		length = 2;
	} else if (lead >= 0xE0 && lead <= 0xEF) {
		length = 3;
		low = lead == 0xE0 ? 0xA0 : 0x80;
		high = lead == 0xED ? 0x9F : 0xBF;
	} else if (lead >= 0xF0 && lead <= 0xF4) {
		length = 4;
		low = lead == 0xF0 ? 0x90 : 0x80;
		high = lead == 0xF4 ? 0x8F : 0xBF;
	} else {
		return 0;
	}
	if (p_text.size() - p_at < length) {
		return 0;
	}
	for (size_t i = 1; i < length; i++) {
		const unsigned char c = p_text[p_at + i];
		if (c < (i == 1 ? low : 0x80) || c > (i == 1 ? high : 0xBF)) {
			return 0;
		}
	}
	return length;
}

bool is_digit(char p_char) {
	return p_char >= '0' && p_char <= '9';
}

} // namespace

void JsonWriter::value_begins() {
	if (after_key_) {
		after_key_ = false;
		return;
	}
	if (!first_.empty()) {
		if (!first_.back()) {
			text_ += ',';
		}
		first_.back() = false;
	}
}

void JsonWriter::begin_object() {
	value_begins();
	text_ += '{';
	first_.push_back(true);
}

void JsonWriter::end_object() {
	text_ += '}';
	first_.pop_back();
}

void JsonWriter::begin_array() {
	value_begins();
	text_ += '[';
	first_.push_back(true);
}

void JsonWriter::end_array() {
	text_ += ']';
	first_.pop_back();
}

void JsonWriter::key(std::string_view p_key) {
	value_begins();
	append_escaped(text_, p_key);
	text_ += ':';
	after_key_ = true;
}

void JsonWriter::string(std::string_view p_text) {
	value_begins();
	append_escaped(text_, p_text);
}

void JsonWriter::integer(int64_t p_number) {
	value_begins();
	char digits[24];
	const std::to_chars_result written = std::to_chars(digits, digits + sizeof(digits), p_number);
	text_.append(digits, written.ptr);
}

void JsonWriter::boolean(bool p_value) {
	value_begins();
	text_ += p_value ? "true" : "false";
}

void JsonWriter::null() {
	value_begins();
	text_ += "null";
}

std::string JsonWriter::take() {
	std::string text = std::move(text_);
	text_.clear();
	first_.clear();
	after_key_ = false;
	return text;
}

const JsonValue *JsonValue::find(std::string_view p_key) const {
	if (kind_ != JsonKind::Object) {
		return nullptr;
	}
	for (const auto &member : object_) {
		if (member.first == p_key) {
			return &member.second;
		}
	}
	return nullptr;
}

// Keeps the open containers on a stack of its own rather than recursing, so
// that the depth of bad input costs no native stack.
class JsonParser {
public:
	explicit JsonParser(std::string_view p_text) :
			text_(p_text) {}

	// False, with error(), on any input parse_json() refuses.
	bool parse(JsonValue &r_value);
	const std::string &error() const { return error_; }

private:
	struct Open {
		JsonValue value;
		std::string key; // the member whose value comes next
		std::set<std::string> keys;
	};

	std::string_view text_;
	size_t at_ = 0;
	std::string error_;

	bool fail(size_t p_at, const std::string &p_message);
	bool more() const { return at_ < text_.size(); }
	void skip_space();
	bool scalar(JsonValue &r_value);
	bool string(std::string &r_text);
	bool escape(std::string &r_text);
	bool hex4(uint32_t &r_code);
	bool number(JsonValue &r_value);
	bool word(std::string_view p_word);
	bool member_name(Open &r_open);
};

bool JsonParser::fail(size_t p_at, const std::string &p_message) {
	size_t line = 1;
	size_t line_start = 0;
	for (size_t i = 0; i < p_at; i++) {
		if (text_[i] == '\n') {
			line++;
			line_start = i + 1;
		}
	}
	size_t column = 1;
	for (size_t i = line_start; i < p_at; i++) {
		column += (static_cast<unsigned char>(text_[i]) & 0xC0) != 0x80 ? 1 : 0;
	}
	error_ = std::to_string(line) + ":" + std::to_string(column) + ": " + p_message;
	return false;
}

void JsonParser::skip_space() {
	while (more() && (text_[at_] == ' ' || text_[at_] == '\t' || text_[at_] == '\n' || text_[at_] == '\r')) {
		at_++;
	}
}

bool JsonParser::parse(JsonValue &r_value) {
	std::vector<Open> open;
	JsonValue value;
	for (;;) {
		skip_space();
		if (!more()) {
			return fail(at_, "the text ends where a value belongs");
		}
		const char first = text_[at_];
		if (first == '{' || first == '[') {
			if (open.size() == MAX_DEPTH) {
				return fail(at_, "arrays and objects nest deeper than 256");
			}
			at_++;
			open.emplace_back();
			open.back().value.kind_ = first == '{' ? JsonKind::Object : JsonKind::Array;
			skip_space();
			if (!more() || text_[at_] != (first == '{' ? '}' : ']')) {
				if (first == '{' && !member_name(open.back())) {
					return false;
				}
				continue;
			}
			at_++;
			value = std::move(open.back().value);
			open.pop_back();
		} else if (!scalar(value)) {
			return false;
		}
		// A value is whole: it goes into the container it is in, which may
		// close in turn, or it is the document.
		for (;;) {
			if (open.empty()) {
				skip_space();
				if (more()) {
					return fail(at_, "text follows the value");
				}
				r_value = std::move(value);
				return true;
			}
			Open &top = open.back();
			const bool is_array = top.value.kind_ == JsonKind::Array;
			if (is_array) {
				top.value.array_.push_back(std::move(value));
			} else {
				top.value.object_.emplace_back(std::move(top.key), std::move(value));
			}
			skip_space();
			if (more() && text_[at_] == ',') {
				at_++;
				if (!is_array && !member_name(top)) {
					return false;
				}
				break;
			}
			if (!more() || text_[at_] != (is_array ? ']' : '}')) {
				return fail(at_, is_array ? "expected , or ] after an element" : "expected , or } after a member");
			}
			at_++;
			value = std::move(top.value);
			open.pop_back();
		}
	}
}

bool JsonParser::member_name(Open &r_open) {
	skip_space();
	const size_t start = at_;
	if (!more() || text_[at_] != '"') {
		return fail(at_, "expected a member's name in quotes");
	}
	std::string name;
	if (!string(name)) {
		return false;
	}
	if (!r_open.keys.insert(name).second) {
		return fail(start, "the object has a member \"" + name + "\" already");
	}
	skip_space();
	if (!more() || text_[at_] != ':') {
		return fail(at_, "expected : after a member's name");
	}
	at_++;
	r_open.key = std::move(name);
	return true;
}

bool JsonParser::scalar(JsonValue &r_value) {
	r_value = JsonValue();
	const char first = text_[at_];
	if (first == '"') {
		r_value.kind_ = JsonKind::String;
		return string(r_value.string_);
	}
	if (first == '-' || is_digit(first)) {
		return number(r_value);
	}
	if (first == 't' || first == 'f') {
		r_value.kind_ = JsonKind::Bool;
		r_value.bool_ = first == 't';
		return word(first == 't' ? "true" : "false");
	}
	if (first == 'n') {
		return word("null");
	}
	return fail(at_, "unexpected character where a value belongs");
}

bool JsonParser::word(std::string_view p_word) {
	if (text_.substr(at_, p_word.size()) != p_word) {
		return fail(at_, "unexpected character where a value belongs");
	}
	at_ += p_word.size();
	return true;
}

bool JsonParser::number(JsonValue &r_value) {
	const size_t start = at_;
	if (text_[at_] == '-') {
		at_++;
	}
	if (!more() || !is_digit(text_[at_])) {
		return fail(start, "a minus sign without digits");
	}
	if (text_[at_] == '0' && at_ + 1 < text_.size() && is_digit(text_[at_ + 1])) {
		return fail(start, "a number with a leading zero");
	}
	while (more() && is_digit(text_[at_])) {
		at_++;
	}
	if (more() && (text_[at_] == '.' || text_[at_] == 'e' || text_[at_] == 'E')) {
		return fail(start, "a number with a fraction or an exponent, where the format has integers only");
	}
	const char *end = text_.data() + at_;
	const std::from_chars_result read = std::from_chars(text_.data() + start, end, r_value.integer_);
	if (read.ec != std::errc() || read.ptr != end) {
		return fail(start, "a number outside the range of a 64-bit integer");
	}
	r_value.kind_ = JsonKind::Int;
	return true;
}

bool JsonParser::string(std::string &r_text) {
	const size_t start = at_;
	at_++;
	for (;;) {
		if (!more()) {
			return fail(start, "a string without its closing quote");
		}
		const unsigned char c = text_[at_];
		if (c == '"') {
			at_++;
			return true;
		}
		if (c == '\\') {
			if (!escape(r_text)) {
				return false;
			}
		} else if (c < 0x20) {
			return fail(at_, "a control character in a string, which must be escaped");
		} else if (c < 0x80) {
			r_text += char(c);
			at_++;
		} else {
			const size_t length = utf8_length(text_, at_);
			if (length == 0) {
				return fail(at_, "a byte that is not part of well-formed UTF-8");
			}
			r_text.append(text_.substr(at_, length));
			at_ += length;
		}
	}
}

bool JsonParser::escape(std::string &r_text) {
	const size_t start = at_;
	at_++;
	if (!more()) {
		return fail(start, "a backslash at the end of the text");
	}
	const char c = text_[at_++];
	switch (c) {
		case '"':
		case '\\':
		case '/':
			r_text += c;
			return true;
		case 'b':
			r_text += '\b';
			return true;
		case 'f':
			r_text += '\f';
			return true;
		case 'n':
			r_text += '\n';
			return true;
		case 'r':
			r_text += '\r';
			return true;
		case 't':
			r_text += '\t';
			return true;
		case 'u':
			break;
		default:
			return fail(start, "an escape JSON does not have");
	}
	uint32_t code = 0;
	if (!hex4(code)) {
		return fail(start, "a \\u escape without four hexadecimal digits");
	}
	if (code >= 0xDC00 && code <= 0xDFFF) {
		return fail(start, "a \\u escape of a low surrogate without a high one before it");
	}
	if (code >= 0xD800 && code <= 0xDBFF) {
		uint32_t low = 0;
		if (text_.substr(at_, 2) == "\\u") {
			at_ += 2;
			if (!hex4(low)) {
				return fail(at_ - 2, "a \\u escape without four hexadecimal digits");
			}
		}
		if (low < 0xDC00 || low > 0xDFFF) {
			return fail(start, "a \\u escape of a high surrogate without a low one after it");
		}
		code = 0x10000 + ((code - 0xD800) << 10) + (low - 0xDC00);
	}
	append_utf8(r_text, code);
	return true;
}

bool JsonParser::hex4(uint32_t &r_code) {
	if (text_.size() - at_ < 4) {
		return false;
	}
	r_code = 0;
	for (size_t i = 0; i < 4; i++) {
		const char c = text_[at_ + i];
		uint32_t digit = 0;
		if (is_digit(c)) {
			digit = uint32_t(c - '0');
		} else if (c >= 'a' && c <= 'f') {
			digit = uint32_t(c - 'a' + 10);
		} else if (c >= 'A' && c <= 'F') {
			digit = uint32_t(c - 'A' + 10);
		} else {
			return false;
		}
		r_code = r_code * 16 + digit;
	}
	at_ += 4;
	return true;
}

bool parse_json(std::string_view p_text, JsonValue &r_value, std::string &r_error) {
	JsonParser parser(p_text);
	if (!parser.parse(r_value)) {
		r_error = parser.error();
		return false;
	}
	return true;
}

void JsonErrors::add(std::string p_where, std::string_view p_message) {
	if (!p_where.empty()) {
		p_where += ": ";
	}
	p_where += p_message;
	messages.push_back(std::move(p_where));
}

JsonFields::JsonFields(const JsonValue &p_value, std::string p_where, JsonErrors &r_errors) :
		value_(p_value), where_(std::move(p_where)), errors_(r_errors), taken_(p_value.object().size(), false) {
	if (!p_value.is(JsonKind::Object)) {
		errors_.add(where_, std::string("is ") + kind_text(p_value.kind()) + ", not an object");
	}
}

JsonFields::Found JsonFields::take(std::string_view p_key, JsonKind p_kind, bool p_required, bool p_null_is_absent, const JsonValue *&r_member) {
	r_member = nullptr;
	if (!value_.is(JsonKind::Object)) {
		return Found::Failed;
	}
	const auto &members = value_.object();
	for (size_t i = 0; i < members.size(); i++) {
		if (members[i].first != p_key) {
			continue;
		}
		taken_[i] = true;
		const JsonValue &member = members[i].second;
		if (p_null_is_absent && member.is(JsonKind::Null)) {
			return Found::Absent;
		}
		if (!member.is(p_kind)) {
			errors_.add(where(p_key), std::string("is ") + kind_text(member.kind()) + ", not " + kind_text(p_kind));
			return Found::Failed;
		}
		r_member = &member;
		return Found::Present;
	}
	if (p_required) {
		errors_.add(where(p_key), "is missing");
		return Found::Failed;
	}
	return Found::Absent;
}

JsonFields::Found JsonFields::integer(std::string_view p_key, bool p_required, int64_t p_min, int64_t p_max, int64_t &r_value) {
	const JsonValue *member = nullptr;
	const Found found = take(p_key, JsonKind::Int, p_required, false, member);
	if (found != Found::Present) {
		return found;
	}
	if (member->integer() < p_min || member->integer() > p_max) {
		errors_.add(where(p_key), "is " + std::to_string(member->integer()) + ", outside " + std::to_string(p_min) + " to " + std::to_string(p_max));
		return Found::Failed;
	}
	r_value = member->integer();
	return Found::Present;
}

bool JsonFields::required(std::string_view p_key, std::string &r_value) {
	const JsonValue *member = nullptr;
	if (take(p_key, JsonKind::String, true, false, member) != Found::Present) {
		return false;
	}
	r_value = member->string();
	return true;
}

bool JsonFields::required(std::string_view p_key, int64_t &r_value) {
	return integer(p_key, true, std::numeric_limits<int64_t>::min(), std::numeric_limits<int64_t>::max(), r_value) == Found::Present;
}

bool JsonFields::required(std::string_view p_key, int32_t &r_value) {
	int64_t value = 0;
	if (integer(p_key, true, std::numeric_limits<int32_t>::min(), std::numeric_limits<int32_t>::max(), value) != Found::Present) {
		return false;
	}
	r_value = int32_t(value);
	return true;
}

bool JsonFields::required(std::string_view p_key, uint32_t &r_value) {
	int64_t value = 0;
	if (integer(p_key, true, 0, std::numeric_limits<uint32_t>::max(), value) != Found::Present) {
		return false;
	}
	r_value = uint32_t(value);
	return true;
}

bool JsonFields::required(std::string_view p_key, bool &r_value) {
	const JsonValue *member = nullptr;
	if (take(p_key, JsonKind::Bool, true, false, member) != Found::Present) {
		return false;
	}
	r_value = member->boolean();
	return true;
}

const JsonValue *JsonFields::required(std::string_view p_key, JsonKind p_kind) {
	const JsonValue *member = nullptr;
	take(p_key, p_kind, true, false, member);
	return member;
}

bool JsonFields::optional(std::string_view p_key, std::string &r_value) {
	const JsonValue *member = nullptr;
	const Found found = take(p_key, JsonKind::String, false, false, member);
	if (found == Found::Present) {
		r_value = member->string();
	}
	return found != Found::Failed;
}

bool JsonFields::optional(std::string_view p_key, int64_t &r_value) {
	return integer(p_key, false, std::numeric_limits<int64_t>::min(), std::numeric_limits<int64_t>::max(), r_value) != Found::Failed;
}

bool JsonFields::optional(std::string_view p_key, int32_t &r_value) {
	int64_t value = r_value;
	const Found found = integer(p_key, false, std::numeric_limits<int32_t>::min(), std::numeric_limits<int32_t>::max(), value);
	r_value = int32_t(value);
	return found != Found::Failed;
}

bool JsonFields::optional(std::string_view p_key, uint32_t &r_value) {
	int64_t value = r_value;
	const Found found = integer(p_key, false, 0, std::numeric_limits<uint32_t>::max(), value);
	r_value = uint32_t(value);
	return found != Found::Failed;
}

bool JsonFields::optional(std::string_view p_key, bool &r_value) {
	const JsonValue *member = nullptr;
	const Found found = take(p_key, JsonKind::Bool, false, false, member);
	if (found == Found::Present) {
		r_value = member->boolean();
	}
	return found != Found::Failed;
}

const JsonValue *JsonFields::optional(std::string_view p_key, JsonKind p_kind) {
	const JsonValue *member = nullptr;
	take(p_key, p_kind, false, true, member);
	return member;
}

std::string JsonFields::where(std::string_view p_key) const {
	if (where_.empty()) {
		return std::string(p_key);
	}
	// The first step below a file's name follows ": ", as "check.json: diagnostics".
	return where_ + (where_.find(": ") == std::string::npos ? ": " : ".") + std::string(p_key);
}

void JsonFields::finish() {
	const auto &members = value_.object();
	for (size_t i = 0; i < members.size(); i++) {
		if (!taken_[i]) {
			errors_.add(where(members[i].first), "is a field this reader does not know");
		}
	}
}

std::optional<std::string> read_file(const std::string &p_path) {
	std::ifstream file(std::filesystem::u8path(p_path), std::ios::binary);
	if (!file) {
		return std::nullopt;
	}
	std::string bytes;
	char buffer[1 << 16];
	while (file.read(buffer, sizeof(buffer)) || file.gcount() > 0) {
		bytes.append(buffer, size_t(file.gcount()));
	}
	if (file.bad()) {
		return std::nullopt;
	}
	return bytes;
}

bool write_file(const std::string &p_path, std::string_view p_bytes, std::string &r_error) {
	const std::filesystem::path path = std::filesystem::u8path(p_path);
	std::filesystem::path temporary = path;
	temporary += ".tmp";
	std::error_code error;
	if (path.has_parent_path()) {
		std::filesystem::create_directories(path.parent_path(), error);
		if (error) {
			r_error = p_path + ": its directory could not be made (system error " + std::to_string(error.value()) + ")";
			return false;
		}
	}
	std::ofstream file(temporary, std::ios::binary | std::ios::trunc);
	file.write(p_bytes.data(), std::streamsize(p_bytes.size()));
	file.close();
	if (!file) {
		std::filesystem::remove(temporary, error);
		r_error = p_path + ".tmp: could not be written";
		return false;
	}
	std::filesystem::rename(temporary, path, error);
	if (error) {
		r_error = p_path + ".tmp: could not be renamed to " + p_path + " (system error " + std::to_string(error.value()) + ")";
		std::filesystem::remove(temporary, error);
		return false;
	}
	return true;
}

} // namespace petrichor::snapshot_io
