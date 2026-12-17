#pragma once

// JSON for the project snapshots of the compiler's rewrite (rewrite plan B0,
// tests/compare/format.md): a writer and a strict reader that use nothing of the
// engine, so that the editor library writes with the code the comparison tool
// and the compiler tests read with. No JSON library is in thirdparty/, and
// engine builds disable exceptions, so failures come back as values.
//
// The format has no fractional numbers: every number is an integer that fits
// int64_t, and a 64-bit hash is written as a "0x…" string. So the reader needs
// no floating-point parsing, which Apple's libc++ lacks before macOS 13.3
// for std::from_chars.
//
// Deleted with the old compiler (B9).

#include <cstdint>
#include <memory>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace petrichor::snapshot_io {

// Builds one document. Strings are UTF-8 and get the escapes RFC 8259
// requires (", \ and U+0000–U+001F) and no others, so equal values give equal
// bytes. Callers write well-formed sequences: a key before each value inside
// an object, and every begin_ closed.
class JsonWriter {
public:
	void begin_object();
	void end_object();
	void begin_array();
	void end_array();
	void key(std::string_view p_key);
	void string(std::string_view p_text);
	void integer(int64_t p_number);
	void boolean(bool p_value);
	void null();
	// The document; the writer is empty afterwards.
	std::string take();

private:
	std::string text_;
	std::vector<bool> first_; // per open container: nothing written in it yet
	bool after_key_ = false;

	// Writes the comma before a value or a key that needs one.
	void value_begins();
};

enum class JsonKind : uint8_t {
	Null,
	Bool,
	Int,
	String,
	Array,
	Object,
};

// parse_json()'s implementation, which fills JsonValue's private members.
// Defined in snapshot_json.cpp in this namespace, not an anonymous one, as
// the friend declaration below names this class.
class JsonParser;

// A parsed value. Object members keep the document's order.
class JsonValue {
public:
	JsonKind kind() const { return kind_; }
	bool is(JsonKind p_kind) const { return kind_ == p_kind; }
	// Each gives its kind's default for a value of another kind; decoders
	// check the kind first (JsonFields does).
	bool boolean() const { return bool_; }
	int64_t integer() const { return integer_; }
	const std::string &string() const { return string_; }
	const std::vector<JsonValue> &array() const { return array_; }
	const std::vector<std::pair<std::string, JsonValue>> &object() const { return object_; }
	// Null when this is not an object or has no member `p_key`.
	const JsonValue *find(std::string_view p_key) const;

private:
	friend class JsonParser;
	JsonKind kind_ = JsonKind::Null;
	bool bool_ = false;
	int64_t integer_ = 0;
	std::string string_;
	std::vector<JsonValue> array_;
	std::vector<std::pair<std::string, JsonValue>> object_;
};

// Parses a whole document. False, with "line:column: message" in `r_error`,
// on malformed JSON, a number with a fraction or an exponent or outside
// int64_t, invalid UTF-8, a \u escape that is a lone surrogate, a key that
// an object repeats, text after the value, or containers nested deeper than
// 256 (the parser keeps its own stack; the limit only bounds bad input).
bool parse_json(std::string_view p_text, JsonValue &r_value, std::string &r_error);

// What decoding found wrong, each with where: a path such as
// "scenes/3.json: nodes[0].type".
struct JsonErrors {
	std::vector<std::string> messages;

	bool empty() const { return messages.empty(); }
	void add(std::string p_where, std::string_view p_message);
};

// Reads the members of one object, each at most once. A decoder asks for
// every member it knows, required or optional; a member of the wrong kind or
// a missing required one is an error at once, and finish() reports each
// member that was never asked for, which is a field the writer has and this
// reader does not know (the two sides drifted).
class JsonFields {
public:
	// `p_value` must outlive this. Not an object: an error, and every getter
	// then fails.
	JsonFields(const JsonValue &p_value, std::string p_where, JsonErrors &r_errors);
	// A temporary would die before the getters read it.
	JsonFields(const JsonValue &&, std::string, JsonErrors &) = delete;
	JsonFields(const JsonFields &) = delete;
	JsonFields &operator=(const JsonFields &) = delete;

	// Required members; false, with an error, when missing or of another
	// kind, or for an integer outside the target's range.
	bool required(std::string_view p_key, std::string &r_value);
	bool required(std::string_view p_key, int64_t &r_value);
	bool required(std::string_view p_key, int32_t &r_value);
	bool required(std::string_view p_key, uint32_t &r_value);
	bool required(std::string_view p_key, bool &r_value);
	const JsonValue *required(std::string_view p_key, JsonKind p_kind);
	// Optional members: `r_value` keeps what it holds when the member is
	// absent; false, with an error, only when present with another kind.
	bool optional(std::string_view p_key, std::string &r_value);
	bool optional(std::string_view p_key, int64_t &r_value);
	bool optional(std::string_view p_key, int32_t &r_value);
	bool optional(std::string_view p_key, uint32_t &r_value);
	bool optional(std::string_view p_key, bool &r_value);
	// Null when absent; an error, and null, when of another kind. A member
	// written as null reads as absent here.
	const JsonValue *optional(std::string_view p_key, JsonKind p_kind);

	// The path of a member, for errors about its contents.
	std::string where(std::string_view p_key) const;
	JsonErrors &errors() { return errors_; }
	// Reports the members never asked for. Call once, after the last getter.
	void finish();

private:
	const JsonValue &value_;
	std::string where_;
	JsonErrors &errors_;
	std::vector<bool> taken_;

	enum class Found {
		Absent,
		Present,
		Failed, // reported, or this is not an object
	};
	// Marks member `p_key` taken; `r_member` is set when it is present with
	// kind `p_kind`.
	Found take(std::string_view p_key, JsonKind p_kind, bool p_required, bool p_null_is_absent, const JsonValue *&r_member);
	Found integer(std::string_view p_key, bool p_required, int64_t p_min, int64_t p_max, int64_t &r_value);
};

// Reads or writes a whole file by a UTF-8 path (std::filesystem::u8path, so
// that a path outside the system's code page works on Windows). write_file
// writes "<path>.tmp" and renames it over `p_path`, so a reader sees the
// whole file or none; it creates missing parent directories.
std::optional<std::string> read_file(const std::string &p_path);
bool write_file(const std::string &p_path, std::string_view p_bytes, std::string &r_error);

} // namespace petrichor::snapshot_io
