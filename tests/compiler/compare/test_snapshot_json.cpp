#include "adapter/editor/snapshot_json.h"
#include "compare/test_support.h"
#include "doctest.h"

#include <cstdint>
#include <filesystem>
#include <limits>
#include <string>
#include <vector>

using namespace petrichor::snapshot_io;

namespace {

void rewrite(JsonWriter &r_writer, const JsonValue &p_value) {
	switch (p_value.kind()) {
		case JsonKind::Null:
			r_writer.null();
			break;
		case JsonKind::Bool:
			r_writer.boolean(p_value.boolean());
			break;
		case JsonKind::Int:
			r_writer.integer(p_value.integer());
			break;
		case JsonKind::String:
			r_writer.string(p_value.string());
			break;
		case JsonKind::Array:
			r_writer.begin_array();
			for (const JsonValue &item : p_value.array()) {
				rewrite(r_writer, item);
			}
			r_writer.end_array();
			break;
		case JsonKind::Object:
			r_writer.begin_object();
			for (const auto &[key, value] : p_value.object()) {
				r_writer.key(key);
				rewrite(r_writer, value);
			}
			r_writer.end_object();
			break;
	}
}

// The error of parsing `p_text`, or "parsed".
std::string error_of(std::string_view p_text) {
	JsonValue value;
	std::string error;
	return parse_json(p_text, value, error) ? "parsed" : error;
}

bool parses(std::string_view p_text) {
	return error_of(p_text) == "parsed";
}

JsonValue parsed(std::string_view p_text) {
	JsonValue value;
	std::string error;
	CHECK_MESSAGE(parse_json(p_text, value, error), error);
	return value;
}

bool starts_with(const std::string &p_text, const std::string &p_start) {
	return p_text.compare(0, p_start.size(), p_start) == 0;
}

// A backslash, "u" and `p_hex`: JSON's escape of a UTF-16 code unit.
std::string escaped(const char *p_hex) {
	return std::string("\\") + "u" + p_hex;
}

} // namespace

TEST_CASE("JSON strings get the escapes RFC 8259 requires and no others, and read back as they were") {
	const std::string text = std::string("q\"b\\s/\b\f\n\r\t") + '\0' + "\x01\x1f\x7f" + "\xc3\xa9\xe4\xb8\xad\xf0\x9f\x98\x80";
	JsonWriter writer;
	writer.string(text);
	const std::string written = writer.take();
	CHECK(written == std::string("\"q\\\"b\\\\s/\\b\\f\\n\\r\\t\\u0000\\u0001\\u001f\x7f") + "\xc3\xa9\xe4\xb8\xad\xf0\x9f\x98\x80\"");
	CHECK(parsed(written).string() == text);
	// Every escape JSON has, \u ones by a surrogate pair too, in either case.
	const std::string escapes = "\"\\\"\\\\\\/\\b\\f\\n\\r\\t" + escaped("00e9") + escaped("4E2D") + escaped("d83d") + escaped("DE00") + "\"";
	CHECK(parsed(escapes).string() == "\"\\/\b\f\n\r\t\xc3\xa9\xe4\xb8\xad\xf0\x9f\x98\x80");
	const std::string unknown_escape = "\"\\x\"";
	CHECK_FALSE(parses(unknown_escape));
	const std::string unescaped_newline = "\"a\nb\"";
	CHECK_FALSE(parses(unescaped_newline));
}

TEST_CASE("JSON integers span int64_t, its least value too, and a number beyond it is refused") {
	for (const int64_t number : { std::numeric_limits<int64_t>::min(), int64_t(-1), int64_t(0), std::numeric_limits<int64_t>::max() }) {
		JsonWriter writer;
		writer.integer(number);
		const std::string written = writer.take();
		const JsonValue value = parsed(written);
		CHECK(value.is(JsonKind::Int));
		CHECK(value.integer() == number);
	}
	CHECK(parsed("-9223372036854775808").integer() == std::numeric_limits<int64_t>::min());
	CHECK_FALSE(parses("9223372036854775808"));
	CHECK_FALSE(parses("-9223372036854775809"));
	CHECK_FALSE(parses("-"));
	CHECK_FALSE(parses("01"));
}

TEST_CASE("A JSON number with a fraction or an exponent is refused, as the format has integers only") {
	for (const char *text : { "1.5", "1e3", "1E3", "-0.0", "2e-1", "[0.5]", "{\"a\":1.0}" }) {
		INFO(text);
		CHECK_FALSE(parses(text));
	}
}

TEST_CASE("A JSON object that repeats a key is refused; two objects with the same key are not") {
	CHECK_FALSE(parses(R"({"a":1,"a":2})"));
	CHECK_FALSE(parses(R"({"x":{"a":1,"b":2,"a":3}})"));
	CHECK(parses(R"({"x":{"a":1},"y":{"a":1}})"));
}

TEST_CASE("Text after a JSON value is refused, white space is not") {
	for (const char *text : { "{} x", "1 2", "[]]", "{}{}", "null,", "" }) {
		INFO(text);
		CHECK_FALSE(parses(text));
	}
	CHECK(parses(" \t\r\n{} \n"));
}

TEST_CASE("A JSON string that is not well-formed UTF-8 is refused") {
	// Truncated, overlong, a surrogate, past U+10FFFF, a byte UTF-8 never has,
	// a continuation byte alone.
	for (const char *text : { "\"\xc3\"", "\"\xc0\x80\"", "\"\xe0\x80\x80\"", "\"\xed\xa0\x80\"", "\"\xf4\x90\x80\x80\"", "\"\xff\"", "\"\x80\"" }) {
		INFO(text);
		CHECK_FALSE(parses(text));
	}
	// The ends of the ranges next to them.
	for (const char *text : { "\"\xc2\x80\"", "\"\xe0\xa0\x80\"", "\"\xed\x9f\xbf\"", "\"\xf4\x8f\xbf\xbf\"" }) {
		INFO(text);
		CHECK(parses(text));
	}
}

TEST_CASE("A \\u escape of a lone surrogate is refused") {
	const std::string quote = "\"";
	// A high or a low one alone; a high one before an escape of another code
	// unit, before a character, before another high one, before a cut escape.
	const std::vector<std::string> lone = {
		quote + escaped("d800") + quote,
		quote + escaped("dc00") + quote,
		quote + escaped("d800") + escaped("0041") + quote,
		quote + escaped("d800") + "x" + quote,
		quote + escaped("dbff") + escaped("dbff") + quote,
		quote + escaped("d800") + escaped("12") + quote,
	};
	for (const std::string &text : lone) {
		INFO(text);
		CHECK_FALSE(parses(text));
	}
	const std::string last = quote + escaped("dbff") + escaped("dfff") + quote;
	CHECK(parsed(last).string() == "\xf4\x8f\xbf\xbf");
}

TEST_CASE("JSON nested 256 deep is read, and deeper is refused without running out of stack") {
	CHECK(parses(std::string(256, '[') + std::string(256, ']')));
	CHECK_FALSE(parses(std::string(257, '[') + std::string(257, ']')));
	std::string objects;
	for (int i = 0; i < 257; i++) {
		objects += "{\"a\":";
	}
	objects += "1" + std::string(257, '}');
	CHECK_FALSE(parses(objects));
	CHECK_FALSE(parses(std::string(1000000, '[')));
}

TEST_CASE("A JSON document read back and written again gives the same bytes") {
	JsonWriter writer;
	writer.begin_object();
	writer.key("null");
	writer.null();
	writer.key("flags");
	writer.begin_array();
	writer.boolean(true);
	writer.boolean(false);
	writer.end_array();
	writer.key("least");
	writer.integer(std::numeric_limits<int64_t>::min());
	writer.key("text \"\xc3\xa9\"\n");
	writer.string("\t\\\x01");
	writer.key("empty");
	writer.begin_array();
	writer.begin_array();
	writer.end_array();
	writer.begin_object();
	writer.end_object();
	writer.begin_array();
	writer.integer(1);
	writer.begin_array();
	writer.integer(2);
	writer.end_array();
	writer.end_array();
	writer.end_array();
	writer.key("nested");
	writer.begin_object();
	writer.key("x");
	writer.begin_object();
	writer.key("y");
	writer.string("z");
	writer.end_object();
	writer.end_object();
	writer.end_object();
	const std::string written = writer.take();
	CHECK(writer.take().empty());
	JsonWriter again;
	rewrite(again, parsed(written));
	CHECK(again.take() == written);
}

TEST_CASE("A JSON error gives its line and column, the column in code points") {
	CHECK(starts_with(error_of("{\n  \"\xc3\xa9\": 1.5}"), "2:8: "));
	CHECK(starts_with(error_of("[1,\n]"), "2:1: "));
}

TEST_CASE("Decoding reports a missing field, a field of another kind and each field never asked for, once each with its path") {
	const JsonValue value = parsed(R"({"name": "a", "count": "3", "big": 4294967296, "unknown": 1, "other": [], "maybe": null})");
	JsonErrors errors;
	JsonFields fields(value, "scenes/3.json: nodes[0]", errors);
	std::string name;
	CHECK(fields.required("name", name));
	CHECK(name == "a");
	std::string type;
	CHECK_FALSE(fields.required("type", type));
	int64_t count = 7;
	CHECK_FALSE(fields.optional("count", count));
	CHECK(count == 7);
	uint32_t big = 0;
	CHECK_FALSE(fields.required("big", big));
	bool flag = true;
	CHECK(fields.optional("flag", flag));
	CHECK(flag);
	CHECK(fields.optional("maybe", JsonKind::Object) == nullptr);
	fields.finish();
	const std::vector<std::string> paths = { "scenes/3.json: nodes[0].type: ", "scenes/3.json: nodes[0].count: ", "scenes/3.json: nodes[0].big: ", "scenes/3.json: nodes[0].unknown: ", "scenes/3.json: nodes[0].other: " };
	CHECK(errors.messages.size() == paths.size());
	for (size_t i = 0; i < paths.size() && i < errors.messages.size(); i++) {
		INFO(errors.messages[i]);
		CHECK(starts_with(errors.messages[i], paths[i]));
	}

	// Below a file's name, and of a value that is no object.
	JsonErrors root_errors;
	const JsonValue empty = parsed("{}");
	JsonFields root(empty, "check.json", root_errors);
	int64_t scripts = 0;
	CHECK_FALSE(root.required("scripts", scripts));
	root.finish();
	CHECK((root_errors.messages.size() == 1 && starts_with(root_errors.messages.front(), "check.json: scripts: ")));
	JsonErrors number_errors;
	const JsonValue number = parsed("3");
	JsonFields not_object(number, "check.json", number_errors);
	CHECK_FALSE(not_object.optional("scripts", scripts));
	CHECK(not_object.required("diagnostics", JsonKind::Array) == nullptr);
	not_object.finish();
	CHECK(number_errors.messages.size() == 1);
}

TEST_CASE("Files are written whole by UTF-8 paths beyond the system's code page, and read back") {
	const std::string dir = petrichor::compare::testing::scratch_dir("utf8-paths");
	// "été/中.json"
	const std::string path = dir + "/\xc3\xa9t\xc3\xa9/\xe4\xb8\xad.json";
	std::string error;
	CHECK_MESSAGE(write_file(path, "{}", error), error);
	CHECK_MESSAGE(write_file(path, "[]", error), error);
	CHECK(read_file(path) == std::optional<std::string>("[]"));
	CHECK_FALSE(std::filesystem::exists(std::filesystem::u8path(path + ".tmp")));
	CHECK_FALSE(read_file(dir + "/missing.json"));
}
