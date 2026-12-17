#pragma once

// What snapshot_format.cpp and snapshot_facts.cpp share to write and read
// the fields of tests/compare/format.md: a field equal to its member's
// default initializer is left out and read back as that default. Private to
// those two files.

#include "adapter/editor/snapshot_json.h"

#include <cstddef>
#include <cstdint>
#include <set>
#include <string>
#include <vector>

namespace petrichor::snapshot_io::util {

inline void put_text(JsonWriter &r_writer, const char *p_key, const std::string &p_text) {
	if (!p_text.empty()) {
		r_writer.key(p_key);
		r_writer.string(p_text);
	}
}

inline void put_flag(JsonWriter &r_writer, const char *p_key, bool p_value, bool p_default = false) {
	if (p_value != p_default) {
		r_writer.key(p_key);
		r_writer.boolean(p_value);
	}
}

inline void put_number(JsonWriter &r_writer, const char *p_key, int64_t p_number, int64_t p_default = 0) {
	if (p_number != p_default) {
		r_writer.key(p_key);
		r_writer.integer(p_number);
	}
}

inline void put_texts(JsonWriter &r_writer, const char *p_key, const std::vector<std::string> &p_texts) {
	if (p_texts.empty()) {
		return;
	}
	r_writer.key(p_key);
	r_writer.begin_array();
	for (const std::string &text : p_texts) {
		r_writer.string(text);
	}
	r_writer.end_array();
}

inline void put_texts(JsonWriter &r_writer, const char *p_key, const std::set<std::string> &p_texts) {
	put_texts(r_writer, p_key, std::vector<std::string>(p_texts.begin(), p_texts.end()));
}

// The path of an array's element, for errors.
inline std::string item_where(const std::string &p_where, size_t p_index) {
	return p_where + "[" + std::to_string(p_index) + "]";
}

inline void get_texts(JsonFields &r_fields, const char *p_key, std::vector<std::string> &r_texts) {
	const JsonValue *array = r_fields.optional(p_key, JsonKind::Array);
	if (!array) {
		return;
	}
	for (size_t i = 0; i < array->array().size(); i++) {
		const JsonValue &item = array->array()[i];
		if (item.is(JsonKind::String)) {
			r_texts.push_back(item.string());
		} else {
			r_fields.errors().add(item_where(r_fields.where(p_key), i), "is not a string");
		}
	}
}

inline void get_texts(JsonFields &r_fields, const char *p_key, std::set<std::string> &r_texts) {
	std::vector<std::string> texts;
	get_texts(r_fields, p_key, texts);
	r_texts.insert(texts.begin(), texts.end());
}

} // namespace petrichor::snapshot_io::util
