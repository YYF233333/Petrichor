#pragma once

#include <godot_cpp/variant/char_string.hpp>
#include <godot_cpp/variant/string.hpp>

#include <string>
#include <string_view>

// Text goes between the engine's strings and UTF-8, which the front end, Lean and the
// executor have.

namespace petrichor {

// godot-cpp's String of a bare char * reads Latin-1
// (thirdparty/godot-cpp/src/variant/char_string.cpp:71-73, 373-375; 7d69bf2).
inline godot::String godot_string(std::string_view p_text) {
	return godot::String::utf8(p_text.data(), int64_t(p_text.size()));
}

inline std::string utf8_of(const godot::String &p_text) {
	const godot::CharString text = p_text.utf8();
	return std::string(text.get_data(), size_t(text.length()));
}

} // namespace petrichor
