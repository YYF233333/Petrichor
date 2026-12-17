#include "compiler/base/source.h"

#include <algorithm>

namespace petrichor::compiler::base {

std::shared_ptr<const SourceText> SourceText::make(std::string p_text) {
	if (p_text.size() > MAX_SOURCE_BYTES) {
		return nullptr;
	}
	const Fingerprint fingerprint = fingerprint_of(p_text);
	return std::shared_ptr<const SourceText>(new SourceText(std::move(p_text), fingerprint));
}

SourceText::SourceText(std::string p_text, Fingerprint p_fingerprint) :
		text_(std::move(p_text)), fingerprint_(p_fingerprint) {}

size_t SourceText::heap_bytes() const {
	// The buffer of a short string is inside the string.
	const uintptr_t self = reinterpret_cast<uintptr_t>(&text_);
	const uintptr_t data = reinterpret_cast<uintptr_t>(text_.data());
	return data - self < sizeof(text_) ? 0 : text_.capacity() + 1;
}

LineTable::LineTable(std::string_view p_text) {
	for (size_t at = p_text.find('\n'); at != std::string_view::npos; at = p_text.find('\n', at + 1)) {
		starts_.push_back(uint32_t(at + 1));
	}
}

uint32_t LineTable::line_of(uint32_t p_offset) const {
	return uint32_t(std::upper_bound(starts_.begin(), starts_.end(), p_offset) - starts_.begin()) - 1;
}

SourcePosition LineTable::position(std::string_view p_text, uint32_t p_offset) const {
	const uint32_t line = line_of(p_offset);
	uint32_t column = 1;
	for (uint32_t at = starts_[line]; at < p_offset && at < p_text.size(); at++) {
		// Columns count code points, not UTF-8 bytes.
		if ((static_cast<unsigned char>(p_text[at]) & 0xC0) != 0x80) {
			column++;
		}
	}
	return { line + 1, column };
}

size_t LineTable::heap_bytes() const {
	return starts_.capacity() * sizeof(uint32_t);
}

namespace {

// Of the code point whose UTF-8 begins with `p_byte`; none for a byte inside one.
uint32_t utf16_units(char p_byte) {
	const unsigned char byte = static_cast<unsigned char>(p_byte);
	if ((byte & 0xC0) == 0x80) {
		return 0;
	}
	return byte >= 0xF0 ? 2 : 1;
}

} // namespace

std::vector<Utf16Position> utf16_positions(std::string_view p_text, const std::vector<uint32_t> &p_offsets) {
	std::vector<size_t> order(p_offsets.size());
	for (size_t i = 0; i < order.size(); i++) {
		order[i] = i;
	}
	std::sort(order.begin(), order.end(), [&](size_t a, size_t b) { return p_offsets[a] < p_offsets[b]; });
	std::vector<Utf16Position> result(p_offsets.size());
	Utf16Position at;
	size_t byte = 0;
	for (const size_t index : order) {
		for (const size_t target = std::min<size_t>(p_offsets[index], p_text.size()); byte < target; byte++) {
			const char c = p_text[byte];
			if (c == '\n' || (c == '\r' && p_text.compare(byte, 2, "\r\n") != 0)) {
				at = { at.line + 1, 0 };
			} else if (c != '\r') {
				at.character += utf16_units(c);
			}
		}
		result[index] = at;
	}
	return result;
}

uint32_t utf16_offset(std::string_view p_text, Utf16Position p_position) {
	size_t byte = 0;
	for (uint32_t line = 0; line < p_position.line; line++) {
		const size_t end = p_text.find_first_of("\r\n", byte);
		if (end == std::string_view::npos) {
			return uint32_t(p_text.size());
		}
		byte = end + (p_text.compare(end, 2, "\r\n") == 0 ? 2 : 1);
	}
	for (uint32_t units = 0; byte < p_text.size() && p_text[byte] != '\n' && p_text[byte] != '\r';) {
		units += utf16_units(p_text[byte]);
		if (units > p_position.character) {
			break;
		}
		do {
			byte++;
		} while (byte < p_text.size() && utf16_units(p_text[byte]) == 0);
	}
	return uint32_t(byte);
}

} // namespace petrichor::compiler::base
