#include "compiler/front/wire.h"

namespace petrichor::compiler::front::wire {

namespace {

// Lean writes a count from this one on in more than one word (Front.Codec.putNat). Nothing
// here is that long.
constexpr uint32_t LONG_COUNT = 0xFFFFFFFFu;

} // namespace

void write_word(Bytes &r_bytes, uint32_t p_value) {
	const size_t at = r_bytes.size();
	r_bytes.resize(at + 4);
	for (int i = 0; i < 4; i++) {
		r_bytes[at + i] = uint8_t(p_value >> (8 * i));
	}
}

void write_sized(Bytes &r_bytes, const Bytes &p_part) {
	write_word(r_bytes, uint32_t(p_part.size()));
	r_bytes.insert(r_bytes.end(), p_part.begin(), p_part.end());
}

bool Reader::word(uint32_t &r_value) {
	if (size - at < 4) {
		return false;
	}
	r_value = uint32_t(data[at]) | uint32_t(data[at + 1]) << 8 | uint32_t(data[at + 2]) << 16 | uint32_t(data[at + 3]) << 24;
	at += 4;
	return true;
}

bool Reader::tag(uint32_t &r_value, uint32_t p_count) {
	const size_t start = at;
	if (word(r_value) && r_value < p_count) {
		return true;
	}
	at = start;
	return false;
}

bool Reader::count(uint32_t &r_value) {
	const size_t start = at;
	if (word(r_value) && r_value != LONG_COUNT && r_value <= (size - at) / 4) {
		return true;
	}
	at = start;
	return false;
}

bool Reader::sized(Bytes &r_bytes) {
	const size_t start = at;
	uint32_t count;
	if (!word(count) || count == LONG_COUNT || count > size - at) {
		at = start;
		return false;
	}
	r_bytes.assign(data + at, data + at + count);
	at += count;
	return true;
}

void write(Bytes &r_bytes, bool p_value) {
	write_word(r_bytes, p_value);
}

bool read(Reader &r_from, bool &r_value) {
	uint32_t word;
	if (!r_from.tag(word, 2)) {
		return false;
	}
	r_value = word;
	return true;
}

void write(Bytes &r_bytes, uint8_t p_value) {
	write_word(r_bytes, p_value);
}

bool read(Reader &r_from, uint8_t &r_value) {
	uint32_t word;
	if (!r_from.tag(word, 256)) {
		return false;
	}
	r_value = uint8_t(word);
	return true;
}

void write(Bytes &r_bytes, int32_t p_value) {
	write_word(r_bytes, uint32_t(p_value));
}

bool read(Reader &r_from, int32_t &r_value) {
	uint32_t word;
	if (!r_from.word(word)) {
		return false;
	}
	r_value = int32_t(word);
	return true;
}

void write(Bytes &r_bytes, uint64_t p_value) {
	write_word(r_bytes, uint32_t(p_value));
	write_word(r_bytes, uint32_t(p_value >> 32));
}

bool read(Reader &r_from, uint64_t &r_value) {
	uint32_t low;
	uint32_t high;
	if (!r_from.word(low) || !r_from.word(high)) {
		return false;
	}
	r_value = uint64_t(low) | uint64_t(high) << 32;
	return true;
}

void write(Bytes &r_bytes, int64_t p_value) {
	write(r_bytes, uint64_t(p_value));
}

bool read(Reader &r_from, int64_t &r_value) {
	uint64_t value;
	if (!read(r_from, value)) {
		return false;
	}
	r_value = int64_t(value);
	return true;
}

namespace {

// The character at `p_at`, and where the next one starts.
uint32_t next_char(const std::string &p_text, size_t &r_at) {
	const uint8_t first = uint8_t(p_text[r_at++]);
	int more = -1; // The bytes after the first.
	if (first < 0x80) {
		more = 0;
	} else if (first >= 0xC2 && first < 0xE0) {
		more = 1;
	} else if (first >= 0xE0 && first < 0xF0) {
		more = 2;
	} else if (first >= 0xF0 && first < 0xF5) {
		more = 3;
	}
	if (more < 0) {
		return 0xFFFD;
	}
	uint32_t value = more == 0 ? first : first & (0x3F >> more);
	for (int i = 0; i < more; i++) {
		if (r_at + i >= p_text.size() || (uint8_t(p_text[r_at + i]) & 0xC0) != 0x80) {
			return 0xFFFD;
		}
		value = value << 6 | (uint8_t(p_text[r_at + i]) & 0x3F);
	}
	static constexpr uint32_t LEAST[] = { 0, 0x80, 0x800, 0x10000 };
	if (value < LEAST[more] || value > 0x10FFFF || (value >= 0xD800 && value < 0xE000)) {
		return 0xFFFD;
	}
	r_at += size_t(more);
	return value;
}

} // namespace

void write(Bytes &r_bytes, const std::string &p_value) {
	const size_t start = r_bytes.size();
	write_word(r_bytes, 0);
	uint32_t count = 0;
	for (size_t at = 0; at < p_value.size(); count++) {
		write_word(r_bytes, next_char(p_value, at));
	}
	for (int i = 0; i < 4; i++) {
		r_bytes[start + i] = uint8_t(count >> (8 * i));
	}
}

bool read(Reader &r_from, std::string &r_value) {
	uint32_t count;
	if (!r_from.count(count)) {
		return false;
	}
	r_value.clear();
	for (uint32_t i = 0; i < count; i++) {
		const size_t start = r_from.at;
		uint32_t c;
		if (!r_from.word(c) || c > 0x10FFFF || (c >= 0xD800 && c < 0xE000)) {
			r_from.at = start;
			return false;
		}
		if (c < 0x80) {
			r_value += char(c);
		} else if (c < 0x800) {
			r_value += char(0xC0 | c >> 6);
			r_value += char(0x80 | (c & 0x3F));
		} else if (c < 0x10000) {
			r_value += char(0xE0 | c >> 12);
			r_value += char(0x80 | (c >> 6 & 0x3F));
			r_value += char(0x80 | (c & 0x3F));
		} else {
			r_value += char(0xF0 | c >> 18);
			r_value += char(0x80 | (c >> 12 & 0x3F));
			r_value += char(0x80 | (c >> 6 & 0x3F));
			r_value += char(0x80 | (c & 0x3F));
		}
	}
	return true;
}

} // namespace petrichor::compiler::front::wire
