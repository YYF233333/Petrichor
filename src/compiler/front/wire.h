#pragma once

// The bytes in which questions, answers and results cross to and from the Lean
// front end: 32-bit little-endian words by the rules of lean/Front/Wire.lean. The
// types that cross and their readers and writers are made from the Lean types by
// wire_gen.py, which wire.gen.h has; this is what they are made of.

#include <cstddef>
#include <cstdint>
#include <memory>
#include <optional>
#include <string>
#include <utility>
#include <vector>

namespace petrichor::compiler::front::wire {

using Bytes = std::vector<uint8_t>;

// Lean's Unit: it takes no bytes.
struct Unit {
	bool operator==(const Unit &) const { return true; }
};

// A value on the heap, copied with what it is in: for a type that has itself in
// it. Never empty but after a move.
template <typename T>
class Box {
public:
	Box() :
			value_(std::make_unique<T>()) {}
	Box(T p_value) :
			value_(std::make_unique<T>(std::move(p_value))) {}
	Box(const Box &p_other) :
			value_(std::make_unique<T>(*p_other.value_)) {}
	Box(Box &&) noexcept = default;
	Box &operator=(const Box &p_other) {
		value_ = std::make_unique<T>(*p_other.value_);
		return *this;
	}
	Box &operator=(Box &&) noexcept = default;

	T &operator*() { return *value_; }
	const T &operator*() const { return *value_; }
	T *operator->() { return value_.get(); }
	const T *operator->() const { return value_.get(); }
	bool operator==(const Box &p_other) const { return *value_ == *p_other.value_; }

private:
	std::unique_ptr<T> value_;
};

// Reads from the front. After a read that gave false, `at` is where it stopped.
struct Reader {
	const uint8_t *data;
	size_t size;
	size_t at = 0;

	explicit Reader(const Bytes &p_bytes) :
			data(p_bytes.data()), size(p_bytes.size()) {}
	Reader(const uint8_t *p_data, size_t p_size) :
			data(p_data), size(p_size) {}

	bool done() const { return at == size; }
	bool word(uint32_t &r_value);
	// The number of a constructor, of which there are `p_count`.
	bool tag(uint32_t &r_value, uint32_t p_count);
	// How many items follow, of which each takes a word at least or none any.
	bool count(uint32_t &r_value);
	// Bytes after their count, as Lean's `Codec.sized` writes them.
	bool sized(Bytes &r_bytes);
};

void write_word(Bytes &r_bytes, uint32_t p_value);
void write_sized(Bytes &r_bytes, const Bytes &p_part);

// `write` appends, and `read` takes back what it has written.

inline void write(Bytes &, const Unit &) {}
inline bool read(Reader &, Unit &) {
	return true;
}
inline void write(Bytes &r_bytes, uint32_t p_value) {
	write_word(r_bytes, p_value);
}
inline bool read(Reader &r_from, uint32_t &r_value) {
	return r_from.word(r_value);
}
void write(Bytes &r_bytes, bool p_value);
void write(Bytes &r_bytes, const char *p_value) = delete; // It would be a bool.
bool read(Reader &r_from, bool &r_value);
void write(Bytes &r_bytes, uint8_t p_value);
bool read(Reader &r_from, uint8_t &r_value);
void write(Bytes &r_bytes, int32_t p_value);
bool read(Reader &r_from, int32_t &r_value);
void write(Bytes &r_bytes, int64_t p_value);
bool read(Reader &r_from, int64_t &r_value);
void write(Bytes &r_bytes, uint64_t p_value);
bool read(Reader &r_from, uint64_t &r_value);
// UTF-8 on this side and a word for each code point on the other. A byte that is
// part of no character becomes U+FFFD, as syntax::write_tree has it.
void write(Bytes &r_bytes, const std::string &p_value);
bool read(Reader &r_from, std::string &r_value);

template <typename T>
void write(Bytes &r_bytes, const std::vector<T> &p_value);
template <typename T>
bool read(Reader &r_from, std::vector<T> &r_value);
template <typename T>
void write(Bytes &r_bytes, const std::optional<T> &p_value);
template <typename T>
bool read(Reader &r_from, std::optional<T> &r_value);
template <typename T>
void write(Bytes &r_bytes, const Box<T> &p_value);
template <typename T>
bool read(Reader &r_from, Box<T> &r_value);
template <typename S, typename T>
void write(Bytes &r_bytes, const std::pair<S, T> &p_value);
template <typename S, typename T>
bool read(Reader &r_from, std::pair<S, T> &r_value);

template <typename T>
void write(Bytes &r_bytes, const std::vector<T> &p_value) {
	write_word(r_bytes, uint32_t(p_value.size()));
	for (const T &item : p_value) {
		write(r_bytes, item);
	}
}

template <typename T>
bool read(Reader &r_from, std::vector<T> &r_value) {
	uint32_t count;
	if (!r_from.count(count)) {
		return false;
	}
	r_value.clear();
	r_value.reserve(count);
	for (uint32_t i = 0; i < count; i++) {
		if (!read(r_from, r_value.emplace_back())) {
			return false;
		}
	}
	return true;
}

template <typename T>
void write(Bytes &r_bytes, const std::optional<T> &p_value) {
	write_word(r_bytes, p_value.has_value());
	if (p_value) {
		write(r_bytes, *p_value);
	}
}

template <typename T>
bool read(Reader &r_from, std::optional<T> &r_value) {
	uint32_t present;
	if (!r_from.tag(present, 2)) {
		return false;
	}
	r_value.reset();
	return !present || read(r_from, r_value.emplace());
}

template <typename T>
void write(Bytes &r_bytes, const Box<T> &p_value) {
	write(r_bytes, *p_value);
}

template <typename T>
bool read(Reader &r_from, Box<T> &r_value) {
	return read(r_from, *r_value);
}

template <typename S, typename T>
void write(Bytes &r_bytes, const std::pair<S, T> &p_value) {
	write(r_bytes, p_value.first);
	write(r_bytes, p_value.second);
}

template <typename S, typename T>
bool read(Reader &r_from, std::pair<S, T> &r_value) {
	return read(r_from, r_value.first) && read(r_from, r_value.second);
}

// The bytes of one value.
template <typename T>
Bytes encode(const T &p_value) {
	Bytes bytes;
	write(bytes, p_value);
	return bytes;
}

// The value whose bytes these are, to the last one.
template <typename T>
bool decode(const Bytes &p_bytes, T &r_value) {
	Reader from(p_bytes);
	return read(from, r_value) && from.done();
}

} // namespace petrichor::compiler::front::wire
