#pragma once

// Content fingerprints, by which results are stored and reused (target
// architecture §7 invariant 3: a result is kept by the fingerprints of the
// inputs it read, and several versions of one DeclId may coexist).

#include <cstddef>
#include <cstdint>
#include <string_view>

namespace petrichor::compiler::base {

// 128 bits of a stable hash. Equal inputs give equal fingerprints on every
// platform, in every run and every thread: no seed, no pointer, no interned
// id, no hash-map order goes into one. Offsets go in only where the product
// fingerprinted is about positions; the outline's fingerprints take none
// (outline.h).
struct Fingerprint {
	uint64_t low = 0;
	uint64_t high = 0;

	bool operator==(const Fingerprint &p_other) const { return low == p_other.low && high == p_other.high; }
	bool operator!=(const Fingerprint &p_other) const { return !(*this == p_other); }
	bool operator<(const Fingerprint &p_other) const { return high != p_other.high ? high < p_other.high : low < p_other.low; }
};

struct FingerprintHash {
	size_t operator()(const Fingerprint &p_fingerprint) const { return size_t(p_fingerprint.low); }
};

// Builds a fingerprint from a sequence of fields. The algorithm is
// SipHash-1-3 with 128-bit output under a fixed key, over the bytes the
// add_* calls give in order. Integers go in little-endian at their width;
// strings go in after their length, so that ("ab", "c") and ("a", "bc")
// differ. Changing the algorithm or the encoding of a product's fields
// changes every fingerprint, which is allowed only together with whatever
// format identifier is stored next to persisted fingerprints.
class FingerprintBuilder {
public:
	FingerprintBuilder();

	void add_bytes(const void *p_data, size_t p_size);
	void add_u8(uint8_t p_value);
	void add_u32(uint32_t p_value);
	void add_u64(uint64_t p_value);
	void add_string(std::string_view p_text);
	void add(const Fingerprint &p_fingerprint);
	Fingerprint finish() const;

private:
	uint64_t v0_, v1_, v2_, v3_;
	uint64_t tail_;
	uint64_t length_;
};

Fingerprint fingerprint_of(std::string_view p_bytes);

} // namespace petrichor::compiler::base
