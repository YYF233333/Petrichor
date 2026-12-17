#include "compiler/base/fingerprint.h"

namespace petrichor::compiler::base {

namespace {

// Any fixed key serves, as fingerprints defend against no adversary; this is
// the key of the reference test vectors, so that they test the algorithm.
constexpr uint64_t KEY_0 = 0x0706050403020100ull;
constexpr uint64_t KEY_1 = 0x0F0E0D0C0B0A0908ull;

uint64_t rotate(uint64_t p_value, int p_bits) {
	return (p_value << p_bits) | (p_value >> (64 - p_bits));
}

void sip_round(uint64_t &r_v0, uint64_t &r_v1, uint64_t &r_v2, uint64_t &r_v3) {
	r_v0 += r_v1;
	r_v1 = rotate(r_v1, 13) ^ r_v0;
	r_v0 = rotate(r_v0, 32);
	r_v2 += r_v3;
	r_v3 = rotate(r_v3, 16) ^ r_v2;
	r_v0 += r_v3;
	r_v3 = rotate(r_v3, 21) ^ r_v0;
	r_v2 += r_v1;
	r_v1 = rotate(r_v1, 17) ^ r_v2;
	r_v2 = rotate(r_v2, 32);
}

uint64_t little_endian(const unsigned char *p_bytes) {
	uint64_t value = 0;
	for (int i = 0; i < 8; i++) {
		value |= uint64_t(p_bytes[i]) << (8 * i);
	}
	return value;
}

} // namespace

FingerprintBuilder::FingerprintBuilder() :
		v0_(0x736F6D6570736575ull ^ KEY_0),
		v1_(0x646F72616E646F6Dull ^ KEY_1 ^ 0xEE),
		v2_(0x6C7967656E657261ull ^ KEY_0),
		v3_(0x7465646279746573ull ^ KEY_1),
		tail_(0),
		length_(0) {}

void FingerprintBuilder::add_bytes(const void *p_data, size_t p_size) {
	const unsigned char *bytes = static_cast<const unsigned char *>(p_data);
	const unsigned char *end = bytes + p_size;
	// tail_ holds the length_ % 8 bytes not yet compressed, in its low bytes.
	while (bytes != end && length_ % 8 != 0) {
		tail_ |= uint64_t(*bytes++) << (8 * (length_++ % 8));
		if (length_ % 8 == 0) {
			v3_ ^= tail_;
			sip_round(v0_, v1_, v2_, v3_);
			v0_ ^= tail_;
			tail_ = 0;
		}
	}
	for (; end - bytes >= 8; bytes += 8, length_ += 8) {
		const uint64_t word = little_endian(bytes);
		v3_ ^= word;
		sip_round(v0_, v1_, v2_, v3_);
		v0_ ^= word;
	}
	while (bytes != end) {
		tail_ |= uint64_t(*bytes++) << (8 * (length_++ % 8));
	}
}

void FingerprintBuilder::add_u8(uint8_t p_value) {
	add_bytes(&p_value, 1);
}

void FingerprintBuilder::add_u32(uint32_t p_value) {
	const unsigned char bytes[4] = { uint8_t(p_value), uint8_t(p_value >> 8), uint8_t(p_value >> 16), uint8_t(p_value >> 24) };
	add_bytes(bytes, sizeof(bytes));
}

void FingerprintBuilder::add_u64(uint64_t p_value) {
	unsigned char bytes[8];
	for (int i = 0; i < 8; i++) {
		bytes[i] = uint8_t(p_value >> (8 * i));
	}
	add_bytes(bytes, sizeof(bytes));
}

void FingerprintBuilder::add_string(std::string_view p_text) {
	add_u64(p_text.size());
	add_bytes(p_text.data(), p_text.size());
}

void FingerprintBuilder::add(const Fingerprint &p_fingerprint) {
	add_u64(p_fingerprint.low);
	add_u64(p_fingerprint.high);
}

Fingerprint FingerprintBuilder::finish() const {
	uint64_t v0 = v0_, v1 = v1_, v2 = v2_, v3 = v3_;
	const uint64_t last = (length_ << 56) | tail_;
	v3 ^= last;
	sip_round(v0, v1, v2, v3);
	v0 ^= last;
	v2 ^= 0xEE;
	for (int i = 0; i < 3; i++) {
		sip_round(v0, v1, v2, v3);
	}
	Fingerprint result;
	result.low = v0 ^ v1 ^ v2 ^ v3;
	v1 ^= 0xDD;
	for (int i = 0; i < 3; i++) {
		sip_round(v0, v1, v2, v3);
	}
	result.high = v0 ^ v1 ^ v2 ^ v3;
	return result;
}

Fingerprint fingerprint_of(std::string_view p_bytes) {
	FingerprintBuilder builder;
	builder.add_bytes(p_bytes.data(), p_bytes.size());
	return builder.finish();
}

} // namespace petrichor::compiler::base
