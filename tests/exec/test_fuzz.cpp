#include "base/support.h"
#include "doctest.h"
#include "exec/exec.h"
#include "fixtures.h"

#include <cstring>
#include <map>
#include <random>
#include <string>
#include <vector>

// A damaged artifact gives a load error, never a crash or a read outside the
// bytes (run under AddressSanitizer in CI). Each mutant keeps a valid header
// and body hash, so that it reaches the decoder and the loader.

namespace {

using namespace petrichor;
using namespace petrichor::exec;

class NullHost : public Host {
public:
	bool bind_storage(const Image &, uint32_t, const Types &, StorageFns &r_fns, std::string &) override {
		r_fns = { [](Thread &, void *, const Slot *, Slot *) { return false; }, [](Thread &, void *, const Slot *, Slot *) { return false; }, [](Thread &, void *, const Slot *, const Slot *, Slot *) { return false; }, nullptr };
		return true;
	}
	bool bind_request(const Image &, uint32_t, const Types &, RequestFn &r_fn, std::string &) override {
		r_fn = { [](Thread &, void *, const Slot *, Slot *) { return 0u; }, nullptr };
		return true;
	}
};

void put_word(std::vector<uint8_t> &r_bytes, size_t p_word, uint32_t p_value) {
	std::memcpy(r_bytes.data() + 4 * p_word, &p_value, 4);
}

uint32_t get_word(const std::vector<uint8_t> &p_bytes, size_t p_word) {
	uint32_t value;
	std::memcpy(&value, p_bytes.data() + 4 * p_word, 4);
	return value;
}

// The header's length and hash for the body as it now is.
void seal(std::vector<uint8_t> &r_bytes) {
	const size_t words = r_bytes.size() / 4 - k::HEADER_WORDS;
	put_word(r_bytes, 3, uint32_t(words));
	const uint64_t hash = k::fnv64(r_bytes.data() + 4 * k::HEADER_WORDS, 4 * words);
	put_word(r_bytes, 4, uint32_t(hash));
	put_word(r_bytes, 5, uint32_t(hash >> 32));
}

TEST_CASE("A damaged artifact gives a load error") {
	const tests::FuzzSettings settings = tests::fuzz_settings();
	const int rounds = settings.count > 0 ? settings.count : 4;
	std::mt19937_64 random(settings.seed);
	size_t count;
	const tests::Fixture *all = tests::fixtures(count);
	std::map<std::string, int> outcomes;
	for (size_t i = 0; i < count; i++) {
		const std::vector<uint8_t> original(all[i].artifact, all[i].artifact + all[i].size);
		const size_t body = original.size() / 4 - k::HEADER_WORDS;
		for (int round = 0; round < rounds; round++) {
			std::vector<uint8_t> bytes = original;
			const size_t at = k::HEADER_WORDS + random() % body;
			const uint32_t interesting[] = { 0, 1, 2, 3, 7, 0xFF, 0xFFFF, 0x7FFFFFFF, 0xFFFFFFFF, uint32_t(body), uint32_t(body + 1), get_word(bytes, at) + 1, get_word(bytes, at) - 1 };
			std::string how;
			switch (random() % 5) {
				case 0:
					put_word(bytes, at, get_word(bytes, at) ^ (1u << (random() % 32)));
					how = "flips a bit of word " + std::to_string(at);
					break;
				case 1:
					put_word(bytes, at, interesting[random() % (sizeof(interesting) / sizeof(interesting[0]))]);
					how = "replaces word " + std::to_string(at);
					break;
				case 2:
					bytes.resize(4 * at);
					how = "cuts at word " + std::to_string(at);
					break;
				case 3:
					bytes.insert(bytes.begin() + 4 * at, 4, uint8_t(random()));
					how = "inserts a word at " + std::to_string(at);
					break;
				default: {
					const size_t other = k::HEADER_WORDS + random() % body;
					const uint32_t a = get_word(bytes, at);
					put_word(bytes, at, get_word(bytes, other));
					put_word(bytes, other, a);
					how = "swaps words " + std::to_string(at) + " and " + std::to_string(other);
				}
			}
			seal(bytes);
			INFO(all[i].path << " " << how);
			NullHost host;
			LoadError error;
			const bool loaded = load(bytes.data(), bytes.size(), host, false, error) != nullptr;
			outcomes[loaded ? std::string("loaded") : std::to_string(error.kind)]++;
		}
		// The same damage without a new hash is found before the decoder runs.
		std::vector<uint8_t> unsealed = original;
		put_word(unsealed, k::HEADER_WORDS, get_word(unsealed, k::HEADER_WORDS) ^ 1);
		NullHost host;
		LoadError error;
		CHECK((load(unsealed.data(), unsealed.size(), host, false, error) == nullptr && error.kind == LoadError::CORRUPT));
	}
	std::string summary;
	for (const auto &[outcome, n] : outcomes) {
		summary += " " + outcome + ":" + std::to_string(n);
	}
	MESSAGE("mutants by outcome (loaded, or LoadError::Kind):" << summary);
}

} // namespace
