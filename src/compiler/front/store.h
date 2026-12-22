#pragma once

// The results of calls, kept over the states of the project.
//
// A result can be used again as long as its input is the same and each question that
// its call asked would get the same bytes (admit/front.h). So a result has its input's
// hash and its questions in their order, each with a hash of the answer.

#include "compiler/base/fingerprint.h"
#include "compiler/front/answer.h"

#include <cstdint>
#include <memory>
#include <unordered_map>
#include <vector>

namespace petrichor::compiler::front {

struct Asked {
	// The bytes of a wire::Question.
	wire::Bytes question;
	base::Fingerprint answer;
};

struct Result {
	base::Fingerprint input;
	// Without `text` and `name`, whose answers never change.
	std::vector<Asked> asked;
	wire::Bytes answer;
	wire::Bytes said;
	// The last state in which it was known to be right.
	uint64_t checked = 0;
};

// What a result is of: the bytes of a wire::Item, or a job with its file.
class Store final : public Items {
public:
	const wire::Bytes *find(const wire::Item &p_item) const override;

	const Result *item(const wire::Bytes &p_item) const;
	// Puts it in the place of the one before. If the answer has the bytes that it had, the
	// results that rest on it stay right.
	void put_item(wire::Bytes p_item, std::shared_ptr<const Result> p_result);
	const Result *file(uint32_t p_file) const;
	void put_file(uint32_t p_file, std::shared_ptr<const Result> p_result);
	const Result *saved(uint32_t p_file) const;
	void put_saved(uint32_t p_file, std::shared_ptr<const Result> p_result);

	// Drops the results of files that are gone.
	void retain(const std::vector<uint32_t> &p_files);
	size_t heap_bytes() const;

private:
	struct BytesHash {
		size_t operator()(const wire::Bytes &p_bytes) const;
	};
	std::unordered_map<wire::Bytes, std::shared_ptr<const Result>, BytesHash> items_;
	std::unordered_map<uint32_t, std::shared_ptr<const Result>> files_;
	std::unordered_map<uint32_t, std::shared_ptr<const Result>> saved_;
};

} // namespace petrichor::compiler::front
