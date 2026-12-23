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
#include <optional>
#include <unordered_map>
#include <vector>

namespace petrichor::compiler::front {

struct Asked {
	// The bytes of a wire::Question.
	wire::Bytes question;
	base::Fingerprint answer;
};

// Items that wait for each other, each for the next and the last for the first. It
// begins with the one whose bytes come first in lexicographic order, so that the reports
// do not depend on where the solver came upon it.
using Cycle = std::vector<wire::Item>;

struct Result {
	base::Fingerprint input;
	// Without `text` and `name`, whose answers never change. Never null. The bodies that a
	// file's call worked out have the same object as the file: a file asks thousands of
	// questions, and a copy for each of its bodies took hundreds of megabytes for a project
	// of 116 scripts.
	std::shared_ptr<const std::vector<Asked>> asked = std::make_shared<const std::vector<Asked>>();
	wire::Bytes answer;
	wire::Bytes said;
	// The last state in which it was known to be right.
	mutable uint64_t checked = 0;

	// Null for an item that is in no cycle, else the same object for all that are in it.
	//
	// The result of the first has what belongs to all of them. Its `input` is the hash of
	// their inputs in the order of the cycle. Its `asked` is, for each of them in that
	// order, what its own call asked before the item for which it waits, and then what the
	// call for the cycle asked: while all of that stays the same, they wait for each other
	// as before. Its `said` is that of the call for the cycle.
	//
	// (A fact that waits for an item is not among the questions. No such item leads back to
	// the one that asks, Front.mayAskFact.)
	//
	// The others have only their own `answer`. One is right if the first is, and if that
	// still has this same object.
	std::shared_ptr<const Cycle> cycle;
	// It is of a body, and the call for its file worked it out. `asked` is what that call
	// asked, which tells when the result is right, but not what the item's own call would
	// ask. So nothing follows about what this item waits for: where one of the questions
	// leads to an item that waits already, or cannot be answered, the item's own call has
	// to be made.
	bool of_file = false;
};

// What a result is of: the bytes of a wire::Item, or a job with its file.
class Store final : public Items {
public:
	const wire::Bytes *find(const wire::Item &p_item) const override;

	const Result *item(const wire::Bytes &p_item) const;
	// Puts it in the place of the one before. If the answer has the bytes that it had, the
	// results that rest on it stay right.
	void put_item(wire::Bytes p_item, Result p_result);
	// The state that the solver works on.
	uint64_t state() const { return state_; }
	// The result of an item if it is known to be right in that state, else null. The others
	// may be of a declaration that an edit has taken away.
	const Result *right(const wire::Bytes &p_item) const;
	// Those of the items whose owner (Front.Item.owner) is in the file, in the order of the
	// items' bytes. Of an alias that the `extends` of a class reads, the owner is the
	// alias, wherever the class is.
	std::vector<const Result *> items_of(uint32_t p_file) const;
	const Result *file(uint32_t p_file) const;
	void put_file(uint32_t p_file, Result p_result);
	// Of a scene or resource file, or without one of the autoloads.
	const Result *saved(std::optional<uint32_t> p_file) const;
	void put_saved(std::optional<uint32_t> p_file, Result p_result);

	// Drops the results of files that are gone, and of the items in them.
	void retain(const std::vector<uint32_t> &p_files);
	size_t heap_bytes() const;

private:
	friend class Solver;
	struct BytesHash {
		size_t operator()(const wire::Bytes &p_bytes) const;
	};
	std::unordered_map<wire::Bytes, std::unique_ptr<const Result>, BytesHash> items_;
	// The keys of `items_`, by the files of their owners.
	std::unordered_map<uint32_t, std::vector<const wire::Bytes *>> keys_;
	std::unordered_map<uint32_t, std::unique_ptr<const Result>> files_;
	std::unordered_map<std::optional<uint32_t>, std::unique_ptr<const Result>> saved_;
	uint64_t state_ = 0;
};

} // namespace petrichor::compiler::front
