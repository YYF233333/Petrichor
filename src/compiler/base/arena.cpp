#include "compiler/base/arena.h"

#include <algorithm>

namespace petrichor::compiler::base {

void *Arena::allocate(size_t p_size, size_t p_align) {
	const auto place = [&](Block &r_block) -> void * {
		const uintptr_t base = reinterpret_cast<uintptr_t>(r_block.bytes.get());
		const size_t at = size_t(((base + offset_ + p_align - 1) & ~uintptr_t(p_align - 1)) - base);
		if (at > r_block.size || p_size > r_block.size - at) {
			return nullptr;
		}
		offset_ = at + p_size;
		used_ += p_size;
		return r_block.bytes.get() + at;
	};
	if (!blocks_.empty()) {
		if (void *result = place(blocks_.back())) {
			return result;
		}
	}
	// Blocks double up to MAX_BLOCK; a larger value gets a block of its own.
	const size_t next = blocks_.empty() ? FIRST_BLOCK : std::min(blocks_.back().size * 2, MAX_BLOCK);
	const size_t size = std::max(next, p_size + p_align - 1);
	blocks_.push_back({ std::unique_ptr<unsigned char[]>(new unsigned char[size]), size });
	offset_ = 0;
	return place(blocks_.back());
}

size_t Arena::heap_bytes() const {
	size_t bytes = 0;
	for (const Block &block : blocks_) {
		bytes += block.size;
	}
	return bytes;
}

Arena::Mark Arena::mark() const {
	return { blocks_.size(), offset_, used_ };
}

void Arena::rewind(Mark p_mark) {
	blocks_.resize(p_mark.block);
	offset_ = p_mark.offset;
	used_ = p_mark.used;
}

} // namespace petrichor::compiler::base
