#pragma once

// Arenas: memory for the results of one unit (one function body's check, its
// lowering), freed all at once when the unit's result is dropped (target
// architecture §3 table, S6 and S8: "每体一个 arena，用完即丢").
//
// B1's own products are flat vectors (cst.h, outline.h) and need no arena;
// the arena is here so that later stages share one, and its rules are fixed
// before they start.

#include <cstddef>
#include <cstdint>
#include <cstring>
#include <memory>
#include <new>
#include <type_traits>
#include <utility>
#include <vector>

namespace petrichor::compiler::base {

// A bump allocator over blocks that double in size up to a cap. Nothing in
// it is destroyed one by one: only trivially destructible values go in
// (enforced at compile time), so dropping the arena is freeing its blocks,
// with no recursion over whatever structure the values form (the stack
// overflow of recursive destruction that matklad's 2022 note describes, which
// the old tree risks: ast.h holds children in unique_ptr).
//
// Values in an arena may point to each other, but nothing outside the arena
// keeps a pointer into it past its life: results that outlive the unit refer
// to its contents by identity (DeclId, BodyId, syntax::BodyNode), never by
// address (target architecture §14).
//
// Not thread-safe: one arena belongs to one unit, worked on by one thread
// at a time.
class Arena {
public:
	Arena() = default;
	Arena(const Arena &) = delete;
	Arena &operator=(const Arena &) = delete;
	Arena(Arena &&) = default;
	Arena &operator=(Arena &&) = default;

	// Aligned memory for `p_size` bytes. Never null: allocation failure ends
	// the process as std::vector's does, which engine builds (no exceptions)
	// already accept for every container.
	void *allocate(size_t p_size, size_t p_align);

	template <typename T, typename... Args>
	T *make(Args &&...p_args) {
		static_assert(std::is_trivially_destructible<T>::value, "an arena never runs destructors");
		return new (allocate(sizeof(T), alignof(T))) T{ std::forward<Args>(p_args)... };
	}

	// An array of `p_count` values, each made by T's default constructor.
	template <typename T>
	T *make_array(size_t p_count) {
		static_assert(std::is_trivially_destructible<T>::value, "an arena never runs destructors");
		T *array = static_cast<T *>(allocate(sizeof(T) * p_count, alignof(T)));
		for (size_t i = 0; i < p_count; i++) {
			new (array + i) T();
		}
		return array;
	}

	// A copy of `p_count` values from `p_values`.
	template <typename T>
	T *copy_array(const T *p_values, size_t p_count) {
		static_assert(std::is_trivially_copyable<T>::value, "arena arrays are copied bytewise");
		T *array = static_cast<T *>(allocate(sizeof(T) * p_count, alignof(T)));
		if (p_count) {
			std::memcpy(array, p_values, sizeof(T) * p_count);
		}
		return array;
	}

	// Bytes given out, and bytes held in blocks: what memory reports measure.
	size_t used_bytes() const { return used_; }
	size_t heap_bytes() const;

	// A point to return to: a speculative check (a fix provider trying a
	// change, target architecture §4 S6 "不再有试查后撤回") works in its own
	// arena or after a mark and rewinds, and touches no other result.
	struct Mark {
		size_t block = 0;
		size_t offset = 0;
		size_t used = 0;
	};
	Mark mark() const;
	// Frees everything allocated after `p_mark`. Values from before it stay.
	void rewind(Mark p_mark);

private:
	static constexpr size_t FIRST_BLOCK = 4096;
	static constexpr size_t MAX_BLOCK = 1 << 20;
	struct Block {
		std::unique_ptr<unsigned char[]> bytes;
		size_t size = 0;
	};
	std::vector<Block> blocks_;
	size_t offset_ = 0; // in the last block
	size_t used_ = 0;
};

} // namespace petrichor::compiler::base
