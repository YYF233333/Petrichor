#pragma once

// Interning: one copy of each name and path, referred to by a 32-bit id.
// Tables here live as long as the project service and are shared by every
// thread; they only grow.

#include <array>
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <mutex>
#include <new>
#include <string>
#include <string_view>
#include <unordered_map>
#include <utility>

namespace petrichor::compiler::base {

template <typename Tag>
class StringInterner;

// An id of a table of the kind `Tag`. Only its table makes one, so an id of
// one kind cannot stand for another, and no id is made from an integer read
// elsewhere. Ids are dense from 0 in the order of interning, which depends on
// thread scheduling: an id orders nothing that is shown or stored (target
// architecture §9 row 10). Whatever is shown or stored sorts by the text.
template <typename Tag>
class Interned {
public:
	Interned() = default; // Invalid: names nothing.

	bool is_valid() const { return index_ != INVALID; }
	// For arrays indexed by id within one process.
	uint32_t index() const { return index_; }

	bool operator==(Interned p_other) const { return index_ == p_other.index_; }
	bool operator!=(Interned p_other) const { return index_ != p_other.index_; }
	// For maps within one process only; see above.
	bool operator<(Interned p_other) const { return index_ < p_other.index_; }

private:
	// The tables that make ids.
	template <typename>
	friend class StringInterner;
	static constexpr uint32_t INVALID = 0xFFFFFFFFu;

	explicit Interned(uint32_t p_index) :
			index_(p_index) {}

	uint32_t index_ = INVALID;
};

template <typename Tag>
struct InternedHash {
	size_t operator()(Interned<Tag> p_id) const { return p_id.index(); }
};

// The member functions of the two templates below are defined in this header
// (BASE), so that other chunks instantiate them with their own types (the
// type table stores its entries in an AppendOnlyTable).
//
// Storage that only grows, whose entries never move: a reader holding an
// index or a reference reads it without a lock while another thread appends.
// Entries are kept in chunks of doubling size; the directory of chunks is a
// fixed array, so it is never reallocated either. append() is serialized by
// the owner (each table here takes its own mutex); size() and operator[] are
// safe from any thread for indices below a size() it has read.
template <typename T>
class AppendOnlyTable {
public:
	AppendOnlyTable() = default;
	AppendOnlyTable(const AppendOnlyTable &) = delete;
	AppendOnlyTable &operator=(const AppendOnlyTable &) = delete;
	~AppendOnlyTable();

	// The caller holds the table owner's lock.
	uint32_t append(T p_value);
	uint32_t size() const { return size_.load(std::memory_order_acquire); }
	const T &operator[](uint32_t p_index) const;
	size_t heap_bytes() const;

private:
	// Chunk c holds 2^(10 + c) entries, from index 2^(10 + c) - 1024 on: 23
	// chunks hold every 32-bit index.
	static constexpr uint32_t FIRST_CHUNK_BITS = 10; // 1024 entries
	static constexpr uint32_t CHUNKS = 23;
	std::array<std::atomic<T *>, CHUNKS> chunks_{};
	std::atomic<uint32_t> size_{ 0 };

	// The chunk of `p_index` is floor_log2(p_index + 1024) - 10.
	static uint32_t floor_log2(uint64_t p_value) {
		uint32_t result = 0;
		for (uint32_t shift = 32; shift; shift >>= 1) {
			if (p_value >> shift) {
				p_value >>= shift;
				result += shift;
			}
		}
		return result;
	}
	static uint64_t chunk_capacity(uint32_t p_chunk) { return uint64_t(1) << (FIRST_CHUNK_BITS + p_chunk); }
};

// A thread-safe interner of strings. intern() takes a lock; text() takes none.
// The text of an id never changes and lives as long as the interner.
template <typename Tag>
class StringInterner {
public:
	using Id = Interned<Tag>;

	Id intern(std::string_view p_text);
	// Invalid when `p_text` was never interned; takes the lock.
	Id find(std::string_view p_text) const;
	std::string_view text(Id p_id) const;
	// The id with this number, which came from index() and has been elsewhere since, such
	// as in a question of the Lean front end. Invalid if there is none yet.
	Id at(uint32_t p_index) const { return p_index < size() ? Id(p_index) : Id(); }
	uint32_t size() const { return texts_.size(); }
	size_t heap_bytes() const;

private:
	mutable std::mutex mutex_;
	AppendOnlyTable<std::unique_ptr<const std::string>> texts_;
	std::unordered_map<std::string_view, uint32_t> ids_;
};

template <typename T>
AppendOnlyTable<T>::~AppendOnlyTable() {
	const uint64_t size = size_.load(std::memory_order_relaxed);
	for (uint32_t chunk = 0; chunk < CHUNKS; chunk++) {
		T *entries = chunks_[chunk].load(std::memory_order_relaxed);
		if (!entries) {
			break;
		}
		const uint64_t capacity = chunk_capacity(chunk);
		const uint64_t first = capacity - chunk_capacity(0);
		for (uint64_t i = 0; first + i < size && i < capacity; i++) {
			entries[i].~T();
		}
		std::allocator<T>().deallocate(entries, size_t(capacity));
	}
}

template <typename T>
uint32_t AppendOnlyTable<T>::append(T p_value) {
	const uint32_t index = size_.load(std::memory_order_relaxed);
	const uint64_t slot = uint64_t(index) + chunk_capacity(0);
	const uint32_t bits = floor_log2(slot);
	std::atomic<T *> &chunk = chunks_[bits - FIRST_CHUNK_BITS];
	T *entries = chunk.load(std::memory_order_relaxed);
	if (!entries) {
		entries = std::allocator<T>().allocate(size_t(1) << bits);
		chunk.store(entries, std::memory_order_release);
	}
	new (entries + (slot - (uint64_t(1) << bits))) T(std::move(p_value));
	size_.store(index + 1, std::memory_order_release);
	return index;
}

template <typename T>
const T &AppendOnlyTable<T>::operator[](uint32_t p_index) const {
	const uint64_t slot = uint64_t(p_index) + chunk_capacity(0);
	const uint32_t bits = floor_log2(slot);
	return chunks_[bits - FIRST_CHUNK_BITS].load(std::memory_order_acquire)[slot - (uint64_t(1) << bits)];
}

template <typename T>
size_t AppendOnlyTable<T>::heap_bytes() const {
	size_t bytes = 0;
	for (uint32_t chunk = 0; chunk < CHUNKS && chunks_[chunk].load(std::memory_order_acquire); chunk++) {
		bytes += size_t(chunk_capacity(chunk)) * sizeof(T);
	}
	return bytes;
}

template <typename Tag>
Interned<Tag> StringInterner<Tag>::intern(std::string_view p_text) {
	std::lock_guard<std::mutex> lock(mutex_);
	const auto found = ids_.find(p_text);
	if (found != ids_.end()) {
		return Id(found->second);
	}
	std::unique_ptr<const std::string> text = std::make_unique<const std::string>(p_text);
	const std::string_view key = *text;
	const uint32_t index = texts_.append(std::move(text));
	ids_.emplace(key, index);
	return Id(index);
}

template <typename Tag>
Interned<Tag> StringInterner<Tag>::find(std::string_view p_text) const {
	std::lock_guard<std::mutex> lock(mutex_);
	const auto found = ids_.find(p_text);
	return found == ids_.end() ? Id() : Id(found->second);
}

template <typename Tag>
std::string_view StringInterner<Tag>::text(Id p_id) const {
	return *texts_[p_id.index()];
}

template <typename Tag>
size_t StringInterner<Tag>::heap_bytes() const {
	std::lock_guard<std::mutex> lock(mutex_);
	size_t bytes = texts_.heap_bytes();
	for (uint32_t i = 0; i < texts_.size(); i++) {
		const std::string &text = *texts_[i];
		// The buffer of a short string is inside the string.
		const uintptr_t self = reinterpret_cast<uintptr_t>(&text);
		const uintptr_t data = reinterpret_cast<uintptr_t>(text.data());
		bytes += sizeof(std::string) + (data - self < sizeof(std::string) ? 0 : text.capacity() + 1);
	}
	// The map's buckets and nodes, as the standard libraries lay them out
	// (a node links one or two pointers): an estimate.
	return bytes + ids_.bucket_count() * sizeof(void *) + ids_.size() * (sizeof(std::pair<const std::string_view, uint32_t>) + 2 * sizeof(void *));
}

// Identifiers as written (after the lexer's decoding: none for names), such
// as member, class and parameter names. Spellings are compared byte for byte,
// as GDScript compares them.
using NameId = Interned<struct NameTag>;
using NameTable = StringInterner<struct NameTag>;

// Project paths ("res://..."); FileId is source.h's name for an id of this
// table.
using PathTable = StringInterner<struct FileTag>;

struct ProjectTables {
	ProjectTables();

	NameTable names;
	PathTable paths;
};

} // namespace petrichor::compiler::base
