#include "compiler/front/store.h"

#include <algorithm>
#include <string_view>
#include <unordered_set>
#include <utility>

namespace petrichor::compiler::front {

namespace {

template <typename Map>
const Result *lookup(const Map &p_map, const typename Map::key_type &p_key) {
	const auto found = p_map.find(p_key);
	return found == p_map.end() ? nullptr : found->second.get();
}

// Every constructor of Front.Wire.item starts with its owner's file.
uint32_t file_of(const wire::Bytes &p_item) {
	wire::Reader from(p_item);
	uint32_t tag, file = 0;
	from.word(tag);
	from.word(file);
	return file;
}

} // namespace

size_t Store::BytesHash::operator()(const wire::Bytes &p_bytes) const {
	return std::hash<std::string_view>{}({ reinterpret_cast<const char *>(p_bytes.data()), p_bytes.size() });
}

const wire::Bytes *Store::find(const wire::Item &p_item) const {
	const Result *result = right(wire::encode(p_item));
	return result ? &result->answer : nullptr;
}

const Result *Store::item(const wire::Bytes &p_item) const {
	return lookup(items_, p_item);
}

const Result *Store::right(const wire::Bytes &p_item) const {
	const Result *result = item(p_item);
	if (!result) {
		return nullptr;
	}
	const Result *owner = result->cycle ? item(wire::encode(result->cycle->front())) : result;
	return owner && owner->cycle == result->cycle && owner->checked == state_ ? result : nullptr;
}

void Store::put_item(wire::Bytes p_item, Result p_result) {
	const auto [at, added] = items_.insert_or_assign(std::move(p_item), std::make_unique<Result>(std::move(p_result)));
	if (added) {
		keys_[file_of(at->first)].push_back(&at->first);
	}
}

std::vector<const Result *> Store::items_of(uint32_t p_file) const {
	const auto found = keys_.find(p_file);
	if (found == keys_.end()) {
		return {};
	}
	std::vector<const wire::Bytes *> keys = found->second;
	std::sort(keys.begin(), keys.end(), [](const wire::Bytes *p_a, const wire::Bytes *p_b) { return *p_a < *p_b; });
	std::vector<const Result *> results;
	for (const wire::Bytes *key : keys) {
		if (const Result *result = right(*key)) {
			results.push_back(result);
		}
	}
	return results;
}

const Result *Store::file(uint32_t p_file) const {
	return lookup(files_, p_file);
}

void Store::put_file(uint32_t p_file, Result p_result) {
	files_.insert_or_assign(p_file, std::make_unique<Result>(std::move(p_result)));
}

const Result *Store::saved(std::optional<uint32_t> p_file) const {
	return lookup(saved_, p_file);
}

void Store::put_saved(std::optional<uint32_t> p_file, Result p_result) {
	saved_.insert_or_assign(p_file, std::make_unique<Result>(std::move(p_result)));
}

void Store::retain(const std::vector<uint32_t> &p_files) {
	const std::unordered_set<uint32_t> live(p_files.begin(), p_files.end());
	const auto prune = [&](auto &r_map, auto p_owner) {
		for (auto it = r_map.begin(); it != r_map.end();) {
			const std::optional<uint32_t> file = p_owner(it->first);
			if (file && !live.count(*file)) {
				it = r_map.erase(it);
			} else {
				++it;
			}
		}
	};
	prune(files_, [](uint32_t file) { return file; });
	prune(saved_, [](std::optional<uint32_t> file) { return file; });
	prune(keys_, [](uint32_t file) { return file; });
	prune(items_, file_of);
}

size_t Store::heap_bytes() const {
	std::unordered_set<const void *> shared;
	const auto heap = [&](const auto &map) {
		size_t bytes = map.bucket_count() * sizeof(void *);
		for (const auto &entry : map) {
			const Result &result = *entry.second;
			bytes += sizeof(entry) + 2 * sizeof(void *) + sizeof(Result);
			bytes += result.answer.capacity() + result.said.capacity();
			if (shared.insert(result.asked.get()).second) {
				bytes += sizeof(*result.asked) + result.asked->capacity() * sizeof(Asked);
				for (const Asked &asked : *result.asked) {
					bytes += asked.question.capacity();
				}
			}
			if (result.cycle && shared.insert(result.cycle.get()).second) {
				bytes += sizeof(Cycle) + result.cycle->capacity() * sizeof(wire::Item);
			}
		}
		return bytes;
	};
	size_t bytes = heap(items_) + heap(files_) + heap(saved_);
	for (const auto &entry : items_) {
		bytes += entry.first.capacity();
	}
	for (const auto &entry : keys_) {
		bytes += sizeof(entry) + 2 * sizeof(void *) + entry.second.capacity() * sizeof(void *);
	}
	return bytes;
}

} // namespace petrichor::compiler::front
