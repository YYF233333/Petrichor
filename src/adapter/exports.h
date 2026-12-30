#pragma once

#include "exec/domain.h"

#include <godot_cpp/variant/variant.hpp>

#include <functional>
#include <map>
#include <memory>
#include <vector>

namespace petrichor {

struct PetInstance;

struct Export {
	struct Leaf {
		const exec::TypeRecord *type;
		uint32_t offset;
	};
	struct Default {
		exec::EntryRef entry;
		uint32_t offset;
		size_t first, end;
	};
	const exec::Member *member = nullptr;
	std::vector<Leaf> leaves;
	std::vector<Default> defaults;

	bool add(const exec::Image &p_image, const std::string &p_path, std::string &r_error);
	bool split() const { return member->layout.content().kind == exec::ValueKind::TUPLE; }
	bool stored(const PetInstance &p_instance) const;
};

struct Batch {
	std::shared_ptr<const Export> layout;
	std::vector<exec::Slot> slots;
	std::vector<bool> filled;
	size_t next = 0;

	explicit Batch(std::shared_ptr<const Export> p_layout);
	bool missing(size_t p_first, size_t p_end) const;
	bool any_held(const std::function<bool(const exec::TypeRecord &, const exec::Slot *)> &p_test) const;
	~Batch();
};

using Batches = std::map<const exec::Member *, std::shared_ptr<Batch>>;

// One pair of entries for the whole member. Only the names of its leaves reach them.
struct Property {
	exec::EntryRef get;
	exec::EntryRef set;
	bool computed = false;
	bool restore_tags = false;
	std::shared_ptr<Export> layout;
	size_t index = 0;

	const exec::Place *declaration() const;
	const exec::TypeRecord &type() const;
	uint32_t offset() const { return layout ? layout->leaves[index].offset : 0; }
	bool give(const exec::Slot *p_whole, godot::Variant &r_value) const;
	bool empty(const PetInstance &p_instance) const;
	bool read_pending(const PetInstance &p_instance, godot::Variant &r_value) const;
	exec::Outcome write(exec::Thread &p_thread, PetInstance &p_instance, std::vector<exec::Slot> &p_args, std::vector<exec::Slot> &p_value) const;

private:
	bool pending(const PetInstance &p_instance) const;
	const Batch *batch_with_leaf(const PetInstance &p_instance) const;
};

bool bind_export(const exec::Image &p_image, uint32_t p_request, const exec::Host::Types &p_types, exec::RequestFn &r_fn, std::string &r_error);

} // namespace petrichor
