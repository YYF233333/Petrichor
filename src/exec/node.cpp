#include "exec/code.h"

#include <algorithm>
#include <new>

namespace petrichor::exec {

namespace {

struct alignas(Slot) Header {
	std::atomic<uint32_t> holds{ 1 };
};

std::atomic<int64_t> live{ 0 };

Header *header(Slot p_address) {
	return reinterpret_cast<Header *>(uintptr_t(p_address)) - 1;
}

void dispose(Header *p_header) {
#ifdef DEBUG_ENABLED
	live.fetch_sub(1, std::memory_order_relaxed);
#endif
	p_header->~Header();
	::operator delete(p_header);
}

} // namespace

int64_t live_nodes() {
	return live.load(std::memory_order_relaxed);
}

Slot *TypeRecord::init(Slot *r_at) const {
	if (!body) {
		return r_at;
	}
#ifdef DEBUG_ENABLED
	live.fetch_add(1, std::memory_order_relaxed);
#endif
	Header *node = new (::operator new(sizeof(Header) + body * sizeof(Slot))) Header;
	Slot *slots = new (node + 1) Slot[body]();
	*r_at = Slot(uintptr_t(slots));
	return slots;
}

void TypeRecord::discard(Slot *p_at) const {
	if (body) {
		dispose(header(*p_at));
	}
}

bool copy_node(const TypeRecord &, const Slot *p_from, Slot *r_to) {
	header(*p_from)->holds.fetch_add(1, std::memory_order_relaxed);
	*r_to = *p_from;
	return true;
}

void drop_node(const TypeRecord &p_type, Slot *p_at) {
	struct Pending {
		const TypeRecord *type;
		Slot *at;
	};
	std::vector<Pending> stack;
	const auto release = [&](const TypeRecord &type, Slot *at) {
		if (type.body) {
			if (header(*at)->holds.fetch_sub(1, std::memory_order_acq_rel) != 1) {
				return;
			}
			stack.push_back({ nullptr, at });
		}
		Slot *data = const_cast<Slot *>(type.data(at));
		for (const Part &part : type.case_of(at).parts) {
			if (part.type->holds) {
				stack.push_back({ part.type, data + part.offset });
			}
		}
	};
	release(p_type, p_at);
	while (!stack.empty()) {
		const auto [type, at] = stack.back();
		stack.pop_back();
		if (!type) {
			dispose(header(*at));
		} else if (!type->cases.empty()) {
			release(*type, at);
		} else if (type->drop) {
			type->drop(*type, at);
		}
	}
}

const uint32_t *node_step(const Image &p_image, const uint32_t *pc, Slot *fp) {
	if (*pc == OP_FIELD) {
		std::copy_n(TypeRecord::node_data(fp[pc[2]]) + pc[3], pc[4], fp + pc[1]);
		return pc + 5;
	}
	const TypeRecord &type = p_image.record(pc[2]);
	Slot *at = fp + pc[1];
	if (*pc == OP_NODE) {
		Slot *dst = type.init(at);
		type.mark(type.cases[pc[3]], dst);
		for (uint32_t i = 0; i < pc[4]; i++) {
			dst = std::copy_n(fp + pc[5 + 2 * i], pc[6 + 2 * i], dst);
		}
		return pc + 5 + 2 * pc[4];
	}
	const Slot *src = type.data(at);
	const Case &form = type.case_of(at);
	const auto &parts = form.parts;
	const uint32_t *arm = pc + pc[4 + form.value];
	const uint32_t *binds = arm + 2;
	const bool take = pc[3];
	const bool shared = take && header(*at)->holds.load(std::memory_order_acquire) != 1;
	for (size_t i = 0; i < parts.size(); i++) {
		const Part &part = parts[i];
		Slot *dst = fp + binds[2 * i];
		if (shared && part.type->copy) {
			if (!part.type->copy(*part.type, src + part.offset, dst)) {
				while (i-- > 0) {
					if (parts[i].type->drop) {
						parts[i].type->drop(*parts[i].type, fp + binds[2 * i]);
					}
				}
				drop_node(type, at);
				return nullptr;
			}
		} else {
			std::copy_n(src + part.offset, part.width, dst);
		}
	}
	if (shared) {
		drop_node(type, at);
	} else if (take) {
		type.discard(at);
	}
	return p_image.code.data() + arm[0];
}

} // namespace petrichor::exec
