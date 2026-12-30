#include "exec/code.h"
#include "exec/domain.h"
#include "exec/function.h"
#include "ops/prims.gen.h"

#include <algorithm>
#include <cstring>
#include <new>

// The dispatch loop. Each handler is written once: with GCC and clang the loop
// jumps from handler to handler through a table of label addresses, otherwise
// (or with PETRICHOR_EXEC_SWITCH) through a switch.

#if (defined(__GNUC__) || defined(__clang__)) && !defined(PETRICHOR_EXEC_SWITCH)
#define PETRICHOR_EXEC_GOTO
#endif

namespace petrichor::exec {

namespace {

constexpr size_t CHUNK_SLOTS = size_t(1) << 15;

// Both pointers lie in a frame or the thread's area, so neither is null.
inline void copy(Slot *p_dst, const Slot *p_src, uint32_t p_slots) {
	std::memcpy(p_dst, p_src, size_t(p_slots) * SLOT_BYTES);
}

// From an entry's literals or a host's arguments or value, whose pointer is
// null when there is nothing (std::vector::data() of an empty vector), which
// memcpy may not take even for no bytes.
inline void copy_in(Slot *p_dst, const Slot *p_src, uint32_t p_slots) {
	if (p_slots != 0) {
		copy(p_dst, p_src, p_slots);
	}
}

Frame *enter(Thread &p_thread, Frame *p_caller, const uint32_t *p_ret, const Image &p_image, uint32_t p_entry) {
	const EntryInfo &info = p_image.entries[p_entry];
	const Thread::Mark below = p_thread.mark();
	Frame *f = new (p_thread.push(FRAME_HEADER_SLOTS + info.slots)) Frame{ p_caller, p_ret, &p_image, below, p_entry, info.counts, {} };
	copy_in(f->slots() + info.literal_base, info.literals.data(), uint32_t(info.literals.size()));
	p_thread.depth += info.counts;
	return f;
}

// Nothing of the frame is looked at any more: the last hold of a program lets go of what its
// static variables hold, which can run code on this thread.
void leave(Thread &p_thread, Frame *p_frame) {
	const std::shared_ptr<const Group> held = std::move(p_frame->held);
	p_thread.depth -= p_frame->counted;
	p_thread.release(p_frame->below);
}

// Leaves the frames above the one that the run starts with.
void leave_all(Thread &p_thread, Frame *p_frame, const Frame *p_base) {
	while (p_frame != p_base) {
		Frame *caller = p_frame->caller;
		leave(p_thread, p_frame);
		p_frame = caller;
	}
}

// What the thread's run raises goes to a list of its own while this is there. Behind it the
// request goes on in which the run was.
class Raising {
	Thread &thread;
	std::vector<Raised> *const outer;
	const Place *const within;
	const Frame *const asker;
	const uint32_t *const asked;

public:
	Raising(Thread &p_thread, std::vector<Raised> &r_raised, const Place *p_within = nullptr) :
			thread(p_thread), outer(p_thread.raised), within(p_thread.within), asker(p_thread.asker), asked(p_thread.asked) {
		p_thread.raised = &r_raised;
		p_thread.within = p_within;
		p_thread.asker = nullptr;
		p_thread.asked = nullptr;
	}
	~Raising() {
		thread.raised = outer;
		thread.within = within;
		thread.asker = asker;
		thread.asked = asked;
	}
	Raising(const Raising &) = delete;
	Raising &operator=(const Raising &) = delete;
};

// The place of a step of the frame. Where no source writes the step, that of the nearest call on the
// way out that the source writes, or of the step that needs the run. Without one it is the nearest
// declaration.
const Place *place_of(const Thread &p_thread, const Frame *p_frame, uint32_t p_site) {
	const Place *declared = nullptr;
	while (true) {
		const Place *at = p_site == NO_SITE ? nullptr : &p_frame->image->sites[p_site];
		if (at && !at->declares) {
			return at;
		}
		declared = declared ? declared : at;
		if (!p_frame->caller) {
			break;
		}
		p_site = p_frame->ret[5];
		p_frame = p_frame->caller;
	}
	const Place *within = p_thread.within;
	return within && (!declared || !within->declares) ? within : declared;
}

// The number of the reply of a request that fails, and the site of that.
const uint32_t *failure_of(const uint32_t *p_ask) {
	const uint32_t *arms = p_ask + 4 + 2 * p_ask[3];
	return arms + 1 + arms[0];
}

void hand_over(const uint32_t *p_hand, Slot *p_fp, Outcome &r_outcome) {
	for (uint32_t i = 0; i < p_hand[0]; i++) {
		const uint32_t *h = p_hand + 1 + 3 * i;
		r_outcome.hand.push_back({ h[2], std::vector<Slot>(p_fp + h[0], p_fp + h[0] + h[1]) });
	}
}

} // namespace

Thread::Thread() = default;
Thread::~Thread() = default;

Slot *Thread::push(size_t p_slots) {
	if (top == nullptr || size_t(end - top) < p_slots) {
		const size_t next = top == nullptr ? 0 : current + 1;
		if (next >= chunks.size() || chunks[next].size < p_slots) {
			const size_t size = std::max(CHUNK_SLOTS, p_slots);
			Chunk chunk{ std::make_unique<Slot[]>(size), size };
			if (next < chunks.size()) {
				chunks[next] = std::move(chunk);
			} else {
				chunks.push_back(std::move(chunk));
			}
		}
		current = next;
		top = chunks[current].slots.get();
		end = top + chunks[current].size;
	}
	Slot *out = top;
	top += p_slots;
	return out;
}

void Thread::release(Mark p_mark) {
	current = p_mark.chunk;
	top = p_mark.top;
	end = top == nullptr ? nullptr : chunks[current].slots.get() + chunks[current].size;
}

static Slot record(std::vector<Raised> &r_raised, Slot p_fault, Raised p_at) {
	static thread_local uint64_t next = 1;
	if (!p_at.order) {
		p_at.order = next++;
	}
	r_raised.push_back(std::move(p_at));
	return (p_fault & ~Slot(NO_SITE)) | Slot(r_raised.size() - 1);
}

Slot Thread::raise(Slot p_fault, Raised p_at) {
	return record(*raised, p_fault, std::move(p_at));
}

const Place *Thread::asking() const {
	return asker ? place_of(*this, asker, failure_of(asked)[1]) : nullptr;
}

Slot Task::forward(Slot p_fault, const Raised &p_at) {
	return record(raised, p_fault, p_at);
}

Thread &this_thread() {
	thread_local Thread thread;
	return thread;
}

EntryRef dispatched(const Image &p_image, const std::string *p_slot, const BindingRef &p_receiver, std::shared_ptr<const Group> &r_held, EntryRef *r_function) {
	const std::shared_ptr<const Class> cls = p_image.class_of ? p_image.class_of(p_receiver) : nullptr;
	if (!cls) {
		return {};
	}
	const auto found = cls->dispatch.find(p_slot);
	if (found == cls->dispatch.end()) {
		return {};
	}
	if (const Image &of = *found->second.image; of.group != p_image.group) {
		r_held = of.held_by.lock();
	}
	if (r_function) {
		const auto other = cls->functions.find(p_slot);
		*r_function = (other == cls->functions.end() ? found : other)->second;
	}
	return found->second;
}

Outcome execute(Thread &p_thread, Frame *p_base, const uint32_t *p_pc, const uint32_t *&r_park) {
	Thread &t = p_thread;
	Frame *f = p_base;
	Slot *fp = f->slots();
	const uint32_t *code = f->image->code.data();
	const uint32_t *pc = p_pc;
	Outcome out;
	std::shared_ptr<const Group> held; // Of what a call enters, until its frame has it.

	const auto failed = [&](Slot p_fault, uint32_t p_site) {
		if (uint32_t(p_fault) == NO_SITE) {
			p_fault = t.raise(p_fault, {});
		}
		if (uint32_t(p_fault) >= t.raised->size()) {
			return p_fault; // A test host's opaque Fault.
		}
		Raised &at = (*t.raised)[uint32_t(p_fault)];
		if (!at.place || (at.place->declares && !at.reported)) {
			const Place *place = place_of(t, f, p_site);
			if (place && (!at.place || !place->declares)) {
				at.image = place->image->hold();
				at.place = place;
			}
		}
		p_base->image->group->domain->on_fault({ p_base->image, p_base->entry }, p_fault, at);
		return p_fault;
	};

#ifdef PETRICHOR_EXEC_GOTO
	static const void *const labels[] = {
		&&L_JUMP,
		&&L_JUMP1,
		&&L_JUMP2,
		&&L_JUMPN,
		&&L_BR,
		&&L_SWITCH,
		&&L_MATCH,
		&&L_MOVE,
		&&L_MAKE,
		&&L_MAKE_SEG,
		&&L_ALL,
		&&L_LOAD,
		&&L_READ,
		&&L_SWAP,
		&&L_CALL,
		&&L_CALLX,
		&&L_CALLD,
		&&L_CALLV,
		&&L_ASK,
		&&L_PARK,
		&&L_END_OK,
		&&L_END_FAULT,
		&&L_END_STOP,
		&&L_APPLY,
#define PETRICHOR_PRIM(m_name, ...) &&L_PRIM_##m_name,
#include "exec/prims.gen.inc"
#undef PETRICHOR_PRIM
		&&L_NODE,
		&&L_FIELD,
		&&L_UNPACK,
	};
	static_assert(sizeof(labels) / sizeof(labels[0]) == OP_COUNT, "a label for each opcode");
#define NEXT() goto *labels[*pc]
#define OP(m_op) L_##m_op:
	NEXT();
#else
#define NEXT() continue
#define OP(m_op) case OP_##m_op:
	for (;;) {
		switch (*pc) {
#endif

	OP(JUMP) {
		pc = code + pc[1];
		NEXT();
	}
	OP(JUMP1) {
		fp[pc[3]] = fp[pc[2]];
		pc = code + pc[1];
		NEXT();
	}
	OP(JUMP2) {
		fp[pc[3]] = fp[pc[2]];
		fp[pc[5]] = fp[pc[4]];
		pc = code + pc[1];
		NEXT();
	}
	OP(JUMPN) {
		const uint32_t n = pc[2];
		const uint32_t *m = pc + 4;
		if (pc[3]) {
			uint32_t total = 0;
			for (uint32_t i = 0; i < n; i++) {
				total += m[3 * i + 2];
			}
			const Thread::Mark mark = t.mark();
			Slot *scratch = t.push(total);
			for (uint32_t i = 0, at = 0; i < n; at += m[3 * i + 2], i++) {
				copy(scratch + at, fp + m[3 * i], m[3 * i + 2]);
			}
			for (uint32_t i = 0, at = 0; i < n; at += m[3 * i + 2], i++) {
				copy(fp + m[3 * i + 1], scratch + at, m[3 * i + 2]);
			}
			t.release(mark);
		} else {
			for (uint32_t i = 0; i < n; i++) {
				copy(fp + m[3 * i + 1], fp + m[3 * i], m[3 * i + 2]);
			}
		}
		pc = code + pc[1];
		NEXT();
	}
	OP(BR) {
		pc = code + (fp[pc[1]] ? pc[2] : pc[3]);
		NEXT();
	}
	OP(SWITCH) {
		pc = code + pc[4 + (fp[pc[1]] - fp[pc[2]])];
		NEXT();
	}
	OP(MATCH) {
		const uint32_t *m = pc + 3;
		for (const uint32_t *last = m + 2 * (pc[2] - 1); m != last && fp[m[0]] != fp[pc[1]];) {
			m += 2;
		}
		pc = code + m[1];
		NEXT();
	}
	OP(MOVE) {
		copy(fp + pc[1], fp + pc[2], pc[3]);
		pc += 4;
		NEXT();
	}
	OP(MAKE) {
		Slot *dst = fp + pc[1];
		const uint32_t n = pc[2];
		for (uint32_t i = 0; i < n; i++) {
			copy(dst, fp + pc[3 + 2 * i], pc[4 + 2 * i]);
			dst += pc[4 + 2 * i];
		}
		pc += 3 + 2 * n;
		NEXT();
	}
	OP(MAKE_SEG) {
		const TypeRecord &elem = *f->image->record(pc[2]).args[0];
		const uint32_t n = pc[3];
		if (n == 0) {
			fp[pc[1]] = 0;
		} else {
			const uint32_t w = elem.width;
			auto *seg = new Seg{ &elem, n, std::vector<Slot>(size_t(n) * w) };
			for (uint32_t i = 0; i < n; i++) {
				copy_in(seg->slots.data() + size_t(i) * w, fp + pc[4 + i], w);
			}
			fp[pc[1]] = Slot(uintptr_t(seg));
		}
		pc += 4 + n;
		NEXT();
	}
	OP(ALL) {
		Slot all = fp[pc[1]];
		for (uint32_t i = 0; i < pc[2]; i++) {
			all = all && fp[pc[3 + i]];
		}
		fp[pc[1]] = all;
		pc += 3 + pc[2];
		NEXT();
	}
	OP(LOAD)
	OP(READ)
	OP(SWAP) {
		const bool swap = pc[0] == OP_SWAP;
		const StorageFns &fns = f->image->storages[pc[1]];
		const uint32_t n = pc[3];
		uint32_t total = 0;
		for (uint32_t i = 0; i < n; i++) {
			total += pc[5 + 2 * i];
		}
		const Thread::Mark mark = t.mark();
		Slot *key = t.push(total);
		for (uint32_t i = 0, at = 0; i < n; at += pc[5 + 2 * i], i++) {
			copy(key + at, fp + pc[4 + 2 * i], pc[5 + 2 * i]);
		}
		Slot *out = fp + pc[2];
		const uint32_t layout = pc[4 + 2 * n];
		bool present;
		if (swap) {
			const uint32_t value = pc[5 + 2 * n];
			present = fns.swap(t, fns.context, key, value == NO_SLOT ? nullptr : fp + value, out);
		} else {
			present = (pc[0] == OP_LOAD ? fns.load : fns.read)(t, fns.context, key, out);
		}
		if (pc[0] == OP_READ) {
			// A check consumes a separate success bit even for compact sums.
			if (!present) {
				std::fill_n(out, layout, Slot(0));
			}
			out[layout] = present;
		} else {
			const TypeRecord &sum = f->image->record(layout);
			sum.mark(sum.cases[present ? 1 : 0], out);
		}
		t.release(mark);
		pc += 5 + 2 * n + swap;
		NEXT();
	}
	OP(CALL) {
		Frame *g = enter(t, f, pc, *f->image, pc[1]);
		Slot *gp = g->slots();
		for (uint32_t i = 0; i < pc[6]; i++) {
			const uint32_t *m = pc + 7 + 3 * i;
			copy(gp + m[1], fp + m[0], m[2]);
		}
		f = g;
		fp = gp;
		code = f->image->code.data();
		pc = code + f->image->entries[f->entry].start;
		NEXT();
	}
	OP(CALLX)
	OP(CALLD)
	OP(CALLV) {
		// The Ctx, what a function has bound, then the other arguments, each to
		// its parameter.
		EntryRef to;
		size_t bound = 0;
		size_t self_slot = 0;
		Slot fn_slot = 0;
		const Slot *from = nullptr;
		size_t given = pc[6];
		const TypeRecord *as = nullptr, *own = nullptr;
		if (pc[0] == OP_CALLX) {
			to = f->image->externs[pc[1]];
		} else if (pc[0] == OP_CALLD) {
			const Slot *receiver = fp + pc[9];
			to = dispatched(*f->image, f->image->slots[pc[1]], { receiver[0], receiver[1] }, held);
		} else {
			fn_slot = fp[pc[1]];
			const Function &fn = function_of(fn_slot);
			to = fn.target;
			self_slot = size_t(fn.site->self);
			bound = fn.site->bound.size();
			from = fn.bound.data();
			as = &f->image->record(pc[7 + 2 * given]);
			own = fn.site->optional;
			if (to && to.image->group != f->image->group) {
				held = to.image->held_by.lock();
			}
		}
		if (!to && pc[0] == OP_CALLD && pc[3] && f->image->binding_ended) {
			const Slot ended = failed(f->image->binding_ended, pc[5]);
			for (size_t i = given; i-- > 0;) {
				const k::TyId id = pc[7 + 2 * given + i];
				if (id == NO_TYPE) {
					continue;
				}
				const TypeRecord &type = f->image->record(id);
				if (type.drop) {
					type.drop(type, fp + pc[7 + 2 * i]);
				}
			}
			const uint32_t *arm = pc + pc[3];
			fp[arm[2]] = ended;
			pc = code + arm[0];
			NEXT();
		}
		if (!to) {
			leave_all(t, f, p_base);
			out.status = Outcome::STUCK;
			return out;
		}
		const EntryInfo &callee = to.info();
		Frame *g = enter(t, f, pc, *to.image, to.entry);
		g->held = std::move(held);
		Slot *gp = g->slots();
		if (self_slot) {
			gp[callee.param_slots[1]] = fn_slot;
		}
		for (size_t i = 0; i < bound; i++) {
			copy_in(gp + callee.param_slots[1 + self_slot + i], from, callee.param_widths[1 + self_slot + i]);
			from += callee.param_widths[1 + self_slot + i];
		}
		if (own && own != as) {
			std::vector<Slot> args;
			for (size_t i = 1; i < given; i++) {
				const Slot *arg = fp + pc[7 + 2 * i];
				args.insert(args.end(), arg, arg + pc[8 + 2 * i]);
			}
			regroup(*as, *own, args.data(), gp + callee.param_slots[1 + self_slot + bound]);
			given = 1;
		}
		for (size_t i = 0; i < given; i++) {
			copy(gp + callee.param_slots[i ? i + self_slot + bound : 0], fp + pc[7 + 2 * i], pc[8 + 2 * i]);
		}
		f = g;
		fp = gp;
		code = f->image->code.data();
		pc = code + callee.start;
		NEXT();
	}
	OP(ASK) {
		const RequestFn &fn = f->image->asks[pc[1]];
		const uint32_t n = pc[3];
		uint32_t total = 0;
		for (uint32_t i = 0; i < n; i++) {
			total += pc[5 + 2 * i];
		}
		// Above the frame, where a reentrant run pushes its own frames.
		const Thread::Mark mark = t.mark();
		Slot *args = t.push(total + pc[2]);
		for (uint32_t i = 0, at = 0; i < n; at += pc[5 + 2 * i], i++) {
			copy(args + at, fp + pc[4 + 2 * i], pc[5 + 2 * i]);
		}
		Slot *payload = args + total;
		t.asker = f;
		t.asked = pc;
		const uint32_t reply = fn.call(t, fn.context, args, payload);
		if (reply == NO_ANSWER) {
			t.release(mark);
			leave_all(t, f, p_base);
			out.status = Outcome::WAITING;
			return out;
		}
		if (const uint32_t *failure = failure_of(pc); reply == failure[0]) {
			payload[0] = failed(payload[0], failure[1]);
		}
		const uint32_t *arm = pc + pc[5 + 2 * n + reply];
		for (uint32_t i = 0; i < arm[1]; i++) {
			copy(fp + arm[2 + 2 * i], payload, arm[3 + 2 * i]);
			payload += arm[3 + 2 * i];
		}
		t.release(mark);
		pc = code + arm[0];
		NEXT();
	}
	OP(PARK) {
		r_park = pc;
		out.status = Outcome::PARKED;
		out.ticket = fp[pc[1]];
		return out;
	}
	OP(END_OK)
	OP(END_FAULT)
	OP(END_STOP) {
		const Op op = Op(pc[0]);
		const uint32_t *hand;
		if (f == p_base) {
			if (op == OP_END_OK) {
				for (uint32_t i = 0; i < pc[1]; i++) {
					out.values.insert(out.values.end(), fp + pc[2 + 2 * i], fp + pc[2 + 2 * i] + pc[3 + 2 * i]);
				}
				hand = pc + 2 + 2 * pc[1];
			} else {
				const Slot why = fp[pc[1]];
				out.values.push_back(why);
				if (op == OP_END_FAULT && uint32_t(why) < t.raised->size()) {
					out.at = (*t.raised)[uint32_t(why)];
				}
				hand = pc + 2;
			}
			out.exit = op == OP_END_OK ? k::ExitKind::OK : (op == OP_END_FAULT ? k::ExitKind::FAULT : k::ExitKind::STOP);
			hand_over(hand, fp, out);
			return out;
		}
		Frame *caller = f->caller;
		const uint32_t *call = f->ret;
		Slot *cp = caller->slots();
		if (call[2 + (op - OP_END_OK)] == 0) {
			// A stop, where the call has no stop arm.
			leave_all(t, f, p_base);
			out.status = Outcome::STUCK;
			return out;
		}
		const uint32_t *arm = call + call[2 + (op - OP_END_OK)];
		if (op == OP_END_OK) {
			for (uint32_t i = 0; i < pc[1]; i++) {
				copy(cp + arm[2 + 2 * i], fp + pc[2 + 2 * i], pc[3 + 2 * i]);
			}
		} else {
			cp[arm[2]] = fp[pc[1]];
		}
		leave(t, f);
		f = caller;
		fp = cp;
		code = f->image->code.data();
		pc = code + arm[0];
		NEXT();
	}

	OP(APPLY) {
		const PrimFn &fn = f->image->prims[pc[1]];
		const uint32_t n = pc[3];
		const void *args[MAX_PRIM_ARGS];
		for (uint32_t i = 0; i < n; i++) {
			args[i] = fp + pc[4 + i];
		}
		fn.call(fn.context, args, fp + pc[2]);
		pc += 4 + n;
		NEXT();
	}

#define PETRICHOR_OPERAND(m_i) fp[pc[2 + m_i]]
#define PETRICHOR_PRIM(m_name, m_c, m_arity, m_result, m_k0, m_k1, m_k2) \
	OP(PRIM_##m_name) { \
		fp[pc[1]] = PETRICHOR_CALL_##m_arity(m_c, m_result, PETRICHOR_OPERAND, m_k0, m_k1, m_k2); \
		pc += 2 + m_arity; \
		NEXT(); \
	}
#include "exec/prims.gen.inc"
#undef PETRICHOR_PRIM
#undef PETRICHOR_OPERAND

	OP(NODE)
	OP(FIELD)
	OP(UNPACK) {
		pc = node_step(*f->image, pc, fp);
		if (!pc) {
			leave_all(t, f, p_base);
			out.status = Outcome::STUCK;
			return out;
		}
		NEXT();
	}

#ifndef PETRICHOR_EXEC_GOTO
}
}
#endif
return out;
}

Outcome run_sync(Thread &p_thread, const Image &p_image, uint32_t p_entry, const Slot *p_args, const Place *p_within) {
	const EntryInfo &info = p_image.entries[p_entry];
	std::vector<Raised> raised;
	const Raising raising(p_thread, raised, p_within);
	Frame *f = enter(p_thread, nullptr, nullptr, p_image, p_entry);
	for (size_t i = 0; i < info.param_slots.size(); i++) {
		copy_in(f->slots() + info.param_slots[i], p_args, info.param_widths[i]);
		p_args += info.param_widths[i];
	}
	const uint32_t *park = nullptr;
	Outcome out = execute(p_thread, f, p_image.code.data() + info.start, park);
	if (out.status == Outcome::PARKED) {
		out = Outcome();
		out.status = Outcome::STUCK;
	}
	leave(p_thread, f);
	return out;
}

std::unique_ptr<Task> Task::make(std::shared_ptr<const Image> p_image, uint32_t p_entry, const Slot *p_args) {
	std::unique_ptr<Task> task(new Task());
	const EntryInfo &info = p_image->entries[p_entry];
	task->memory = std::make_unique<Slot[]>(FRAME_HEADER_SLOTS + info.slots);
	task->frame = new (task->memory.get()) Frame{ nullptr, nullptr, p_image.get(), { nullptr, 0 }, p_entry, info.counts, {} };
	Slot *fp = task->frame->slots();
	copy_in(fp + info.literal_base, info.literals.data(), uint32_t(info.literals.size()));
	for (size_t i = 0; i < info.param_slots.size(); i++) {
		copy_in(fp + info.param_slots[i], p_args, info.param_widths[i]);
		p_args += info.param_widths[i];
	}
	task->entry = p_entry;
	task->held = std::move(p_image);
	return task;
}

Task::~Task() = default;

// A task gives up its layer while it sleeps (spec §4.1.3).
Outcome Task::run(Thread &p_thread, const uint32_t *p_pc) {
	const Raising raising(p_thread, raised);
	p_thread.depth += frame->counted;
	park = nullptr;
	Outcome out = execute(p_thread, frame, p_pc, park);
	p_thread.depth -= frame->counted;
	return out;
}

Outcome Task::start(Thread &p_thread) {
	return run(p_thread, held->code.data() + held->entries[entry].start);
}

bool Image::call_pres_hold(Thread &p_thread) const {
	for (const CallPre &pre : call_pres) {
		Slot values[MAX_PRIM_ARITY] = {};
		for (size_t i = 0; i < pre.leaves.size(); i++) {
			const CallPre::Leaf &leaf = pre.leaves[i];
			if (leaf.storage == NO_FORM) {
				values[i] = leaf.value;
				continue;
			}
			const StorageFns &fns = storages[leaf.storage];
			if (!fns.read(p_thread, fns.context, leaf.locators.data(), &values[i])) {
				return false;
			}
		}
		if (!(pre.prim ? pre.prim(values) : values[0])) {
			return false;
		}
	}
	return true;
}

// A wake enters a layer again, so it first checks the call key's
// preconditions on the store, before the task's frame counts; where they fail
// it takes the park's deep arm (spec §8.2.3 第 5 点), which only a program
// that no checker admitted lacks.
Outcome Task::resume(Thread &p_thread, const Slot *p_value, bool *r_received) {
	const uint32_t *at = park;
	const bool enters = held->call_pres_hold(p_thread);
	if (r_received) {
		*r_received = enters;
	}
	if (!enters) {
		if (at[8] == NO_SLOT) {
			park = nullptr;
			Outcome out;
			out.status = Outcome::STUCK;
			return out;
		}
		return run(p_thread, held->code.data() + at[8]);
	}
	copy_in(frame->slots() + at[3], p_value, at[4]);
	return run(p_thread, held->code.data() + at[2]);
}

Outcome Task::stop(Thread &p_thread, Slot p_reason) {
	const uint32_t *at = park;
	frame->slots()[at[6]] = p_reason;
	return run(p_thread, held->code.data() + at[5]);
}

} // namespace petrichor::exec
