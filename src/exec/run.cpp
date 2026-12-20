#include "exec/code.h"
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
	Frame *f = new (p_thread.push(FRAME_HEADER_SLOTS + info.slots)) Frame{ p_caller, p_ret, &p_image, below, p_entry, info.counts };
	copy_in(f->slots() + info.literal_base, info.literals.data(), uint32_t(info.literals.size()));
	p_thread.depth += info.counts;
	return f;
}

void leave(Thread &p_thread, Frame *p_frame) {
	p_thread.depth -= p_frame->counted;
	p_thread.release(p_frame->below);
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

Thread &this_thread() {
	thread_local Thread thread;
	return thread;
}

Outcome execute(Thread &p_thread, Frame *p_base, Frame *p_top, const uint32_t *p_pc, const uint32_t *&r_park, Frame *&r_top) {
	Thread &t = p_thread;
	Frame *f = p_top;
	Slot *fp = f->slots();
	const uint32_t *code = f->image->code.data();
	const uint32_t *pc = p_pc;
	Outcome out;

#ifdef PETRICHOR_EXEC_GOTO
	static const void *const labels[] = {
		&&L_JUMP,
		&&L_JUMP1,
		&&L_JUMP2,
		&&L_JUMPN,
		&&L_BR,
		&&L_CASE,
		&&L_FULL,
		&&L_EMPTY,
		&&L_MOVE,
		&&L_ALL,
		&&L_LOAD,
		&&L_READ,
		&&L_SWAP,
		&&L_CALL,
		&&L_ASK,
		&&L_PARK,
		&&L_END_OK,
		&&L_END_FAULT,
		&&L_END_STOP,
#define PETRICHOR_PRIM(m_name, ...) &&L_PRIM_##m_name,
#include "exec/prims.gen.inc"
#undef PETRICHOR_PRIM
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
	OP(CASE) {
		const uint32_t w = pc[2];
		const uint32_t *arm = pc + (fp[pc[1] + w] ? 5 : 3);
		if (arm[1] != NO_SLOT) {
			copy(fp + arm[1], fp + pc[1], w);
		}
		pc = code + arm[0];
		NEXT();
	}
	OP(FULL) {
		copy(fp + pc[1], fp + pc[2], pc[3]);
		fp[pc[1] + pc[3]] = 1;
		pc += 4;
		NEXT();
	}
	OP(MOVE) {
		copy(fp + pc[1], fp + pc[2], pc[3]);
		pc += 4;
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
	OP(EMPTY) {
		fp[pc[1] + pc[2]] = 0;
		pc += 3;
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
		if (swap) {
			const uint32_t value = pc[4 + 2 * n];
			fns.swap(t, fns.context, key, value == NO_SLOT ? nullptr : fp + value, fp + pc[2]);
		} else {
			(pc[0] == OP_LOAD ? fns.load : fns.read)(t, fns.context, key, fp + pc[2]);
		}
		t.release(mark);
		pc += 4 + 2 * n + swap;
		NEXT();
	}
	OP(CALL) {
		Frame *g = enter(t, f, pc, *f->image, pc[1]);
		Slot *gp = g->slots();
		for (uint32_t i = 0; i < pc[5]; i++) {
			const uint32_t *m = pc + 6 + 3 * i;
			copy(gp + m[1], fp + m[0], m[2]);
		}
		f = g;
		fp = gp;
		code = f->image->code.data();
		pc = code + f->image->entries[f->entry].start;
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
		const uint32_t reply = fn.call(t, fn.context, args, payload);
		if (reply == NO_ANSWER) {
			t.release(mark);
			while (f != p_base) {
				Frame *caller = f->caller;
				leave(t, f);
				f = caller;
			}
			out.status = Outcome::WAITING;
			return out;
		}
		const uint32_t *arm = pc + pc[4 + 2 * n + 1 + reply];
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
		r_top = f;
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
				out.values.push_back(fp[pc[1]]);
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
			while (f != p_base) {
				caller = f->caller;
				leave(t, f);
				f = caller;
			}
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

#define PETRICHOR_PRIM(m_name, m_c, m_arity, ...) \
	OP(PRIM_##m_name) { \
		PETRICHOR_PRIM_##m_arity(m_c); \
		pc += 2 + m_arity; \
		NEXT(); \
	}
#define PETRICHOR_PRIM_1(m_c) fp[pc[1]] = Slot(m_c(fp[pc[2]]))
#define PETRICHOR_PRIM_2(m_c) fp[pc[1]] = Slot(m_c(fp[pc[2]], fp[pc[3]]))
#include "exec/prims.gen.inc"
#undef PETRICHOR_PRIM

#ifndef PETRICHOR_EXEC_GOTO
}
}
#endif
return out;
}

Outcome run_sync(Thread &p_thread, const Image &p_image, uint32_t p_entry, const Slot *p_args) {
	const EntryInfo &info = p_image.entries[p_entry];
	Frame *f = enter(p_thread, nullptr, nullptr, p_image, p_entry);
	for (size_t i = 0; i < info.param_slots.size(); i++) {
		copy_in(f->slots() + info.param_slots[i], p_args, info.param_widths[i]);
		p_args += info.param_widths[i];
	}
	const uint32_t *park = nullptr;
	Frame *top = nullptr;
	Outcome out = execute(p_thread, f, f, p_image.code.data() + info.start, park, top);
	if (out.status == Outcome::PARKED) {
		for (Frame *g = top; g != f; g = g->caller) {
			p_thread.depth -= g->counted;
		}
		out = Outcome();
		out.status = Outcome::STUCK;
	}
	leave(p_thread, f);
	return out;
}

struct Task::Saved {
	Frame header;
	std::vector<Slot> slots;
};

Task::Task() = default;

std::unique_ptr<Task> Task::make(std::shared_ptr<const Image> p_image, uint32_t p_entry, const Slot *p_args) {
	std::unique_ptr<Task> task(new Task());
	const EntryInfo &info = p_image->entries[p_entry];
	task->memory = std::make_unique<Slot[]>(FRAME_HEADER_SLOTS + info.slots);
	task->frame = new (task->memory.get()) Frame{ nullptr, nullptr, p_image.get(), { nullptr, 0 }, p_entry, info.counts };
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

// A task gives up its layers while it sleeps (spec §4.1.3): when it parks in a
// call, the frames from its own up to the parked one move off the thread's
// area, which the thread goes on to use.
Outcome Task::run(Thread &p_thread, Frame *p_top, const uint32_t *p_pc) {
	p_thread.depth += frame->counted;
	park = nullptr;
	Frame *top = nullptr;
	Outcome out = execute(p_thread, frame, p_top, p_pc, park, top);
	if (out.status == Outcome::PARKED && top != frame) {
		std::vector<Frame *> chain;
		for (Frame *g = top; g != frame; g = g->caller) {
			chain.push_back(g);
		}
		std::reverse(chain.begin(), chain.end());
		for (Frame *g : chain) {
			const Slot *slots = g->slots();
			saved.push_back({ *g, std::vector<Slot>(slots, slots + g->image->entries[g->entry].slots) });
			p_thread.depth -= g->counted;
		}
		p_thread.release(chain.front()->below);
	}
	p_thread.depth -= frame->counted;
	return out;
}

// The frames it parked in, back on the thread's area: the frame of the park.
Frame *Task::restore(Thread &p_thread) {
	Frame *top = frame;
	for (const Saved &s : saved) {
		const Thread::Mark below = p_thread.mark();
		Frame *g = new (p_thread.push(FRAME_HEADER_SLOTS + s.slots.size())) Frame(s.header);
		g->caller = top;
		g->below = below;
		copy_in(g->slots(), s.slots.data(), uint32_t(s.slots.size()));
		p_thread.depth += g->counted;
		top = g;
	}
	saved.clear();
	return top;
}

Outcome Task::start(Thread &p_thread) {
	return run(p_thread, frame, held->code.data() + held->entries[entry].start);
}

bool Image::call_pres_hold(Thread &p_thread) const {
	for (const CallPre &pre : call_pres) {
		Slot values[2] = { 0, 0 };
		for (size_t i = 0; i < pre.leaves.size(); i++) {
			const CallPre::Leaf &leaf = pre.leaves[i];
			if (leaf.storage == NO_FORM) {
				values[i] = leaf.value;
				continue;
			}
			Slot read[2]; // One slot of content, and its tag.
			const StorageFns &fns = storages[leaf.storage];
			fns.read(p_thread, fns.context, leaf.locators.data(), read);
			if (!read[1]) {
				return false;
			}
			values[i] = read[0];
		}
		if (!(pre.prim ? pre.prim(values[0], values[1]) : values[0])) {
			return false;
		}
	}
	return true;
}

// A wake enters a layer again, so it first checks the call key's
// preconditions on the store, before the task's frames count; where they fail
// it takes the park's deep arm (spec §8.2.3 第 5 点), which only a program
// that no checker admitted lacks.
Outcome Task::resume(Thread &p_thread, const Slot *p_value) {
	const uint32_t *at = park;
	if (!held->call_pres_hold(p_thread)) {
		if (at[8] == NO_SLOT) {
			saved.clear();
			park = nullptr;
			Outcome out;
			out.status = Outcome::STUCK;
			return out;
		}
		return run(p_thread, restore(p_thread), held->code.data() + at[8]);
	}
	Frame *top = restore(p_thread);
	copy_in(top->slots() + at[3], p_value, at[4]);
	return run(p_thread, top, held->code.data() + at[2]);
}

Outcome Task::stop(Thread &p_thread, Slot p_reason) {
	const uint32_t *at = park;
	Frame *top = restore(p_thread);
	top->slots()[at[6]] = p_reason;
	return run(p_thread, top, held->code.data() + at[5]);
}

} // namespace petrichor::exec
