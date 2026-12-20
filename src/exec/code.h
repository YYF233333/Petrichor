#pragma once

#include "exec/exec.h"

#include <cstdint>

// The executable form of Core-K: one array of 32-bit words per image. An
// instruction is its opcode and then its operands. A slot operand is an index
// into the current frame; a pc operand an index into the image's code. Each
// edge with arguments to its target goes through a JUMP that moves them.
//
//   JUMP     pc
//   JUMP1    pc src dst                    one one-slot move
//   JUMP2    pc s0 d0 s1 d1                two one-slot moves that do not overlap
//   JUMPN    pc n via (src dst width)*n    via: through scratch, as the moves overlap
//   BR       cond pc_true pc_false         case on a bool
//   CASE     scrut width pc0 bind0 pc1 bind1
//            case on a value whose tag follows `width` slots of payload, which
//            the arm of the tag binds unless its bind is NO_SLOT: Empty+A, Ctx
//   FULL     dst src width                 pure Full(src)
//   EMPTY    dst width                     pure Empty()
//   MOVE     dst src width                 pure view(src): the same object
//   ALL      dst n slot*n                  dst and every slot true: a check's reads
//   LOAD     storage dst n (slot width)*n
//   READ     storage dst n (slot width)*n  a check's read: LOAD through StorageFns::read
//   SWAP     storage dst n (slot width)*n new  new: a slot, or NO_SLOT for Empty
//   CALL     entry ok fault stop n (src dst width)*n
//            ok, fault and stop are offsets from the CALL to its arms, or 0:
//            a stop that meets 0 leaves the run STUCK
//   ASK      site payload n (slot width)*n m arm_offset*m
//            one arm per reply of Σ⑤; payload: the slots of the largest reply
//            arm: pc k (dst width)*k
//   PARK     ticket resume_pc resume_bind width stop_pc stop_bind type deep_pc
//            type: what a resume carries; deep_pc: where a wake goes on which
//            the call key's precondition fails, or NO_SLOT
//   END_OK   n (src width)*n h slot*h      h: the hand list of a final exit
//   END_FAULT src h slot*h
//   END_STOP src h slot*h
//   PRIM_x   dst a0 [a1]

namespace petrichor::exec {

enum Op : uint32_t {
	OP_JUMP,
	OP_JUMP1,
	OP_JUMP2,
	OP_JUMPN,
	OP_BR,
	OP_CASE,
	OP_FULL,
	OP_EMPTY,
	OP_MOVE,
	OP_ALL,
	OP_LOAD,
	OP_READ,
	OP_SWAP,
	OP_CALL,
	OP_ASK,
	OP_PARK,
	OP_END_OK,
	OP_END_FAULT,
	OP_END_STOP,
#define PETRICHOR_PRIM(m_name, ...) OP_PRIM_##m_name,
#include "exec/prims.gen.inc"
#undef PETRICHOR_PRIM
	OP_COUNT,
};

constexpr uint32_t NO_SLOT = 0xFFFFFFFF;

// An activation record: the header of a frame, its slots right after it.
struct alignas(8) Frame {
	Frame *caller; // Null for the frame a run starts with.
	const uint32_t *ret; // The caller's CALL.
	const Image *image;
	Thread::Mark below; // The thread's area before this frame, which a frame on the heap leaves alone.
	uint32_t entry;
	uint32_t counted; // Entering it counted a layer.

	Slot *slots() { return reinterpret_cast<Slot *>(this + 1); }
};
static_assert(sizeof(Frame) % sizeof(Slot) == 0, "slots follow the header");
constexpr size_t FRAME_HEADER_SLOTS = sizeof(Frame) / sizeof(Slot);

// Runs from `p_pc` in `p_top`, a frame that `p_base` calls into or `p_base`
// itself, until `p_base` ends, a frame parks (`r_top` at `r_park`) or the run
// waits or is stuck.
Outcome execute(Thread &p_thread, Frame *p_base, Frame *p_top, const uint32_t *p_pc, const uint32_t *&r_park, Frame *&r_top);

} // namespace petrichor::exec
