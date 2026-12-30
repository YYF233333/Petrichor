#pragma once

#include "exec/exec.h"
#include "ops/ops.h"

#include <cstdint>

// The executable form of Core-K: one array of 32-bit words per image. An
// instruction is its opcode and then its operands. A slot operand is an index
// into the current frame; a pc operand an index into the image's code. Each
// edge with arguments to its target goes through a JUMP that moves them.
//
// Except for nodes, a part of a value is the slots it has in the whole: `field`, `borrow`,
// `view`, an arm's payload and the parameters of a block that one edge alone
// enters have no code (Loader::name).
//
//   JUMP     pc
//   JUMP1    pc src dst                    one one-slot move
//   JUMP2    pc s0 d0 s1 d1                two one-slot moves that do not overlap
//   JUMPN    pc n via (src dst width)*n    via: through scratch, as the moves overlap
//   BR       slot pc_other pc_zero         case on a value of two forms, by its tag
//   SWITCH   slot min n pc*n               the pc of the value less the one in the slot min
//   MATCH    slot n (value pc)*n           the pc of the first slot with the value, else the last pc
//   MOVE     dst src width
//   MAKE     dst n (src width)*n           the pieces of a value one after another
//   NODE     dst type case n (src width)*n
//   FIELD    dst src offset width         borrow from a node
//   UNPACK   src type take arm_offset*     as ASK, moving or lending each part
//   ALL      dst n slot*n                  dst and every slot true: a check's reads
//   LOAD     storage dst n (slot width)*n result_type
//   READ     storage dst n (slot width)*n content_width  a check reads content and success
//   SWAP     storage dst n (slot width)*n result_type new  new: a slot, or NO_SLOT for Empty
//   CALL     entry ok fault stop site n (src dst width)*n
//            ok, fault and stop are offsets from the CALL to its arms, or 0:
//            a stop that meets 0 leaves the run STUCK
//            site: where an error is that comes back without a place
//            (Image::sites), or NO_SITE
//   CALLX    extern ok fault stop site n (src width)*n
//            as CALL, into the program of another file (Image::externs)
//   CALLD    slot ok fault stop site n (src width)*n type*n
//            as CALL, into what the class of the receiver, the second value,
//            has in the slot (Image::slots); type: NO_TYPE of what it is lent
//   CALLV    fn ok fault stop site n (src width)*n type
//            as CALL, by the function in the slot fn: the Ctx comes first, and
//            what the function has bound goes behind it; type: the signature
//            that the arguments go by
//   ASK      request payload n (slot width)*n m arm_offset*m fault site
//            one arm per reply of Σ⑤; payload: the slots of the largest reply
//            arm: pc k (dst width)*k
//            fault: the reply that is an error, which `site` is for as in CALL
//   PARK     ticket resume_pc resume_bind width stop_pc stop_bind type deep_pc
//            type: what a resume carries; deep_pc: where a wake goes on which
//            the call key's precondition fails, or NO_SLOT
//   END_OK   n (src width)*n h slot*h      h: the hand list of a final exit
//   END_FAULT src h slot*h
//   END_STOP src h slot*h
//   PRIM_x   dst a0 [a1]
//   APPLY    prim dst n slot*n             a primitive of the host's, on the addresses of the slots

namespace petrichor::exec {

enum Op : uint32_t {
	OP_JUMP,
	OP_JUMP1,
	OP_JUMP2,
	OP_JUMPN,
	OP_BR,
	OP_SWITCH,
	OP_MATCH,
	OP_MOVE,
	OP_MAKE,
	OP_MAKE_SEG,
	OP_ALL,
	OP_LOAD,
	OP_READ,
	OP_SWAP,
	OP_CALL,
	OP_CALLX,
	OP_CALLD,
	OP_CALLV,
	OP_ASK,
	OP_PARK,
	OP_END_OK,
	OP_END_FAULT,
	OP_END_STOP,
	OP_APPLY,
#define PETRICHOR_PRIM(m_name, ...) OP_PRIM_##m_name,
#include "exec/prims.gen.inc"
#undef PETRICHOR_PRIM
	OP_NODE,
	OP_FIELD,
	OP_UNPACK,
	OP_COUNT,
};

constexpr uint32_t NO_SLOT = 0xFFFFFFFF;
constexpr uint32_t MAX_PRIM_ARGS = 16; // Of a primitive of the host's.

// A slot as an argument of a primitive's C function, and its result as a slot,
// by the kinds of exec/prims.gen.inc.
#define PETRICHOR_FROM_INT(m_slot) (m_slot)
#define PETRICHOR_FROM_BOOL(m_slot) (m_slot)
#define PETRICHOR_FROM_FLOAT(m_slot) ops::float_of(m_slot)
#define PETRICHOR_TO_INT(m_value) Slot(m_value)
#define PETRICHOR_TO_BOOL(m_value) Slot(m_value)
#define PETRICHOR_TO_FLOAT(m_value) ops::bits_of(m_value)
// m_at(i) is the slot of operand i.
#define PETRICHOR_CALL_1(m_c, m_result, m_at, m_k0, m_k1, m_k2) PETRICHOR_TO_##m_result(m_c(PETRICHOR_FROM_##m_k0(m_at(0))))
#define PETRICHOR_CALL_2(m_c, m_result, m_at, m_k0, m_k1, m_k2) PETRICHOR_TO_##m_result(m_c(PETRICHOR_FROM_##m_k0(m_at(0)), PETRICHOR_FROM_##m_k1(m_at(1))))
#define PETRICHOR_CALL_3(m_c, m_result, m_at, m_k0, m_k1, m_k2) PETRICHOR_TO_##m_result(m_c(PETRICHOR_FROM_##m_k0(m_at(0)), PETRICHOR_FROM_##m_k1(m_at(1)), PETRICHOR_FROM_##m_k2(m_at(2))))
constexpr uint32_t MAX_PRIM_ARITY = 3;

// An activation record: the header of a frame, its slots right after it.
struct alignas(8) Frame {
	Frame *caller; // Null for the frame a run starts with.
	const uint32_t *ret; // The caller's CALL.
	const Image *image;
	Thread::Mark below; // The thread's area before this frame, which a frame on the heap leaves alone.
	uint32_t entry;
	uint32_t counted; // Entering it counted a layer.
	// Keeps the image where the caller's does not need it, and so does not keep
	// it either: what a dispatch enters. The script can come off its object, and
	// go, while the frame runs.
	std::shared_ptr<const Group> held;

	Slot *slots() { return reinterpret_cast<Slot *>(this + 1); }
};
static_assert(sizeof(Frame) % sizeof(Slot) == 0, "slots follow the header");
constexpr size_t FRAME_HEADER_SLOTS = sizeof(Frame) / sizeof(Slot);

const uint32_t *node_step(const Image &p_image, const uint32_t *p_pc, Slot *p_frame);

// Runs from `p_pc` in `p_base` until that frame ends, parks (at `r_park`),
// waits or is stuck.
Outcome execute(Thread &p_thread, Frame *p_base, const uint32_t *p_pc, const uint32_t *&r_park);

} // namespace petrichor::exec
