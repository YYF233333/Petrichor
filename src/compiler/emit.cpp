#include "compiler/ir.h"

#include <algorithm>
#include <cstring>

namespace petrichor::compiler::ir {

using bytecode::Op;
using bytecode::ValueType;

namespace {

// Each register an instruction names, and whether the operand may be a place
// (the verify schema's 'p').
template <typename Visit>
void each_register(const Instr &p_instr, Visit p_visit) {
	const char *places = bytecode::op_verify_schema(p_instr.op);
	places += *places == '@' ? 1 : 0;
	const size_t marked = std::strlen(places);
	const auto place_at = [&](size_t p_operand) { return p_operand < marked && places[p_operand] == 'p'; };
	if (bytecode::operand_count(p_instr.op) < 0) {
		p_visit(p_instr.dst, false);
		p_visit(p_instr.base, place_at(2));
		for (uint32_t arg : p_instr.args) {
			p_visit(arg, false);
		}
		return;
	}
	const char *operands = bytecode::op_emit_schema(p_instr.op);
	for (size_t i = 0; operands[i]; i++) {
		if (operands[i] == 'D' || operands[i] == 'd') {
			p_visit(p_instr.dst, place_at(i));
		} else if (operands[i] == 'A') {
			p_visit(p_instr.a, place_at(i));
		} else if (operands[i] == 'B') {
			p_visit(p_instr.b, place_at(i));
		}
	}
}

// A value that copies share, whose changes reach every copy.
bool is_shared(ValueType p_type) {
	return p_type == ValueType::Array || p_type == ValueType::Dictionary || bytecode::packed_element(p_type) != ValueType::Void;
}

std::vector<uint32_t> successors(const Block &p_block) {
	switch (p_block.terminator) {
		case Terminator::Jump:
			return { p_block.target };
		case Terminator::Branch:
		case Terminator::Iterate:
			return { p_block.target, p_block.else_target };
		default:
			return {};
	}
}

} // namespace

// A load of a member, a static variable or another object's member into a
// temporary goes, and its uses take the place itself, when the copy and the
// place would hold the same from the load to the last use, or to the clear
// that releases a copy holding references (spec §6.8): what comes between
// neither runs user code nor suspends (opcodes.h) nor writes the place, and
// nothing that can fail comes before the first use, which then checks the
// place as the load did. A value that copies do not share is changed in the
// place only by the instruction just before its write back. Across blocks,
// only in a loop that the load jumps straight into, which reads the place.
// Another object may be self, so a member of self that is written also
// writes the place; writing or clearing the object's slot overwrites an
// object, which counts as running code (o, u).
void use_places(Function &r_function, const bytecode::Module &p_module) {
	std::vector<Block> &blocks = r_function.blocks;
	const auto root = [&](uint32_t p_reg) {
		const auto view = r_function.views.find(p_reg);
		return view == r_function.views.end() ? p_reg : view->second.root;
	};
	const auto storage = [&](uint32_t p_reg) { return bytecode::storage_of(p_module.types, r_function.regs[p_reg].type); };
	const auto runs_code = [&](const Instr &p_instr) {
		// Narrowed by the operands as the virtual machine narrows them (opcodes.h).
		bool user = bytecode::op_has_effect(p_instr.op, 'u');
		if (p_instr.op == Op::CONSTRUCT) {
			user = bytecode::runs_code(p_module.constructors[p_instr.imm]);
		} else if (p_instr.op == Op::CALL_BUILTIN) {
			user = bytecode::runs_code(p_module.builtin_methods[p_instr.imm]);
		} else if (p_instr.op == Op::SET_INDEX) {
			// Only as it replaces an element of a type that holds references.
			const bytecode::TypeDesc &base = p_module.types[r_function.regs[p_instr.dst].type];
			const bool typed = base.kind == bytecode::TypeKind::Array || base.kind == bytecode::TypeKind::Dictionary;
			const ValueType kept = storage(p_instr.dst);
			user = typed ? bytecode::holds_references(p_module.types, base.element) : kept == ValueType::Array || kept == ValueType::Dictionary;
		}
		return user || bytecode::op_has_effect(p_instr.op, 's') ||
				(bytecode::op_has_effect(p_instr.op, 'o') && p_instr.dst != NO_REG && bytecode::holds_references(p_module.types, r_function.regs[p_instr.dst].type));
	};
	const auto may_fail = [](const Instr &p_instr) { return bytecode::op_has_effect(p_instr.op, 'e'); };
	const auto stores = [](const Instr &p_instr, bytecode::Space p_space) {
		if (p_space == bytecode::Space::Static) {
			return p_instr.op == Op::STORE_STATIC || p_instr.op == Op::INIT_STATIC;
		}
		return p_instr.op == Op::STORE_MEMBER_8 || p_instr.op == Op::STORE_MEMBER_STRING || p_instr.op == Op::STORE_MEMBER_VALUE;
	};
	const auto space_of = [](const Instr &p_load) {
		return p_load.op == Op::LOAD_STATIC ? bytecode::Space::Static : (p_load.op == Op::GET_MEMBER_OF ? bytecode::Space::Other : bytecode::Space::Self);
	};
	const auto instr_at = [&](uint32_t p_block, size_t p_index) -> const Instr & {
		return p_index == blocks[p_block].instrs.size() ? blocks[p_block].step : blocks[p_block].instrs[p_index];
	};
	const auto instr_count = [&](uint32_t p_block) {
		return blocks[p_block].instrs.size() + (blocks[p_block].terminator == Terminator::Iterate ? 1 : 0);
	};
	std::vector<std::vector<uint32_t>> predecessors(blocks.size());
	for (uint32_t b = 0; b < blocks.size(); b++) {
		for (uint32_t next : successors(blocks[b])) {
			predecessors[next].push_back(b);
		}
	}
	struct Use {
		uint32_t block;
		size_t index;
		bool writes; // A value that copies do not share.
	};
	// A load into a temporary, which may become a place, and where the
	// temporary is named.
	struct Load {
		uint32_t block;
		size_t index;
		std::vector<Use> uses;
		std::vector<std::pair<uint32_t, size_t>> backs;
		std::vector<std::pair<uint32_t, size_t>> clears; // Where it is released (spec §6.8).
		bool fits = true;
	};
	std::vector<Load> loads;
	std::unordered_map<uint32_t, size_t> load_of; // By temporary.
	for (uint32_t b = 0; b < blocks.size(); b++) {
		for (size_t i = 0; i < blocks[b].instrs.size(); i++) {
			const Instr &load = blocks[b].instrs[i];
			const bool member = load.op == Op::LOAD_MEMBER_8 || load.op == Op::LOAD_MEMBER_STRING || load.op == Op::LOAD_MEMBER_VALUE || load.op == Op::GET_MEMBER_OF;
			const bool own_static = load.op == Op::LOAD_STATIC && load.field == NO_REG && !p_module.statics[load.imm].is_late;
			const uint32_t temp = load.dst;
			if ((member || own_static) && r_function.regs[temp].name.empty() && !r_function.views.count(temp) && !r_function.presets.count(temp)) {
				const auto [found, added] = load_of.emplace(temp, loads.size());
				loads.push_back({ b, i });
				loads[found->second].fits = added; // Written twice: no copy of one place.
			}
		}
	}
	// Where each temporary is named, in one pass.
	for (uint32_t ub = 0; ub < blocks.size(); ub++) {
		const Block &block = blocks[ub];
		if ((block.terminator == Terminator::Branch || block.terminator == Terminator::Return) && block.value != NO_REG && load_of.count(root(block.value))) {
			loads[load_of[root(block.value)]].fits = false;
		}
		for (size_t ui = 0; ui < instr_count(ub); ui++) {
			const Instr &instr = instr_at(ub, ui);
			if (instr.op == Op::CLEAR) {
				// Cleared first, so that no object freed before it runs code while
				// the copy still holds the container.
				for (size_t k = 0; k < instr.args.size(); k++) {
					const auto cleared = load_of.find(instr.args[k]);
					if (cleared != load_of.end()) {
						loads[cleared->second].clears.push_back({ ub, ui });
						loads[cleared->second].fits = loads[cleared->second].fits && k == 0;
					}
				}
				continue;
			}
			// SET_MEMBER_OF writes its b to the object in its a.
			const bool sets = instr.op == Op::SET_MEMBER_OF;
			const auto written = load_of.find(sets ? instr.b : instr.a);
			if (written != load_of.end()) {
				const Load &load = loads[written->second];
				const Instr &read = blocks[load.block].instrs[load.index];
				const bytecode::Space space = space_of(read);
				const bool back = space == bytecode::Space::Other ? sets && instr.a == read.a : (space == bytecode::Space::Static ? instr.op == Op::STORE_STATIC : stores(instr, space));
				if (back && instr.imm == read.imm && instr.field == read.field) {
					loads[written->second].backs.push_back({ ub, ui });
					continue;
				}
			}
			each_register(instr, [&](uint32_t p_reg, bool p_place) {
				const auto found = p_reg == NO_REG ? load_of.end() : load_of.find(root(p_reg));
				if (found == load_of.end() || (loads[found->second].block == ub && loads[found->second].index == ui)) {
					return;
				}
				Load &load = loads[found->second];
				if (!p_place) {
					load.fits = false;
				} else if (instr.op == Op::CALL_BUILTIN) {
					// call() and callv() read their Callable from its slot.
					const bytecode::BuiltinMethodCall &method = p_module.builtin_methods[instr.imm];
					const bool runs = method.base == ValueType::Callable && (method.method == "call" || method.method == "callv");
					load.fits = load.fits && !runs && (method.is_const || is_shared(method.base));
					load.uses.push_back({ ub, ui, false });
				} else {
					load.uses.push_back({ ub, ui, (instr.op == Op::SET_FIELD || instr.op == Op::SET_INDEX) && !is_shared(storage(p_reg)) });
				}
			});
		}
	}
	// Removed once every load is looked at; until then they count as they were.
	std::vector<std::pair<uint32_t, size_t>> removed;
	std::vector<bool> placed(r_function.regs.size(), false);

	for (const Load &candidate : loads) {
		const uint32_t b = candidate.block;
		const size_t i = candidate.index;
		const Instr &load = blocks[b].instrs[i];
		const uint32_t temp = load.dst;
		const bytecode::Space space = space_of(load);
		const std::vector<Use> &uses = candidate.uses;
		const std::vector<std::pair<uint32_t, size_t>> &backs = candidate.backs;
		const std::vector<std::pair<uint32_t, size_t>> &clears = candidate.clears;
		// A copy that holds references keeps them until its clear, which counts
		// as its last use (spec §6.8).
		bool fits = candidate.fits && (!clears.empty() || !bytecode::holds_references(p_module.types, r_function.regs[temp].type));
		const size_t writes = size_t(std::count_if(uses.begin(), uses.end(), [](const Use &p_use) { return p_use.writes; }));
		if (!fits || uses.empty() || backs.size() > 1 || writes != backs.size()) {
			continue;
		}
		const bool within = std::all_of(uses.begin(), uses.end(), [&](const Use &p_use) { return p_use.block == b && p_use.index > i; }) && std::all_of(clears.begin(), clears.end(), [&](const auto &p_clear) { return p_clear.first == b && p_clear.second > i; });
		if (within) {
			size_t first = SIZE_MAX;
			size_t last = 0;
			for (const Use &use : uses) {
				first = std::min(first, use.index);
				last = std::max(last, use.index);
			}
			if (!backs.empty()) {
				// The value changes just before it is written back, after every read.
				const Use &write = *std::find_if(uses.begin(), uses.end(), [](const Use &p_use) { return p_use.writes; });
				fits = backs[0].first == b && write.index + 1 == backs[0].second && write.index == last;
				last = backs[0].second;
			}
			const size_t back = backs.empty() ? SIZE_MAX : backs[0].second;
			for (const auto &clear : clears) {
				last = std::max(last, clear.second);
			}
			// The write back, which goes, stores what the place holds by then.
			for (size_t k = i + 1; k < last && fits; k++) {
				const Instr &instr = blocks[b].instrs[k];
				fits = k == back || (!runs_code(instr) && !stores(instr, space) && (k >= first || !may_fail(instr)));
			}
		} else {
			// Straight on into a loop that reads the place. Its loop variable
			// holds no reference (ITERATE's o), so neither does the container,
			// and a return in the loop that releases the container early shows
			// nothing; a place for a loop over objects would have to check those
			// returns (spec §6.8).
			fits = backs.empty() && blocks[b].terminator == Terminator::Jump && std::none_of(uses.begin(), uses.end(), [&](const Use &p_use) { return p_use.block == b; }) && std::none_of(clears.begin(), clears.end(), [&](const auto &p_clear) { return p_clear.first == b; });
			for (size_t k = i + 1; k < blocks[b].instrs.size() && fits; k++) {
				fits = !runs_code(blocks[b].instrs[k]) && !may_fail(blocks[b].instrs[k]) && !stores(blocks[b].instrs[k], space);
			}
			const uint32_t entry = blocks[b].target;
			fits = fits && std::any_of(uses.begin(), uses.end(), [&](const Use &p_use) { return p_use.block == entry && p_use.index == 0; });
			// The blocks between the load and a use, without the load again.
			std::vector<uint8_t> reached(blocks.size(), 0);
			std::vector<uint32_t> work = { entry };
			while (fits && !work.empty()) {
				const uint32_t at = work.back();
				work.pop_back();
				if (at == b || (reached[at] & 1)) {
					continue;
				}
				reached[at] |= 1;
				const std::vector<uint32_t> next = successors(blocks[at]);
				work.insert(work.end(), next.begin(), next.end());
			}
			// Up to where the copy would be released, after the loop.
			std::vector<size_t> limit(blocks.size(), SIZE_MAX);
			for (const auto &clear : clears) {
				limit[clear.first] = std::min(limit[clear.first], clear.second);
				work.push_back(clear.first);
			}
			for (const Use &use : uses) {
				work.push_back(use.block);
			}
			while (fits && !work.empty()) {
				const uint32_t at = work.back();
				work.pop_back();
				if (at == b || (reached[at] & 2)) {
					continue;
				}
				reached[at] |= 2;
				work.insert(work.end(), predecessors[at].begin(), predecessors[at].end());
			}
			for (uint32_t x = 0; x < blocks.size() && fits; x++) {
				for (size_t k = 0; reached[x] == 3 && k < std::min(instr_count(x), limit[x]) && fits; k++) {
					fits = !runs_code(instr_at(x, k)) && !stores(instr_at(x, k), space);
				}
			}
		}
		if (!fits) {
			continue;
		}
		if (space == bytecode::Space::Other) {
			r_function.other_members[temp] = { load.a, load.imm, 0 };
		} else {
			r_function.places[temp] = bytecode::place(space, space == bytecode::Space::Self ? p_module.members[load.imm].offset + load.field : p_module.statics[load.imm].offset);
		}
		placed[temp] = true;
		removed.push_back({ b, i });
		removed.insert(removed.end(), backs.begin(), backs.end());
	}
	std::sort(removed.rbegin(), removed.rend());
	for (const auto &[block, index] : removed) {
		blocks[block].instrs.erase(blocks[block].instrs.begin() + ptrdiff_t(index));
	}
	for (Block &block : blocks) {
		for (Instr &instr : block.instrs) {
			if (instr.op == Op::CLEAR) {
				instr.args.erase(std::remove_if(instr.args.begin(), instr.args.end(), [&](uint32_t p_reg) { return placed[p_reg]; }), instr.args.end());
			}
		}
		block.instrs.erase(std::remove_if(block.instrs.begin(), block.instrs.end(), [](const Instr &p_instr) { return p_instr.op == Op::CLEAR && p_instr.args.empty(); }), block.instrs.end());
	}
}

bytecode::Function emit(const Function &p_function, const bytecode::Module &p_module) {
	bytecode::Function out;
	out.name = p_function.name;
	out.result = p_function.result;
	out.is_async = p_function.is_async;
	out.is_pub = p_function.is_pub;
	out.is_override = p_function.is_override;
	out.line = p_function.line;

	// Registers in order, each at an 8-byte aligned offset of its own size,
	// and views inside their roots; another object's members, and views of
	// them, once the objects' slots are laid out.
	std::vector<uint32_t> offsets;
	std::vector<uint32_t> others;
	uint32_t frame_size = 0;
	for (uint32_t i = 0; i < p_function.regs.size(); i++) {
		const auto view = p_function.views.find(i);
		if (p_function.other_members.count(view == p_function.views.end() ? i : view->second.root)) {
			offsets.push_back(0);
			others.push_back(i);
			continue;
		}
		if (view != p_function.views.end()) {
			offsets.push_back(offsets[view->second.root] + view->second.offset);
			continue;
		}
		const auto place = p_function.places.find(i);
		if (place != p_function.places.end()) {
			offsets.push_back(place->second);
			continue;
		}
		bytecode::Slot slot = p_function.regs[i];
		slot.offset = frame_size;
		offsets.push_back(frame_size);
		frame_size += bytecode::type_size(p_module.types, slot.type);
		out.slots.push_back(slot);
		if (i < p_function.param_count) {
			out.params.push_back(slot);
		}
	}
	out.frame_size = frame_size;
	for (uint32_t reg : others) {
		const auto view = p_function.views.find(reg);
		const bool whole = view == p_function.views.end();
		bytecode::OtherMember member = p_function.other_members.at(whole ? reg : view->second.root);
		member.object = offsets[member.object];
		member.field += whole ? 0 : view->second.offset;
		const auto found = std::find(out.other_members.begin(), out.other_members.end(), member);
		offsets[reg] = bytecode::place(bytecode::Space::Other, uint32_t(found - out.other_members.begin()));
		if (found == out.other_members.end()) {
			out.other_members.push_back(member);
		}
	}
	auto offset_of = [&](uint32_t p_reg) {
		return p_reg == NO_REG ? bytecode::NO_SLOT : offsets[p_reg];
	};
	out.given = offset_of(p_function.given);
	for (const auto &[reg, bits] : p_function.presets) {
		out.presets.push_back({ offsets[reg], bits });
	}
	auto member_offset = [&](const Instr &p_instr) {
		return p_module.members[p_instr.imm].offset + p_instr.field;
	};

	std::vector<uint32_t> &code = out.code;
	std::vector<uint32_t> block_start(p_function.blocks.size(), 0);
	// Jump operands to patch once every block's position is known.
	std::vector<std::pair<size_t, uint32_t>> fixups;

	auto put = [&](uint32_t p_word) { code.push_back(p_word); };
	auto jump = [&](Op p_op, uint32_t p_block) {
		put(uint32_t(p_op));
		fixups.push_back({ code.size(), p_block });
		put(0);
	};

	// `p_jump`: the block that a J operand jumps to.
	auto put_instr = [&](const Instr &p_instr, uint32_t p_jump) {
		put(uint32_t(p_instr.op));
		if (bytecode::operand_count(p_instr.op) < 0) {
			put(p_instr.imm);
			put(offset_of(p_instr.dst));
			put(offset_of(p_instr.base));
			put(uint32_t(p_instr.args.size()));
			for (uint32_t arg : p_instr.args) {
				put(p_function.regs[arg].type);
				put(offset_of(arg));
			}
			return;
		}
		for (const char *s = bytecode::op_emit_schema(p_instr.op); *s; s++) {
			switch (*s) {
				case 'D':
				case 'd':
					put(offset_of(p_instr.dst));
					break;
				case 'A':
					put(offset_of(p_instr.a));
					break;
				case 'B':
					put(offset_of(p_instr.b));
					break;
				case 'I':
					put(p_instr.imm);
					break;
				case 'T':
					put(p_instr.type);
					break;
				case 'F':
					put(p_instr.field);
					break;
				case 'M':
					put(member_offset(p_instr));
					break;
				case 'R':
					put(p_function.regs[p_instr.dst].type);
					break;
				case 'S':
					put(p_function.regs[p_instr.a].type);
					break;
				case 'J':
					fixups.push_back({ code.size(), p_jump });
					put(0);
					break;
			}
		}
	};

	for (uint32_t b = 0; b < p_function.blocks.size(); b++) {
		const Block &block = p_function.blocks[b];
		block_start[b] = uint32_t(code.size());
		for (const Instr &instr : block.instrs) {
			put_instr(instr, 0);
		}

		const uint32_t next = b + 1;
		switch (block.terminator) {
			case Terminator::None:
				// Never falls through into the next block: blocks are laid out in
				// creation order, which is not the order of control flow.
				put(uint32_t(Op::RETURN_VOID));
				break;
			case Terminator::Jump:
				if (block.target != next) {
					jump(Op::JUMP, block.target);
				}
				break;
			case Terminator::Branch:
				if (block.target == next) {
					put(uint32_t(Op::JUMP_IF_FALSE));
					put(offset_of(block.value));
					fixups.push_back({ code.size(), block.else_target });
					put(0);
				} else {
					put(uint32_t(Op::JUMP_IF_TRUE));
					put(offset_of(block.value));
					fixups.push_back({ code.size(), block.target });
					put(0);
					if (block.else_target != next) {
						jump(Op::JUMP, block.else_target);
					}
				}
				break;
			case Terminator::Iterate:
				put_instr(block.step, block.else_target);
				if (block.target != next) {
					jump(Op::JUMP, block.target);
				}
				break;
			case Terminator::Return:
				put(uint32_t(Op::RETURN));
				put(offset_of(block.value));
				break;
			case Terminator::ReturnVoid:
				put(uint32_t(Op::RETURN_VOID));
				break;
		}
	}

	for (const auto &fixup : fixups) {
		code[fixup.first] = block_start[fixup.second];
	}
	return out;
}

} // namespace petrichor::compiler::ir
