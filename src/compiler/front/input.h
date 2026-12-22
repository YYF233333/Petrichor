#pragma once

// What each call of the Lean front end works from, as bytes (admit/front.h): the
// trees of the item or the file, cut out along the outline.
//
// lean/Front/InputWire.lean says which words and trees each input has, and
// Front.InputOk (lean/Front/Input.lean) what a file's has to meet. The same outline
// numbers the declarations here and in outline/decl_facts.h, so a tree and the facts
// about its declaration speak of the same thing.

#include "compiler/front/wire.gen.h"
#include "compiler/outline/decl_facts.h"

#include <optional>
#include <vector>

namespace petrichor::compiler::front {

// A body, and the node from which its ids count.
struct Code {
	wire::Role role;
	syntax::NodeIndex root;
};
// The bodies of the declaration at `p_place` in Outline::decls, as Front.Decl.roles has
// them.
std::vector<Code> bodies_of(const outline::Script &p_script, uint32_t p_place);

// What the solver (solver.h) gives its calls.
class Inputs {
public:
	virtual ~Inputs() = default;

	// For PETRICHOR_FRONT_ITEM. None if the item is of a declaration, part or body
	// that this state of the project does not have.
	//
	// It has only the trees of the item's own part. So it is the same after an edit
	// anywhere else in the file, and tells whether a result can be used again.
	virtual std::optional<wire::Bytes> item(const wire::Item &p_item) const = 0;
	// For PETRICHOR_FRONT_CYCLE. The items are in the order of a Cycle (store.h).
	virtual wire::Bytes cycle(const std::vector<wire::Item> &p_items) const = 0;
	// For PETRICHOR_FRONT_FILE.
	virtual wire::Bytes file(uint32_t p_file) const = 0;
	// The items of a file that the calls for files ask for: its headers, types and
	// constants. Whoever works them out before the first file seldom makes the call for
	// one twice. One that is not in the list only costs time.
	virtual std::vector<wire::Item> heads(uint32_t p_file) const = 0;
};

// Those of the scripts. It is not an `Inputs` yet, since only `file` is written.
class ScriptInputs final {
public:
	explicit ScriptInputs(const outline::DeclFacts &p_decls);

	std::optional<wire::Bytes> item(const wire::Item &p_item) const;
	wire::Bytes cycle(const std::vector<wire::Item> &p_items) const;
	wire::Bytes file(uint32_t p_file) const;
	std::vector<wire::Item> heads(uint32_t p_file) const;
	// For PETRICHOR_FRONT_PROBE: the smallest piece with the byte `p_offset` of the
	// file's text in it, and the node there. None where there is no code.
	std::optional<wire::Bytes> probe(uint32_t p_file, uint32_t p_offset) const;

private:
	const outline::DeclFacts *decls_;
};

} // namespace petrichor::compiler::front
