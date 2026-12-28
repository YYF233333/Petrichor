#pragma once

// What a call of the Lean front end for one item or one file works from, as bytes
// (admit/front.h): the trees, cut out along the outline. A project goes over as the bytes of
// its scripts instead (build.h).
//
// lean/Front/InputWire.lean says which words and trees each input has. The same outline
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

class ScriptInputs {
public:
	explicit ScriptInputs(const outline::DeclFacts &p_decls);

	std::optional<wire::Bytes> item(const wire::Item &p_item) const;
	wire::Bytes cycle(const std::vector<wire::Item> &p_items) const;
	// Without the bodies, each of which is an item.
	wire::Bytes file(uint32_t p_file) const;

private:
	// What stands for the item in both of the first two. False if it is not there.
	bool write(syntax::CallInput &r_input, const wire::Item &p_item) const;

	const outline::DeclFacts *decls_;
};

} // namespace petrichor::compiler::front
