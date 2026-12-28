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

class ScriptInputs {
public:
	explicit ScriptInputs(const outline::DeclFacts &p_decls);

	std::optional<wire::Bytes> item(const wire::Item &p_item) const;
	wire::Bytes cycle(const std::vector<wire::Item> &p_items) const;
	wire::Bytes file(uint32_t p_file) const;
	// The complete file for checking the input against the project's facts (front-check).
	wire::Bytes whole(uint32_t p_file) const;

private:
	wire::Bytes file(uint32_t p_file, bool p_bodies) const;
	// What stands for the item in both of the first two. False if it is not there.
	bool write(syntax::CallInput &r_input, const wire::Item &p_item) const;

	const outline::DeclFacts *decls_;
};

} // namespace petrichor::compiler::front
