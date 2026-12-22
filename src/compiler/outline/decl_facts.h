#pragma once

// The facts about the declarations of scripts, from their outlines: `decl`,
// `members`, `named`, `counts` and `headless` (lean/Front/Decls.lean).
//
// Differences between a declaration here and an outline::Decl:
// - An enum without a name is a declaration, and its cases stand in it. `named` of the
//   class around it finds them too.
// - What the parser could not read has no declaration. The one around it has `skipped`.
// - `annotations` has the names of the annotations in the order of the source, and not
//   those that stand alone, such as an export group.
//
// The prelude is a file like any other, with the empty path: the text of `struct
// ConversionError` and `enum CancelReason` (docs/spec 02 §2.6.1).

#include "compiler/base/decl_id.h"
#include "compiler/front/wire.gen.h"
#include "compiler/outline/outline.h"
#include "compiler/syntax/parser.h"
#include "compiler/syntax/tree_wire.h"

#include <cstdint>
#include <memory>
#include <optional>
#include <string_view>
#include <vector>

namespace petrichor::compiler::outline {

extern const std::string_view PRELUDE;

// One script in one state of the project.
struct Script {
	std::shared_ptr<const syntax::ParsedFile> tree;
	std::shared_ptr<const syntax::TokenNames> names;
	std::shared_ptr<const Outline> outline;
	// The first state from which on its declarations have been these
	// (front::Facts::since). An edit in a body, or in the text alone, leaves it.
	uint64_t since = 1;
};

class DeclFacts {
public:
	// `p_scripts` has the prelude first, then each script of the project once.
	// `p_tables` gave all of them their numbers.
	DeclFacts(const base::ProjectTables &p_tables, std::vector<Script> p_scripts, uint64_t p_revision);

	std::optional<front::wire::Decl> decl(front::wire::DeclId p_decl) const;
	std::vector<front::wire::DeclId> members(front::wire::DeclId p_decl) const;
	std::vector<front::wire::DeclId> named(front::wire::DeclId p_decl, front::wire::NameId p_name) const;
	front::wire::Counts counts() const;
	// The first by its path, so that it does not depend on the order of reading.
	std::optional<uint32_t> headless() const;

	uint64_t since(uint32_t p_file) const;
	uint64_t since_counts() const;
	uint64_t since_headless() const;

	// Null for a file that is no script of this language here.
	const Script *script(uint32_t p_file) const;
	const std::vector<Script> &scripts() const { return scripts_; }

private:
	const base::ProjectTables *tables_;
	std::vector<Script> scripts_;
	struct Index;
	std::shared_ptr<const Index> index_;
};

} // namespace petrichor::compiler::outline
