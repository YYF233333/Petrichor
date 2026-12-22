#pragma once

// All facts of one state of the project, each from the one that has it
// (front/answer.h).

#include "compiler/engine/host_facts.h"
#include "compiler/front/answer.h"
#include "compiler/names/name_facts.h"
#include "compiler/outline/decl_facts.h"
#include "compiler/scene/scene_facts.h"

#include <cstdint>
#include <memory>

namespace petrichor::compiler::front {

class ProjectFacts final : public Facts {
public:
	struct Parts {
		const base::ProjectTables *tables = nullptr;
		std::shared_ptr<const outline::DeclFacts> decls;
		std::shared_ptr<const names::NameFacts> names;
		std::shared_ptr<const engine::HostFacts> host;
		// Null where nobody has read the scenes: then `nodes` says that it does not know.
		std::shared_ptr<const scene::SceneFacts> scenes;
	};
	ProjectFacts(Parts p_parts, uint64_t p_revision);

	std::optional<Missing> answer(const wire::Fact &p_fact, const Items &p_items, wire::Bytes &r_bytes) const override;
	uint64_t revision() const override { return revision_; }
	uint64_t since(const wire::Fact &p_fact) const override;
	const Parts &parts() const { return parts_; }

private:
	Parts parts_;
	uint64_t revision_;
};

} // namespace petrichor::compiler::front
