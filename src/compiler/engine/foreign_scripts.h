#pragma once

// The classes of scripts in other languages: what stands above each of them, which the
// snapshot has without a compiled script (snapshot::ScriptClassInfo), and the version by
// which their members are asked for (snapshot::ForeignMembersRequest).

#include "compiler/base/interner.h"
#include "compiler/front/wire.gen.h"
#include "compiler/snapshot/snapshot.h"

#include <cstdint>
#include <functional>
#include <optional>
#include <unordered_map>
#include <vector>

namespace petrichor::compiler::engine {

bool is_foreign_script(snapshot::FileKind p_kind);

class ForeignScripts {
public:
	struct Script {
		// The class of the engine that its objects have where no script is known above it, and
		// `Object` where that is not known either, or the classes extend each other in a circle.
		front::wire::ClassRef base;
		uint32_t depth = 1;
		// The last state that changed something here or in a script above.
		uint64_t since = 0;
		// Its `class_name`, if it has one.
		std::optional<front::wire::NameId> global;
	};
	// How far below `Object` a class of the engine stands, or none if there is no such class.
	using EngineDepth = std::function<std::optional<uint32_t>(front::wire::NameId)>;
	// The classes of scripts, of any language, that the engine's reflection names in a type.
	using Named = std::unordered_map<front::wire::NameId, front::wire::ClassRef>;

	// `p_before` are those of the state before, or null.
	ForeignScripts(base::ProjectTables &p_tables, const snapshot::Snapshot &p_snapshot, const EngineDepth &p_depth, Named p_named, const ForeignScripts *p_before, uint64_t p_revision);

	// Null for any other class.
	const Script *find(const front::wire::ClassRef &p_class) const;
	// Also of one that is no longer there; 0 if there never was one.
	uint64_t since(const front::wire::ClassRef &p_class) const;
	// The same for the members of all of them.
	uint64_t since_members() const { return since_members_; }
	const base::Fingerprint &version() const { return version_; }
	const Named &named() const { return named_; }
	// Their files, in the order of the paths.
	const std::vector<uint32_t> &files() const { return files_; }

private:
	std::vector<uint32_t> files_;
	std::unordered_map<uint32_t, Script> scripts_; // By the file.
	std::unordered_map<uint32_t, uint64_t> gone_; // Since when.
	base::Fingerprint version_;
	Named named_;
	uint64_t since_members_ = 0;
};

} // namespace petrichor::compiler::engine
