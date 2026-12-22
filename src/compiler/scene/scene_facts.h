#pragma once

// The facts about scenes and resource files: `nodes`, `sharers` and `saved`
// (lean/Front/Decls.lean, docs/spec 06 §6.6), and the class of a scene's root.
//
// A file is read into its own layer (scene_model.h). This is the one place that puts
// the layers of a scene together: the base scenes, the instances and what the outer
// scenes put in their place, by the identity of the node and the full name of the
// property. The tests/front/projects have an example for each rule, with the answers in
// lean/Front/SceneSample.lean.

#include "compiler/base/diagnostic.h"
#include "compiler/front/answer.h"
#include "compiler/names/name_facts.h"
#include "compiler/scene/scene_model.h"
#include "compiler/snapshot/input.h"
#include "compiler/snapshot/snapshot.h"

#include <cstdint>
#include <memory>
#include <optional>
#include <string_view>
#include <vector>

namespace petrichor::compiler::scene {

// Reads the text of a `.tscn` or `.tres` file. What it cannot read becomes an Unread
// value or a diagnostic of the model, and the rest is still there. The models of files
// without a text, and of scenes that are open in the editor, come from the engine
// (Snapshot::scene_model(), InputStore::scene_model()).
std::shared_ptr<const SceneModel> read_text(SceneKey p_key, const base::SourceText &p_text);

// What the front end asks about scenes. The tests also have one that knows of none.
class Scenes : public names::SceneRoots {
public:
	virtual front::Answer<front::wire::Nodes> nodes(const front::wire::ClassRef &p_class, std::string_view p_path, const front::Items &p_items) const = 0;
	virtual front::Answer<std::vector<uint32_t>> sharers(front::wire::DeclId p_class, std::string_view p_leaf, const front::Items &p_items) const = 0;
	virtual front::Answer<std::optional<front::wire::Saved>> saved(uint32_t p_file) const = 0;
	virtual uint64_t since_saved(uint32_t p_file) const = 0;

	// Where a place that a scene or resource file writes itself (`own` in Front.Saved)
	// stands in its text, for reports. None for a file that the engine has read, and for a
	// place that is not there, which happens when the report is of another state of the
	// project.
	virtual std::optional<base::Location> place(uint32_t p_file, const front::wire::SavedSpot &p_spot) const = 0;
};

class SceneFacts final : public Scenes {
public:
	// `p_before` is the state before this one, or null.
	SceneFacts(base::ProjectTables &p_tables, std::shared_ptr<const snapshot::Snapshot> p_snapshot, const snapshot::InputStore &p_inputs, const SceneFacts *p_before, uint64_t p_revision);
	~SceneFacts() override;
	// Which classes scripts have. Set once, before the first question but `root`:
	// names/name_facts.h needs the roots, and this needs its classes.
	void set_names(const names::NameFacts &p_names);

	front::Answer<std::optional<front::wire::ClassRef>> root(uint32_t p_file) const override;
	uint64_t since_root(uint32_t p_file) const override;

	front::Answer<front::wire::Nodes> nodes(const front::wire::ClassRef &p_class, std::string_view p_path, const front::Items &p_items) const override;
	front::Answer<std::vector<uint32_t>> sharers(front::wire::DeclId p_class, std::string_view p_leaf, const front::Items &p_items) const override;
	front::Answer<std::optional<front::wire::Saved>> saved(uint32_t p_file) const override;
	uint64_t since_saved(uint32_t p_file) const override;
	std::optional<base::Location> place(uint32_t p_file, const front::wire::SavedSpot &p_spot) const override;

	// Every scene and resource file, by their paths.
	std::vector<uint32_t> files() const;

private:
	struct Data;
	std::shared_ptr<Data> data_;
};

} // namespace petrichor::compiler::scene
