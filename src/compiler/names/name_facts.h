#pragma once

// The facts about names outside every class, about files and about autoloads: `global`,
// `resource` and `autoloads` (lean/Front/Decls.lean).
//
// This reports nothing. That a class_name is taken twice, or is the name of an engine
// class, the check of its declaration finds in the answer to `global`, which has every
// meaning of a name, the project's before the engine's.

#include "compiler/engine/host_facts.h"
#include "compiler/front/answer.h"
#include "compiler/outline/decl_facts.h"
#include "compiler/snapshot/snapshot.h"

#include <cstdint>
#include <memory>
#include <optional>
#include <string_view>
#include <vector>

namespace petrichor::compiler::names {

bool is_script(snapshot::FileKind p_kind);

// The file that a path in the file `p_within`, or in the project, leads to; none where it
// leads out of the project or where no table has heard of such a path. Whether it is there
// is for the snapshot to say.
std::optional<uint32_t> find_file(const base::ProjectTables &p_tables, const snapshot::Snapshot &p_snapshot, std::optional<uint32_t> p_within, std::string_view p_path);

// A name that the project has outside every class without a script of this language.
struct OutsideName {
	front::wire::NameId name;
	std::optional<uint32_t> autoload; // Its place in the settings. None for a class of another language.
	uint32_t file;
};
// The autoloads with a global name in the order of project.godot, then the classes of other
// languages by their paths: every file that declares the name, also where several do.
std::vector<OutsideName> outside_names(const snapshot::Snapshot &p_snapshot);

// The class of the root of a scene, or of the resource in a resource file, which
// scene/scene_facts.h tells: its script's, or that of the engine. None where it cannot be
// known, as for a scene that is not there in full.
class SceneRoots {
public:
	virtual ~SceneRoots() = default;
	virtual front::Answer<std::optional<front::wire::ClassRef>> root(uint32_t p_file) const = 0;
	virtual uint64_t since_root(uint32_t p_file) const = 0;
};

class NameFacts {
public:
	// `p_before` is the state before this one, or null. What it has under a name or a
	// path is the same here if nothing that it rests on has changed.
	NameFacts(base::ProjectTables &p_tables, std::shared_ptr<const snapshot::Snapshot> p_snapshot, const outline::DeclFacts &p_decls, const engine::HostFacts &p_host, const SceneRoots &p_scenes, const NameFacts *p_before, uint64_t p_revision);
	~NameFacts();

	// The meanings, those of the project first: a class_name of this language, an
	// autoload with a global name, a class_name of another language. Then the engine's
	// classes, and its enums, constants and functions outside every class. Several of
	// one kind are in the order of their paths. A name that the language itself gives a
	// meaning has only what the project or the engine add to it.
	front::Answer<std::vector<front::wire::Global>> global(front::wire::NameId p_name) const;
	// What a path in a source leads to. One that begins with `res://` or `uid://` says it
	// itself, any other starts from the folder of the file `p_within`, or from `res://`
	// without one. `..` leads out of a folder, and never out of the project. What another
	// scheme such as `user://` leads to is unknown.
	front::Answer<front::wire::Resource> resource(std::optional<uint32_t> p_within, std::string_view p_path) const;
	// In the order of project.godot.
	front::Answer<std::vector<front::wire::Autoload>> autoloads() const;

	// The class of a file that is a script of any language, by which every way to it
	// names it.
	std::optional<front::wire::ClassRef> class_of(uint32_t p_file) const;
	// Every question to which the answer is not that there is nothing, for the
	// transcripts (tests/compiler/front/transcript.h). A file by its whole path only.
	void questions(std::vector<front::wire::Fact> &r_questions) const;

	uint64_t since_global(front::wire::NameId p_name) const;
	uint64_t since_resource(std::optional<uint32_t> p_within, std::string_view p_path) const;
	uint64_t since_autoloads() const;

private:
	struct Data;
	std::shared_ptr<const Data> data_;
};

} // namespace petrichor::compiler::names
