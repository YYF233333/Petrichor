#pragma once

#include "compiler/scene/scene_model.h"

#include <memory>
#include <string>
#include <string_view>
#include <vector>

namespace petrichor::compiler::scene {

// Reads the text of a `.tscn` or `.tres` file. What it cannot read becomes an Unread
// value or a diagnostic of the model, and the rest is still there. The models of files
// without a text, and of scenes that are open in the editor, come from the engine
// (Snapshot::scene_model(), InputStore::scene_model()).
std::shared_ptr<const SceneModel> read_text(base::FileId p_path, const base::SourceText &p_text);

// The paths of scenes and resources, and the uids, in the text of a script of any language:
// whatever stands between two quotes in one line, a string or something in a comment. One too
// many keeps a scene from being called unused.
std::vector<std::string> paths_in(std::string_view p_text);

} // namespace petrichor::compiler::scene
