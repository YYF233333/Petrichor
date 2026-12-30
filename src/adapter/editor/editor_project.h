#pragma once

#ifdef TOOLS_ENABLED
#include "adapter/build.h"
#include "adapter/editor/project_files.h"
#include "compiler/project/project.h"
#include "compiler/syntax/parser.h"

#include <godot_cpp/variant/dictionary.hpp>
#include <godot_cpp/variant/string.hpp>

#include <atomic>
#include <chrono>
#include <map>
#include <memory>
#include <optional>
#include <string>
#include <vector>

namespace petrichor {

bool is_headless();

// Main-thread adapter. Unsaved scripts and scenes overlay the disk snapshot.
class EditorProject {
public:
	// Milliseconds to wait during validation of a hidden script. The visible one never waits.
	static constexpr int PATIENCE = 100;

	// Null if the Lean library is unavailable.
	static EditorProject *get();
	static void close();

	godot::Dictionary validate(const godot::String &p_path, const godot::String &p_text);
	// The outline request discards diagnostics and must leave pending validation intact
	// (6b1d992 editor/script/script_text_editor.cpp:171-177).
	godot::Dictionary validate_text(const godot::String &p_path, const godot::String &p_text);
	// Waits for the full analysis, including scenes and resources.
	std::string check_all();
	// Callers must replace stale artifacts even for scripts with errors.
	static BuiltProject build_all(bool p_debug);
	// Test control. Releasing the worker waits for its queue to drain.
	void hold_checks(bool p_hold);

	static void closed(const godot::String &p_path);
	static void files_changed();
	static void extensions_changed();
	static void scenes_changed();
	static void frame();

private:
	using Snapshot = compiler::snapshot::Snapshot;
	using Text = std::shared_ptr<const compiler::base::SourceText>;

	explicit EditorProject(PetrichorFront p_front) :
			project_(p_front) {}

	std::shared_ptr<const Snapshot> editor_view();
	void read_open_scenes();
	// Returns true when the worker can retry with the requested models.
	bool supply(const compiler::front::Needs &p_needs, bool p_wait);
	// A missing timeout means wait for completion.
	const compiler::front::Ended *check(std::optional<std::chrono::milliseconds> p_patience);
	// Nested names and line numbers follow 6b1d992 modules/gdscript/gdscript_editor.cpp:164-167,240.
	static godot::PackedStringArray functions_of(const compiler::syntax::ParsedFile &p_file);
	// Request late diagnostics explicitly. Enabling a tab validates only once
	// (6b1d992 editor/script/script_editor_base.cpp:684-695).
	void ask_again();
	void update_inspector();
	void forget_text(const std::string &p_path);
	// p_anew bypasses the size and modification time check.
	void read_disk(bool p_anew = false);

	struct Known {
		FileStat stat;
		Text text; // Of a script of any language, and of a scene or resource that is a text.
		std::vector<std::string> uids; // Those in the text.
	};
	struct Open {
		Text text;
		uint64_t revision = 0;
		// Waiting for a validation that displays diagnostics.
		bool late = false;
	};

	compiler::project::Project project_;
	compiler::project::Project::Analysis check_;
	compiler::project::Project::Analysis inspector_;
	std::shared_ptr<const compiler::front::CheckAnswer> published_;
	bool exports_changed_ = true;
	uint64_t inspector_inputs_ = 0;
	std::shared_ptr<const Snapshot> checked_;
	uint64_t inputs_ = 0; // What the engine had answered when it was asked for.
	std::shared_ptr<std::atomic<bool>> held_;
	bool files_changed_ = true;
	bool scenes_changed_ = true;
	// Those that differ from their files, by their paths.
	std::map<std::string, std::shared_ptr<const compiler::scene::SceneModel>> scenes_;
	std::map<std::string, compiler::base::Fingerprint> loading_;
	std::map<std::string, Known> files_;
	std::vector<std::string> skipped_; // What walk_project() has passed over beside them.
	std::map<std::string, Open> open_;
	uint64_t revision_ = 0;
	std::shared_ptr<const Snapshot> disk_;
	std::shared_ptr<const Snapshot> view_; // Null when it has to be made again.
};

} // namespace petrichor
#endif
