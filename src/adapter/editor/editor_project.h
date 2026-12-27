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

// Whether the editor runs without a window, as for a command.
bool is_headless();

// The project that is open in the editor, as the front end works on it: what is on the
// disk, the project's settings and the engine's classes, and over that the texts that
// stand in the script editor.
//
// Of the engine's main thread, as the editor and its file system are. The front end
// has a thread of its own (compiler/project/project.h), and nothing here waits for it
// longer than PATIENCE.
class EditorProject {
public:
	// How long a validation waits for the reports of a script that nobody sees, in
	// milliseconds, and it does not wait for those of one in front. Without them it gives what
	// the text tells by itself, and the script editor asks again when they are there.
	static constexpr int PATIENCE = 100;

	// Null without the Lean library, of which the first call tells.
	static EditorProject *get();
	// When the extension goes: ends the front end's work, and forgets the project.
	static void close();

	// What ScriptLanguageExtension::_validate gives for the text that a script has in the
	// editor, which it has for everybody from then on.
	godot::Dictionary validate(const godot::String &p_path, const godot::String &p_text);
	// The same for a caller that shows no errors: the list of members asks for the functions
	// right after each validation (editor/script/script_text_editor.cpp:171-177; 6b1d992).
	// From the text alone, with the parser's errors. It must not count as an answer: reports
	// that come late would go to a caller that throws them away, and nothing would ask again.
	godot::Dictionary validate_text(const godot::String &p_path, const godot::String &p_text);
	// Every report of the project, first of the scripts, then of the scenes and resources, and
	// last of the settings. A line for each of a script has its path, line and code, what stands
	// at its place, and the message. The others are as a build has them. It waits for all.
	std::string check_all();
	// Compiles every script as it is on the disk now, and checks the scenes against them. Each
	// script has an artifact or errors, also where the build as a whole fails, so that nobody
	// goes on with an earlier artifact.
	static BuiltProject build_all(bool p_debug);
	// For the tests, a check that takes long: from now on none begins. With false they go on,
	// and all that were asked for have ended when it returns.
	void hold_checks(bool p_hold);

	// What follows may be called at any time, and does not open the project.

	// The script is not open any more, so its text is that of the file.
	static void closed(const godot::String &p_path);
	// To be called when files, scenes or the project's settings may have changed, and when an
	// extension came or went. What it is about is read when somebody asks next.
	static void files_changed();
	static void extensions_changed();
	// To be called when a scene that is open in the editor may have changed.
	static void scenes_changed();
	// To be called at every frame (`ask_again`).
	static void frame();

private:
	using Snapshot = compiler::snapshot::Snapshot;
	using Text = std::shared_ptr<const compiler::base::SourceText>;

	explicit EditorProject(PetrichorFront p_front) :
			project_(p_front) {}

	// The files, with the texts and the scenes that stand in the editor. The same object as
	// long as nothing changes.
	std::shared_ptr<const Snapshot> editor_view();
	void read_open_scenes();
	// The engine loads binary scenes on its own threads. True once the check can be made
	// again, always with `p_wait`.
	bool supply(const compiler::front::Needs &p_needs, bool p_wait);
	// How the check of what stands in the editor now has ended, which is in `check_`. Null if it
	// takes longer than `p_patience`. Without that it waits for the end.
	const compiler::front::Ended *check(std::optional<std::chrono::milliseconds> p_patience);
	// The named functions with their lines, those of an inner class behind its name, as
	// GDScript lists them (modules/gdscript/gdscript_editor.cpp:134-144; ed1daf0).
	godot::PackedStringArray functions_of(const compiler::syntax::ParsedFile &p_file);
	// Has the script in front validated when its check has ended late, and when a file, the
	// settings or the text of another script is not what the check was about. The engine
	// validates only after an edit and the first time that a script is in front
	// (editor/script/script_editor_base.cpp:684-695; 6b1d992). So whatever came while
	// something else was in front, or while somebody asked who shows no errors, is made up
	// for as soon as the editor can show it: no script with an error looks right until
	// somebody types.
	void ask_again();
	void forget_text(const std::string &p_path);
	// A text stays as long as the time and the size of its file do, but `p_anew` has it read
	// again.
	void read_disk(bool p_anew = false);

	struct Known {
		FileStat stat;
		Text text; // Of a script of any language, and of a scene or resource that is a text.
		std::vector<std::string> uids; // Those in the text.
	};
	// A script that is open.
	struct Open {
		Text text;
		// Of the view that was there when the script editor last had it validated.
		uint64_t revision = 0;
		// The script editor shows this text without the answer of the check. Only a validation
		// that has the answer, for a caller that shows it, takes this back (see `ask_again`).
		bool late = false;
	};

	compiler::project::Project project_;
	// The last check, which is of all scripts, and the view that it is about.
	compiler::project::Project::Analysis check_;
	std::shared_ptr<const Snapshot> checked_;
	uint64_t inputs_ = 0; // What the engine had answered when it was asked for.
	std::shared_ptr<std::atomic<bool>> held_;
	bool files_changed_ = true;
	bool scenes_changed_ = true;
	// Those that differ from their files, by their paths.
	std::map<std::string, std::shared_ptr<const compiler::scene::SceneModel>> scenes_;
	// What the engine's threads read, and the version of each file that was asked for.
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
