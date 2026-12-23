#pragma once

#include "adapter/build.h"
#include "adapter/editor/project_files.h"
#include "compiler/project/project.h"

#include <godot_cpp/variant/dictionary.hpp>
#include <godot_cpp/variant/string.hpp>

#include <atomic>
#include <map>
#include <memory>
#include <optional>
#include <set>
#include <string>
#include <vector>

namespace petrichor {

// The project that is open in the editor, as the front end works on it: what is on the
// disk, the project's settings and the engine's classes, and over that the texts that
// stand in the script editor.
//
// Of the engine's main thread, as the editor and its file system are. The front end
// has a thread of its own (compiler/project/project.h), and nothing here waits for it
// longer than PATIENCE.
class EditorProject {
public:
	// How long the script editor waits for the reports of a script, in milliseconds. After
	// that it gets those that need no other file, and asks again when the others are there.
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
	// Every report of the project, first of the scripts, then of the settings, scenes and
	// resources: a line for each, with its path, line and code, what stands at its place, and
	// the message. It waits for all.
	std::string check_all();
	// What becomes of each script as it is on the disk. It waits for all.
	std::vector<Built> build_all();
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
	// Gives the front end what a check needs of the engine: the models of scenes and
	// resources that are no texts. The engine loads them on its own threads. True once all
	// are there, so that the check can be made again. With `p_wait` it always is.
	bool supply(const compiler::front::Needs &p_needs, bool p_wait);
	// The check of these scripts, or of the whole project, once it has ended.
	compiler::project::Project::Check checked(const std::shared_ptr<const Snapshot> &p_snapshot, const std::optional<std::vector<compiler::base::FileId>> &p_files, bool p_programs);
	// The named functions with their lines, those of an inner class behind its name, as
	// GDScript lists them (modules/gdscript/gdscript_editor.cpp:134-144; ed1daf0).
	godot::PackedStringArray functions_of(const compiler::syntax::ParsedFile &p_file, const compiler::outline::Outline &p_outline);
	// Has the script in front validated when its check has ended late, and when a file, the
	// settings or the text of another script is not what the check was about. The engine
	// validates only after an edit and the first time that a script is in front
	// (editor/script/script_editor_base.cpp:684-695; 6b1d992). So whatever came while
	// something else was in front, or while somebody asked who shows no errors, is made up
	// for as soon as the editor can show it: no script with an error looks right until
	// somebody types.
	void ask_again();
	// Whether it only says that no part of the checker does something yet. The first time it
	// tells so in the output panel.
	bool unwritten(const compiler::base::Diagnostic &p_report);
	void forget_text(const std::string &p_path);
	void read_disk();

	struct Known {
		FileStat stat;
		Text text; // Of a script of any language, and of a scene or resource that is a text.
		std::vector<std::string> uids; // Those in the text.
	};
	// The last check of a script that is open.
	struct Open {
		Text text;
		std::shared_ptr<const Snapshot> snapshot;
		compiler::project::Project::Check check;
		uint64_t inputs = 0; // What the engine had answered when it was asked for.
		// The script editor shows this text without the answer of `check`. Only a validation
		// that has the answer, for a caller that shows it, takes this back (see `ask_again`).
		bool late = false;
		// The last reports there were.
		std::shared_ptr<const compiler::project::Checks> last;
	};

	compiler::project::Project project_;
	std::shared_ptr<std::atomic<bool>> held_;
	bool files_changed_ = true;
	bool scenes_changed_ = true;
	// Those that differ from their files, by their paths.
	std::map<std::string, std::shared_ptr<const compiler::scene::SceneModel>> scenes_;
	std::set<std::string> loading_;
	bool told_unwritten_ = false;
	std::map<std::string, Known> files_;
	std::map<std::string, Open> open_;
	uint64_t revision_ = 0;
	std::shared_ptr<const Snapshot> disk_;
	// The programs of the last build, by the paths of their scripts: Lean lowers and admits
	// one only when it is another.
	std::map<std::string, std::pair<compiler::front::wire::Bytes, Built>> built_;
	std::shared_ptr<const Snapshot> view_; // Null when it has to be made again.
};

} // namespace petrichor
