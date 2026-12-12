#include "compiler/analysis.h"
#include "helpers.h"

#include <iostream>

using namespace petrichor;
using namespace petrichor::tests;

TEST_CASE("a cross-file fix listed after a declaration moves still edits that declaration") {
	const std::string door = "res://door.pet";
	const std::string user = "res://user.pet";
	const std::string head = "class_name Door\nextends Node\n\n";
	const std::string caller = "extends Node\n\nfunc f(d: Door) -> void:\n\tprint(d.code)\n";
	const std::string original = head + "\n\nvar code := 1\n";
	const std::string moved = head + "# var code := 1\nvar code := 1\n";
	const std::string expected = head + "# var code := 1\npub var code := 1\n";
	FakeProject disk;
	disk.add_script(door, original, "Door");
	disk.add_script(user, caller);
	compiler::Workspace workspace(disk);
	compiler::Analysis analysis(fake_engine(), workspace);
	const auto first = analysis.compile(user, caller);
	workspace.set_script(door, moved);

	// A new code action is requested *after* the declaration moved.
	const auto listed = analysis.compile(user, caller);
	const compiler::Stamp stamp{ analysis.computed(user), { user, door } };
	const bool changed = workspace.changed(stamp);
	compiler::CompileOptions options;
	options.path = user;
	options.project = &workspace;
	const auto fresh = compiler::compile(caller, fake_engine(), options);
	const auto edit_from = [&](const compiler::CompileResult &result) {
		std::vector<compiler::CheckedEdit> edits;
		for (const auto &error : result.errors) {
			for (const auto &fix : error.fixes) {
				if (fix.title == "Make \"code\" pub") {
					for (const auto &edit : fix.edits) {
						if (edit.file == door) {
							edits.push_back(edit.change);
						}
					}
				}
			}
		}
		return edits;
	};
	const auto current = edit_from(fresh);
	REQUIRE(current.size() == 1);
	REQUIRE(compiler::applied(moved, current) == expected);
	const auto retained = edit_from(*listed);
	REQUIRE(retained.size() == 1);
	const auto &edit = retained.front();
	const bool old_text_matches = edit.begin <= edit.end && edit.end <= moved.size() &&
			moved.compare(edit.begin, edit.end - edit.begin, edit.old_text) == 0;
	std::cout << "reused=" << (listed == first) << " refresh=" << changed
			  << " listed-offset=" << edit.begin << " current-offset=" << current.front().begin
			  << " old-text-matches=" << old_text_matches << "\n";
	// fix_again reads fresh edits for a changed stamp. A retained edit may also
	// be correct if the compiler recomputed or relocated it.
	INFO("See grey/GREY-0002/README.md");
	CHECK(compiler::applied(moved, changed ? current : retained) == expected);
}
