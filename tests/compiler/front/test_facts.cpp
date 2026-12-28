#include "compiler/base/stack.h"
#include "compiler/front/build.h"
#include "compiler/front/input.h"
#include "doctest.h"
#include "front/call_front.h"
#include "front/known_items.h"
#include "front/lean_library.h"
#include "front/project_files.h"
#include "front/reports.h"

#include <cstdlib>
#include <fstream>
#include <sstream>

using namespace petrichor::tests;
namespace front = petrichor::compiler::front;

namespace {

const std::filesystem::path PROJECTS = "tests/front/projects";

std::string words_of(const wire::Bytes &p_bytes) {
	std::ostringstream text;
	wire::Reader from(p_bytes);
	for (uint32_t word; from.word(word);) {
		text << word << ' ';
	}
	return text.str();
}

void write_file(const std::filesystem::path &p_path, const wire::Bytes &p_bytes) {
	std::filesystem::create_directories(p_path.parent_path());
	std::ofstream file(p_path, std::ios::binary);
	file.write(reinterpret_cast<const char *>(p_bytes.data()), std::streamsize(p_bytes.size()));
}

// How an artifact names the declarations and bodies of each script, for front-check: the
// file, the number of the declaration in it, and the text.
void write_pieces(const std::filesystem::path &p_path, ProjectFiles &p_project) {
	std::ofstream file(p_path, std::ios::binary);
	for (const auto &script : p_project.decls().scripts()) {
		for (const auto &[text, piece] : front::pieces_of(script.outline->file.index(), p_project.decls(), p_project.tables())) {
			const auto *body = piece.if_is<wire::Piece::Body>();
			const wire::DeclId decl = body ? body->b.owner : piece.if_is<wire::Piece::Decl>()->d;
			file << decl.file << ' ' << decl.path << ' ' << text << '\n';
		}
	}
}

// A transcript with what paths lead to from the nodes of each class. The nodes that run a class
// are known by the `base` of each script, and where `extends` names a class or a file, the call
// for that asks for facts alone (lean/Front/Resolve.lean, inherited). None if anything lacks an
// answer, which is a failure.
std::optional<Transcript> with_nodes(ProjectFiles &p_project) {
	if (!lean_front()) {
		FAIL_CHECK("no PETRICHOR_LEAN_LIBRARY, which works out what each script extends");
		return std::nullopt;
	}
	const auto path_of = [&](uint32_t p_file) { return std::string(p_project.tables().paths.text(p_project.tables().paths.at(p_file))); };
	const front::ScriptInputs inputs(p_project.decls());
	Transcript bases;
	const bool ran = petrichor::compiler::base::run_on_stack(PETRICHOR_FRONT_STACK, [&] {
		for (const auto &script : p_project.decls().scripts()) {
			const uint32_t file = script.outline->file.index();
			const wire::Item item{ wire::Item::Base{ { file, 0 } } };
			const Called called = call_here(PETRICHOR_FRONT_ITEM, inputs.item(item).value(), &p_project.facts());
			if (called.status == PETRICHOR_FRONT_DONE && called.results == 1 && !called.unanswered) {
				bases.items.push_back({ item, called.answer });
				continue;
			}
			const std::string asked = called.unanswered ? words_of(wire::encode(*called.unanswered)) : "none";
			FAIL_CHECK(path_of(file) << ": what it extends is not worked out, status " << called.status << ", " << called.results << " results, question without an answer: " << asked);
		}
	});
	CHECK(ran);
	if (bases.items.size() != p_project.decls().scripts().size()) {
		return std::nullopt;
	}
	const KnownItems items(bases);
	std::optional<front::Missing> waits;
	Transcript transcript = p_project.transcript(&items, &waits);
	if (waits) {
		const wire::Item *item = std::get_if<wire::Item>(&*waits);
		const wire::Item::Base *of = item ? item->if_is<wire::Item::Base>() : nullptr;
		const std::string what = of ? "what declaration " + std::to_string(of->c.path) + " of " + path_of(of->c.file) + " extends" : "another item or an input of the engine";
		FAIL_CHECK("the answers about nodes lack " << what);
		return std::nullopt;
	}
	return transcript;
}

// A scene with a script that extends `p_base`, and a script that no scene has.
FileBytes actor_files(const std::string &p_base) {
	return {
		{ "parent.pet", "class_name ParentActor extends Node2D\n\nfunc _ready() -> void:\n\tprint($Name, $Missing)\n" },
		{ "child.pet", "extends " + p_base + "\n" },
		{ "actor.tscn", "[gd_scene format=3]\n\n[ext_resource type=\"Script\" path=\"res://child.pet\" id=\"1\"]\n\n[node name=\"Actor\" type=\"Node2D\"]\nscript = ExtResource(\"1\")\n\n[node name=\"Name\" type=\"Label\" parent=\".\"]\n" },
	};
}

// Where the transcripts go that front-check reads.
std::optional<std::filesystem::path> facts_folder() {
	const char *folder = std::getenv("PETRICHOR_FRONT_FACTS");
	return folder ? std::optional<std::filesystem::path>(folder) : std::nullopt;
}

// What the check and the build of a project ask of the engine too. No sample has a script of
// another language, whose class and members Lean works out itself there.
bool is_of_engine(const wire::Fact &p_fact) {
	using Kind = wire::Fact::Kind;
	switch (p_fact.kind()) {
		case Kind::HostClass:
		case Kind::HostNames:
		case Kind::HostMember:
		case Kind::HostEnum:
		case Kind::Builtin:
		case Kind::Operators:
			return true;
		default:
			return false;
	}
}

} // namespace

TEST_CASE("the facts of the sample projects are those worked out by hand") {
	if (!samples_folder()) {
		MESSAGE("no PETRICHOR_FRONT_SAMPLES, the folder that front-test writes");
		return;
	}
	int compared = 0;
	int of_engine = 0;
	for (const auto &entry : std::filesystem::directory_iterator(PROJECTS)) {
		const std::string name = entry.path().filename().string();
		CAPTURE(name);
		const std::optional<Transcript> expected = sample(name);
		CHECK(expected);
		if (!expected) {
			continue;
		}
		ProjectFiles project(entry.path(), &*expected);
		CHECK(project.numbered());
		const KnownItems items(*expected);
		const front::BuildFacts build(project.tables(), project.state().snapshot(), project.facts().parts().host);
		for (const Answered &answered : expected->facts) {
			const wire::Fact &fact = std::get<wire::Fact>(answered.question);
			wire::Bytes bytes;
			CHECK_FALSE(project.facts().answer(fact, items, bytes));
			const std::string question = words_of(wire::encode(answered.question));
			CAPTURE(question);
			CHECK(words_of(bytes) == words_of(answered.answer));
			compared++;
			if (is_of_engine(fact)) {
				wire::Bytes built;
				CHECK(build.answer(answered.question, built));
				CHECK(words_of(built) == words_of(answered.answer));
				of_engine++;
			}
		}
		if (const auto folder = facts_folder()) {
			write_file(*folder / (name + ".transcript"), project.transcript().encode());
			write_pieces(*folder / (name + ".pieces"), project);
		}
	}
	MESSAGE(compared << " facts compared");
	MESSAGE(of_engine << " of them also as a build answers them");
}

TEST_CASE("a project that takes over the tables of another one has the same facts" * doctest::test_suite("table-reuse")) {
	const auto facts = [](const ProjectFiles &p_project) {
		std::vector<std::pair<wire::Bytes, wire::Bytes>> all;
		for (const Answered &answered : p_project.transcript().facts) {
			all.emplace_back(wire::encode(answered.question), answered.answer);
		}
		return all;
	};
	std::unique_ptr<ProjectFiles> before;
	for (const auto &entry : std::filesystem::directory_iterator(PROJECTS)) {
		const std::string name = entry.path().filename().string();
		CAPTURE(name);
		const FileBytes files = files_in(entry.path());
		auto first = std::make_unique<ProjectFiles>(files, before.get());
		// The tables have all of its names and paths now, so the numbers are the same.
		before = std::make_unique<ProjectFiles>(files, first.get());
		const auto expected = facts(*first);
		first.reset();
		CHECK(expected.size() > 10000);
		CHECK(facts(*before) == expected);
	}
	// One that has its own tables has as many.
	const std::filesystem::path scene = std::filesystem::path(PROJECTS) / "scene";
	CHECK(facts(ProjectFiles(scene)).size() == facts(ProjectFiles(files_in(scene), before.get())).size());
}

// docs/spec 06 §6.6.2
TEST_CASE("the nodes of a script run the classes that it extends") {
	if (!lean_front()) {
		return;
	}
	for (const std::string base : { "ParentActor", "\"parent.pet\"", "Node2D" }) {
		CAPTURE(base);
		ProjectFiles project(actor_files(base), nullptr);
		const std::optional<Transcript> transcript = with_nodes(project);
		if (!transcript) {
			continue;
		}
		const wire::ClassRef parent{ wire::ClassRef::Script{ { project.tables().paths.intern("res://parent.pet").index(), 0 } } };
		const auto found = [&](const char *p_path) {
			const wire::Bytes *bytes = transcript->fact({ wire::Fact::Nodes{ parent, p_path } });
			return bytes ? words_of(*bytes) : "none";
		};
		wire::Nodes name;
		name.hits.push_back({ project.tables().names.intern("Label").index(), std::nullopt });
		wire::Nodes missing;
		missing.missing.push_back(project.tables().paths.intern("res://actor.tscn").index());
		const bool above = base != "Node2D";
		CHECK(found("Name") == (above ? words_of(wire::encode(name)) : "none"));
		CHECK(found("Missing") == (above ? words_of(wire::encode(missing)) : "none"));
	}
}

TEST_CASE("a transcript tells of a base that its answers about nodes lack") {
	ProjectFiles project(actor_files("ParentActor"), nullptr);
	const KnownItems nothing{ Transcript() };
	std::optional<front::Missing> waits;
	project.transcript(&nothing, &waits);
	const wire::Item *item = waits ? std::get_if<wire::Item>(&*waits) : nullptr;
	const wire::Item::Base *base = item ? item->if_is<wire::Item::Base>() : nullptr;
	CHECK(base);
	if (base) {
		CHECK(base->c.file == project.tables().paths.intern("res://child.pet").index());
	}
}

// Transcripts and inputs of real scripts, for front-check and for measurements.
TEST_CASE("projects that the environment names are written down") {
	const auto folder = facts_folder();
	if (!folder) {
		MESSAGE("no PETRICHOR_FRONT_FACTS");
		return;
	}
	const std::vector<RealProject> projects = real_projects();
	if (projects.empty()) {
		MESSAGE("no PETRICHOR_FRONT_PROJECTS, which `python tests/compiler/real_projects.py` prints");
	}
	for (const RealProject &real : projects) {
		const std::string &name = real.name;
		// That of an earlier run must not stand in for one that fails now.
		std::filesystem::remove(*folder / (name + ".transcript"));
		CHECK_MESSAGE(!real.files.empty(), name << " is not prepared, see tests/compiler/real_projects.py");
		if (real.files.empty()) {
			continue;
		}
		ProjectFiles project(real.files, nullptr);
		const std::optional<Transcript> transcript = with_nodes(project);
		if (!transcript) {
			continue;
		}
		write_file(*folder / (name + ".transcript"), transcript->encode());
		write_pieces(*folder / (name + ".pieces"), project);
		// The inputs of an earlier run can have other numbers.
		std::filesystem::remove_all(*folder / name);
		const front::ScriptInputs inputs(project.decls());
		size_t declarations = 0;
		for (const auto &[file, decls] : transcript->decls) {
			write_file(*folder / name / (std::to_string(file) + ".file"), inputs.whole(file));
			declarations += decls.size();
		}
		MESSAGE(name << ": " << transcript->decls.size() << " scripts with the prelude, " << declarations << " declarations, " << transcript->facts.size() << " facts");
	}
}
