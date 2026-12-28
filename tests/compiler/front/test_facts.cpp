#include "compiler/base/stack.h"
#include "compiler/front/input.h"
#include "doctest.h"
#include "front/lean_library.h"
#include "front/project_files.h"
#include "front/reports.h"
#include "front/solver.h"

#include <cstdlib>
#include <fstream>
#include <map>
#include <sstream>

using namespace petrichor::tests;
namespace front = petrichor::compiler::front;

namespace {

const std::filesystem::path PROJECTS = "tests/front/projects";

// What the items of a sample were worked out to.
class KnownItems final : public petrichor::compiler::front::Items {
public:
	explicit KnownItems(const Transcript &p_transcript) {
		for (const Answered &answered : p_transcript.items) {
			answers_.emplace(wire::encode(std::get<wire::Item>(answered.question)), answered.answer);
		}
	}
	const wire::Bytes *find(const wire::Item &p_item) const override {
		const auto found = answers_.find(wire::encode(p_item));
		return found == answers_.end() ? nullptr : &found->second;
	}

private:
	std::map<wire::Bytes, wire::Bytes> answers_;
};

class StoredItems final : public front::Items {
public:
	explicit StoredItems(const front::Store &p_store) :
			store_(p_store) {}
	const wire::Bytes *find(const wire::Item &p_item) const override {
		const front::Result *result = store_.right(wire::encode(p_item));
		return result ? &result->answer : nullptr;
	}

private:
	const front::Store &store_;
};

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

// Where the transcripts go that front-check reads.
std::optional<std::filesystem::path> facts_folder() {
	const char *folder = std::getenv("PETRICHOR_FRONT_FACTS");
	return folder ? std::optional<std::filesystem::path>(folder) : std::nullopt;
}

} // namespace

TEST_CASE("the facts of the sample projects are those worked out by hand") {
	if (!samples_folder()) {
		MESSAGE("no PETRICHOR_FRONT_SAMPLES, the folder that front-test writes");
		return;
	}
	int compared = 0;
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
		for (const Answered &answered : expected->facts) {
			wire::Bytes bytes;
			CHECK_FALSE(project.facts().answer(std::get<wire::Fact>(answered.question), items, bytes));
			const std::string question = words_of(wire::encode(answered.question));
			CAPTURE(question);
			CHECK(words_of(bytes) == words_of(answered.answer));
			compared++;
		}
		if (const auto folder = facts_folder()) {
			write_file(*folder / (name + ".transcript"), project.transcript().encode());
			write_pieces(*folder / (name + ".pieces"), project);
		}
	}
	MESSAGE(compared << " facts compared");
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
		CHECK_MESSAGE(!real.files.empty(), name << " is not prepared, see tests/compiler/real_projects.py");
		if (real.files.empty()) {
			continue;
		}
		ProjectFiles project(real.files, nullptr);
		// Which class stands on a node rests on the bases, which Lean works out.
		front::Store store;
		const front::ScriptInputs inputs(project.decls());
		if (lean_front()) {
			front::Solver solver(lean_front(), store);
			CHECK(petrichor::compiler::base::run_on_stack(PETRICHOR_FRONT_STACK, [&] {
				solver.set_state(project.facts(), inputs);
				for (const auto &script : project.decls().scripts()) {
					CHECK(std::holds_alternative<front::Done>(solver.items(inputs.heads(script.outline->file.index()), front::StopFlag{ front::Stop::No })));
				}
			}));
		}
		const StoredItems items(store);
		const Transcript transcript = project.transcript(lean_front() ? &items : nullptr);
		write_file(*folder / (name + ".transcript"), transcript.encode());
		write_pieces(*folder / (name + ".pieces"), project);
		// The inputs of an earlier run can have other numbers.
		std::filesystem::remove_all(*folder / name);
		size_t declarations = 0;
		for (const auto &[file, decls] : transcript.decls) {
			write_file(*folder / name / (std::to_string(file) + ".file"), inputs.whole(file));
			declarations += decls.size();
		}
		MESSAGE(name << ": " << transcript.decls.size() << " scripts with the prelude, " << declarations << " declarations, " << transcript.facts.size() << " facts");
	}
}
