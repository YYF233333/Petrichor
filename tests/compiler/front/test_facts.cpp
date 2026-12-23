#include "compiler/front/input.h"
#include "doctest.h"
#include "front/project_files.h"

#include <cstdlib>
#include <fstream>
#include <map>
#include <sstream>

using namespace petrichor::tests;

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
		const ProjectFiles project(entry.path(), {}, &*expected);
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
		}
	}
	MESSAGE(compared << " facts compared");
}

TEST_CASE("a project that takes over the tables of another one has the same facts") {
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

// Transcripts and inputs of real scripts, for front-check and for measurements:
// PETRICHOR_FRONT_PROJECTS has the folders, with `;` between them.
TEST_CASE("projects that the environment names are written down") {
	const char *projects = std::getenv("PETRICHOR_FRONT_PROJECTS");
	const auto folder = facts_folder();
	if (!projects || !folder) {
		MESSAGE("no PETRICHOR_FRONT_PROJECTS or PETRICHOR_FRONT_FACTS");
		return;
	}
	std::istringstream list(projects);
	for (std::string path; std::getline(list, path, ';');) {
		ProjectOptions options;
		options.assume_files = true;
		const ProjectFiles project(path, options);
		const std::string name = std::filesystem::path(path).filename().string();
		const Transcript transcript = project.transcript();
		write_file(*folder / (name + ".transcript"), transcript.encode());
		const petrichor::compiler::front::ScriptInputs inputs(project.decls());
		size_t declarations = 0;
		for (const auto &[file, decls] : transcript.decls) {
			write_file(*folder / name / (std::to_string(file) + ".file"), inputs.file(file));
			declarations += decls.size();
		}
		MESSAGE(name << ": " << transcript.decls.size() << " scripts, " << declarations << " declarations, " << transcript.facts.size() << " facts, " << project.assumed() << " files taken to be there");
	}
}
