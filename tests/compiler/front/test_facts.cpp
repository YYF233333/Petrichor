#include "compiler/front/input.h"
#include "doctest.h"
#include "front/project_files.h"

#include <cstdlib>
#include <fstream>
#include <sstream>

using namespace petrichor::tests;

namespace {

const std::filesystem::path PROJECTS = "tests/front/projects";

class NoItems final : public petrichor::compiler::front::Items {
public:
	const wire::Bytes *find(const wire::Item &) const override { return nullptr; }
};

// Whether the answer needs the facts about scenes.
bool of_scenes(const Answered &p_answered) {
	const wire::Fact &fact = std::get<wire::Fact>(p_answered.question);
	switch (fact.kind()) {
		case wire::Fact::Kind::Nodes:
		case wire::Fact::Kind::Sharers:
		case wire::Fact::Kind::Saved:
			return true;
		case wire::Fact::Kind::Autoloads: {
			std::vector<wire::Autoload> autoloads;
			bool found = !wire::decode(p_answered.answer, autoloads);
			for (const wire::Autoload &autoload : autoloads) {
				found = found || autoload.resource.if_is<wire::Resource::Scene>();
			}
			return found;
		}
		case wire::Fact::Kind::Resource: {
			wire::Resource resource;
			return wire::decode(p_answered.answer, resource) && resource.if_is<wire::Resource::Scene>();
		}
		default:
			return false;
	}
}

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
	int left_out = 0;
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
		for (const Answered &answered : expected->facts) {
			if (of_scenes(answered)) {
				left_out++;
				continue;
			}
			wire::Bytes bytes;
			CHECK_FALSE(project.facts().answer(std::get<wire::Fact>(answered.question), NoItems(), bytes));
			const std::string question = words_of(wire::encode(answered.question));
			CAPTURE(question);
			CHECK(words_of(bytes) == words_of(answered.answer));
			compared++;
		}
		if (const auto folder = facts_folder()) {
			write_file(*folder / (name + ".transcript"), project.transcript().encode());
		}
	}
	MESSAGE(compared << " facts compared, " << left_out << " about scenes left out");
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
