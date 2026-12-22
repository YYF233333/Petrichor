#include "admit/front.h"
#include "admit/stack.h"
#include "compiler/base/stack.h"
#include "compiler/front/input.h"
#include "doctest.h"
#include "front/project_files.h"

#include <cstdlib>
#include <fstream>
#include <thread>

#ifdef _WIN32
#define WIN32_LEAN_AND_MEAN
#define NOMINMAX
#include <windows.h>
#else
#include <dlfcn.h>
#endif

using namespace petrichor::tests;
namespace base = petrichor::compiler::base;
namespace front = petrichor::compiler::front;

namespace {

// The front end of the Lean library that PETRICHOR_LEAN_LIBRARY names, or null
// (`scons lean_library` builds it).
PetrichorFront lean_front() {
	static const PetrichorFront loaded = []() -> PetrichorFront {
		const char *path = std::getenv("PETRICHOR_LEAN_LIBRARY");
		if (!path) {
			MESSAGE("no PETRICHOR_LEAN_LIBRARY, the library that `scons lean_library` builds");
			return nullptr;
		}
#ifdef _WIN32
		const HMODULE module = LoadLibraryW(std::filesystem::absolute(path).wstring().c_str());
		PetrichorFront found = module ? reinterpret_cast<PetrichorFront>(GetProcAddress(module, PETRICHOR_FRONT_SYMBOL)) : nullptr;
#else
		void *module = dlopen(std::filesystem::absolute(path).c_str(), RTLD_NOW | RTLD_LOCAL);
		PetrichorFront found = module ? reinterpret_cast<PetrichorFront>(dlsym(module, PETRICHOR_FRONT_SYMBOL)) : nullptr;
#endif
		CHECK_MESSAGE(found, "the Lean library does not load");
		return found;
	}();
	return loaded;
}

class NoItems final : public front::Items {
public:
	const wire::Bytes *find(const wire::Item &) const override { return nullptr; }
};

struct Called {
	int status = -1;
	wire::Bytes answer;
	wire::Bytes said;
	int results = 0;
	int questions = 0;
};

// Makes one call on this thread. Without facts every answer is empty.
Called call_here(PetrichorFrontJob p_job, const wire::Bytes &p_input, const front::Facts *p_facts) {
	struct Host {
		const front::Facts *facts;
		wire::Bytes answer;
		int questions = 0;
	} host{ p_facts, {}, 0 };
	Called called;
	called.status = lean_front()(
			p_job, p_input.data(), p_input.size(), [](void *p_context, const uint8_t *p_question, size_t p_size, PetrichorBytes *r_answer) {
				Host &asked = *static_cast<Host *>(p_context);
				asked.questions++;
				asked.answer.clear();
				wire::Question question;
				if (asked.facts && wire::decode(wire::Bytes(p_question, p_question + p_size), question)) {
					if (const wire::Fact *fact = std::get_if<wire::Fact>(&question)) {
						asked.facts->answer(*fact, NoItems(), asked.answer);
					}
				}
				*r_answer = { asked.answer.data(), asked.answer.size() }; },
			&host,
			[](void *p_context, const PetrichorBytes *p_answer, const PetrichorBytes *p_said) {
				Called &result = *static_cast<Called *>(p_context);
				result.results++;
				result.answer.assign(p_answer->data, p_answer->data + p_answer->size);
				result.said.assign(p_said->data, p_said->data + p_said->size);
			},
			&called);
	called.questions = host.questions;
	return called;
}

Called call(PetrichorFrontJob p_job, const wire::Bytes &p_input, const front::Facts *p_facts) {
	Called called;
	CHECK(base::run_on_stack(PETRICHOR_FRONT_STACK, [&] { called = call_here(p_job, p_input, p_facts); }));
	return called;
}

// PETRICHOR_FRONT_TEXTS, for messages.
wire::Bytes texts_input(const std::vector<wire::View> &p_types) {
	wire::Bytes input = wire::encode(std::optional<wire::DeclId>());
	write(input, p_types);
	return input;
}

const std::vector<wire::View> TWO_TYPES = {
	wire::View{ wire::View::Array{ wire::Box<wire::View>(wire::View{ wire::View::Builtin{ wire::Builtin::Int } }) } },
	wire::View{ wire::View::Void{} },
};
const std::vector<std::optional<std::string>> TWO_TEXTS = { "Array[int]", "void" };

// A project of one script, in a folder of its own below build/.
std::filesystem::path project_of(const std::string &p_name, const std::string &p_script) {
	const std::filesystem::path folder = std::filesystem::path("build/tests") / p_name;
	std::filesystem::create_directories(folder);
	std::ofstream(folder / "main.pet", std::ios::binary) << p_script;
	return folder;
}

} // namespace

TEST_CASE("a call of the Lean front end works from its input and gives its result once") {
	if (!lean_front()) {
		return;
	}
	const Called called = call(PETRICHOR_FRONT_TEXTS, texts_input(TWO_TYPES), nullptr);
	CHECK(called.status == PETRICHOR_FRONT_DONE);
	CHECK(called.results == 1);
	CHECK(called.said.empty());
	std::vector<std::optional<std::string>> texts;
	CHECK(wire::decode(called.answer, texts));
	CHECK(texts == TWO_TEXTS);
}

TEST_CASE("an input that the job does not take is refused without a result") {
	if (!lean_front()) {
		return;
	}
	wire::Bytes shorter = texts_input(TWO_TYPES);
	shorter.resize(shorter.size() - 4);
	for (const auto &refused : { std::make_pair(PETRICHOR_FRONT_TEXTS, shorter), std::make_pair(PETRICHOR_FRONT_FILE, shorter), std::make_pair(PETRICHOR_FRONT_ITEM, wire::Bytes()) }) {
		CAPTURE(int(refused.first));
		const Called called = call(refused.first, refused.second, nullptr);
		CHECK(called.status == PETRICHOR_FRONT_BAD_INPUT);
		CHECK(called.results == 0);
	}
}

TEST_CASE("a thread with an ordinary stack is refused before Lean runs") {
	if (!lean_front()) {
		return;
	}
	Called called;
	CHECK(base::run_on_stack(16 * 1024 * 1024, [&] { called = call_here(PETRICHOR_FRONT_TEXTS, texts_input(TWO_TYPES), nullptr); }));
	CHECK(called.status == PETRICHOR_FRONT_SMALL_STACK);
	CHECK(called.results == 0);
	CHECK(called.questions == 0);
}

TEST_CASE("calls on several threads do not disturb each other") {
	if (!lean_front()) {
		return;
	}
	std::vector<Called> last(4);
	std::vector<std::thread> threads;
	for (Called &result : last) {
		threads.emplace_back([&result] {
			base::run_on_stack(PETRICHOR_FRONT_STACK, [&] {
				for (int i = 0; i < 200; i++) {
					result = call_here(PETRICHOR_FRONT_TEXTS, texts_input(TWO_TYPES), nullptr);
				}
			});
		});
	}
	for (std::thread &thread : threads) {
		thread.join();
	}
	for (const Called &result : last) {
		std::vector<std::optional<std::string>> texts;
		CHECK(wire::decode(result.answer, texts));
		CHECK(texts == TWO_TEXTS);
	}
}

// Lean goes over a list by recursion (admit/front.h).
TEST_CASE("a list of 100,000 items in a script does not use up the stack") {
	if (!lean_front()) {
		return;
	}
	std::string script = "const NUMBERS = [";
	for (int i = 0; i < 100000; i++) {
		script += "0, ";
	}
	const ProjectFiles project(project_of("long-list", script + "]\n"));
	const uint32_t file = project.decls().scripts().back().outline->file.index();
	const wire::Bytes input = front::ScriptInputs(project.decls()).file(file);
	const Called called = call(PETRICHOR_FRONT_FILE, input, &project.facts());
	CHECK(called.status == PETRICHOR_FRONT_DONE);
	CHECK(called.questions > 0);
	wire::FileSaid said;
	CHECK(wire::decode(called.said, said));

	// With no answer to any question the call ends too.
	CHECK(call(PETRICHOR_FRONT_FILE, input, nullptr).status == PETRICHOR_FRONT_DONE);
}
