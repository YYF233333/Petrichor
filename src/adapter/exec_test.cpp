#include "adapter/exec_test.h"

#include "adapter/admit.h"
#include "adapter/pet_script.h"
#include "adapter/runtime.h"
#include "exec/script.h"

#ifdef TOOLS_ENABLED
#include "adapter/editor/editor_project.h"
#include "adapter/editor/scene_compare.h"

#include <godot_cpp/classes/engine.hpp>
#endif

#include <godot_cpp/classes/file_access.hpp>
#include <godot_cpp/core/class_db.hpp>
#include <godot_cpp/variant/utility_functions.hpp>

#include <atomic>
#include <cstring>
#include <mutex>
#include <utility>
#include <vector>

#ifdef _WIN32
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#else
#include <pthread.h>
#endif

using namespace godot;

namespace petrichor {

namespace {

// A test can read a worker's report from the main thread.
std::mutex log_mutex;
std::string report;
std::atomic<bool> logging{ false };
std::vector<std::string> endings;

std::atomic<bool> recording{ false };
std::vector<int64_t> marks;

// The artifact of a Core-E file. False, with Lean's reason as an error, where it rejects it.
bool admit_file(const String &p_path, std::vector<uint8_t> &r_artifact) {
	const PackedByteArray text = FileAccess::get_file_as_bytes(p_path);
	std::string why;
	const bool ok = admit_core_e(text.ptr(), size_t(text.size()), r_artifact, why);
	if (!ok) {
		UtilityFunctions::push_error(vformat("%s does not load: %s", p_path, godot_string(why)));
	}
	return ok;
}

} // namespace

void PetExecTest::_bind_methods() {
	ClassDB::bind_static_method("PetExecTest", D_METHOD("run_cases", "runs", "dir"), &PetExecTest::run_cases);
	ClassDB::bind_static_method("PetExecTest", D_METHOD("load_core_e", "path"), &PetExecTest::load_core_e);
	ClassDB::bind_static_method("PetExecTest", D_METHOD("admit_core_e", "text"), &PetExecTest::admit_core_e);
	ClassDB::bind_static_method("PetExecTest", D_METHOD("check_project"), &PetExecTest::check_project);
	ClassDB::bind_static_method("PetExecTest", D_METHOD("hold_checks", "hold"), &PetExecTest::hold_checks);
	ClassDB::bind_static_method("PetExecTest", D_METHOD("compare_scenes"), &PetExecTest::compare_scenes);
	ClassDB::bind_static_method("PetExecTest", D_METHOD("load_fixture", "path"), &PetExecTest::load_fixture);
	ClassDB::bind_static_method("PetExecTest", D_METHOD("log_tasks", "log"), &PetExecTest::log_tasks);
	ClassDB::bind_static_method("PetExecTest", D_METHOD("task_log"), &PetExecTest::task_log);
	ClassDB::bind_static_method("PetExecTest", D_METHOD("last_report"), &PetExecTest::last_report);
	ClassDB::bind_static_method("PetExecTest", D_METHOD("take_report"), &PetExecTest::take_report);
	ClassDB::bind_static_method("PetExecTest", D_METHOD("live_nodes"), &PetExecTest::live_nodes);
	ClassDB::bind_static_method("PetExecTest", D_METHOD("depth"), &PetExecTest::depth);
	ClassDB::bind_static_method("PetExecTest", D_METHOD("finds_binding", "handle"), &PetExecTest::finds_binding);
	ClassDB::bind_static_method("PetExecTest", D_METHOD("record_stack", "record"), &PetExecTest::record_stack);
	ClassDB::bind_static_method("PetExecTest", D_METHOD("stack_marks"), &PetExecTest::stack_marks);
	ClassDB::bind_static_method("PetExecTest", D_METHOD("notify_on_thread", "stack_bytes", "object", "what"), &PetExecTest::notify_on_thread);
}

PackedStringArray PetExecTest::run_cases(const String &p_runs, const String &p_dir) {
	PackedStringArray out;
	std::vector<exec::ScriptCase> cases;
	std::string error;
	if (!exec::parse_cases(p_runs.utf8().get_data(), cases, error)) {
		out.push_back(godot_string("FAIL " + error));
		return out;
	}
	for (const exec::ScriptCase &c : cases) {
		std::string name = c.program.substr(0, c.program.size() - 2);
		for (char &ch : name) {
			ch = ch == '/' ? '-' : ch;
		}
		const PackedByteArray bytes = FileAccess::get_file_as_bytes(p_dir.path_join(godot_string(name + ".petk")));
		const std::string got = exec::run_case(c, bytes.ptr(), size_t(bytes.size()));
		const auto trimmed = [](const std::string &s) {
			const size_t start = s.find_first_not_of(' ');
			return start == std::string::npos ? std::string() : s.substr(start);
		};
		const std::string line = std::to_string(c.line);
		out.push_back(godot_string(trimmed(got) == trimmed(c.expect) ? "ok " + line : "FAIL " + line + " " + c.program + " " + c.entry + "\n  want " + c.expect + "\n  got  " + got));
	}
	return out;
}

Ref<Script> PetExecTest::load_core_e(const String &p_path) {
	std::vector<uint8_t> artifact;
	return admit_file(p_path, artifact) ? PetScript::of_artifact(artifact.data(), artifact.size(), p_path) : Ref<PetScript>();
}

Ref<Script> PetExecTest::load_fixture(const String &p_path) {
	std::vector<uint8_t> artifact;
	if (p_path.get_extension() != "e") {
		const PackedByteArray bytes = FileAccess::get_file_as_bytes(p_path);
		artifact.assign(bytes.ptr(), bytes.ptr() + bytes.size());
	} else if (!admit_file(p_path, artifact)) {
		return Ref<Script>();
	}
	return PetScript::of_artifact(artifact.data(), artifact.size(), p_path, {}, true);
}

String PetExecTest::check_project() {
#ifdef TOOLS_ENABLED
	EditorProject *project = Engine::get_singleton()->is_editor_hint() ? EditorProject::get() : nullptr;
	return project ? godot_string(project->check_all()) : String();
#else
	return String();
#endif
}

void PetExecTest::hold_checks(bool p_hold) {
#ifdef TOOLS_ENABLED
	if (EditorProject *project = Engine::get_singleton()->is_editor_hint() ? EditorProject::get() : nullptr) {
		project->hold_checks(p_hold);
	}
#endif
}

PackedStringArray PetExecTest::compare_scenes() {
#ifdef TOOLS_ENABLED
	return petrichor::compare_scenes();
#else
	return PackedStringArray();
#endif
}

PackedByteArray PetExecTest::admit_core_e(const PackedByteArray &p_text) {
	std::vector<uint8_t> artifact;
	std::string why;
	PackedByteArray out;
	if (petrichor::admit_core_e(p_text.ptr(), size_t(p_text.size()), artifact, why)) {
		out.resize(int64_t(artifact.size()));
		std::memcpy(out.ptrw(), artifact.data(), artifact.size());
	} else {
		UtilityFunctions::push_error(godot_string(why));
	}
	return out;
}

bool PetExecTest::logging_tasks() {
	return logging;
}

void PetExecTest::record_task(const std::string &p_end) {
	std::lock_guard<std::mutex> lock(log_mutex);
	endings.push_back(p_end);
}

void PetExecTest::log_tasks(bool p_log) {
	std::lock_guard<std::mutex> lock(log_mutex);
	logging = p_log;
	endings.clear();
}

PackedStringArray PetExecTest::task_log() {
	PackedStringArray out;
	std::lock_guard<std::mutex> lock(log_mutex);
	for (const std::string &line : endings) {
		out.push_back(godot_string(line));
	}
	return out;
}

void PetExecTest::record_report(const std::string &p_report) {
	std::lock_guard<std::mutex> lock(log_mutex);
	report = p_report;
}

String PetExecTest::last_report() {
	std::lock_guard<std::mutex> lock(log_mutex);
	return godot_string(report);
}

String PetExecTest::take_report() {
	std::lock_guard<std::mutex> lock(log_mutex);
	return godot_string(std::exchange(report, {}));
}

int64_t PetExecTest::live_nodes() {
	return exec::live_nodes();
}

int64_t PetExecTest::depth() {
	return exec::this_thread().depth;
}

bool PetExecTest::finds_binding(int64_t p_handle) {
	return PetInstance::live(uint64_t(p_handle));
}

void PetExecTest::record_stack(bool p_record) {
	marks.clear();
	recording = p_record;
}

PackedInt64Array PetExecTest::stack_marks() {
	PackedInt64Array out;
	for (int64_t m : marks) {
		out.push_back(m);
	}
	return out;
}

void PetExecTest::mark_stack() {
	if (recording) {
		volatile char here = 0;
		marks.push_back(int64_t(reinterpret_cast<uintptr_t>(&here)));
		marks.push_back(exec::this_thread().depth);
	}
}

namespace {

struct Notify {
	Object *object;
	int32_t what;
};

void notify(Notify *p_notify) {
	p_notify->object->notification(p_notify->what);
}

} // namespace

void PetExecTest::notify_on_thread(int64_t p_stack_bytes, Object *p_object, int64_t p_what) {
	ERR_FAIL_NULL(p_object);
	Notify job{ p_object, int32_t(p_what) };
#ifdef _WIN32
	const HANDLE thread = CreateThread(
			nullptr, SIZE_T(p_stack_bytes), [](LPVOID p_job) -> DWORD {
				notify(static_cast<Notify *>(p_job));
				return 0;
			},
			&job, STACK_SIZE_PARAM_IS_A_RESERVATION, nullptr);
	ERR_FAIL_NULL(thread);
	WaitForSingleObject(thread, INFINITE);
	CloseHandle(thread);
#else
	pthread_attr_t attr;
	pthread_attr_init(&attr);
	pthread_attr_setstacksize(&attr, size_t(p_stack_bytes));
	pthread_t thread;
	const int error = pthread_create(&thread, &attr, [](void *p_job) -> void * {
		notify(static_cast<Notify *>(p_job));
		return nullptr; }, &job);
	pthread_attr_destroy(&attr);
	ERR_FAIL_COND(error != 0);
	pthread_join(thread, nullptr);
#endif
}

} // namespace petrichor
