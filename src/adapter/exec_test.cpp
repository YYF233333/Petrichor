#include "adapter/exec_test.h"

#include "adapter/pet_script.h"
#include "exec/script.h"

#include <godot_cpp/classes/file_access.hpp>
#include <godot_cpp/core/class_db.hpp>

#include <atomic>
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

std::atomic<bool> recording{ false };
std::vector<int64_t> marks;

String text(const std::string &p_text) {
	return String::utf8(p_text.c_str(), int64_t(p_text.size()));
}

} // namespace

void PetTask::_bind_methods() {
	ClassDB::bind_method(D_METHOD("is_done"), &PetTask::is_done);
	ClassDB::bind_method(D_METHOD("is_asleep"), &PetTask::is_asleep);
	ClassDB::bind_method(D_METHOD("exit_kind"), &PetTask::exit_kind);
	ClassDB::bind_method(D_METHOD("result"), &PetTask::result);
	ClassDB::bind_method(D_METHOD("stop"), &PetTask::stop);
}

String PetTask::exit_kind() const {
	if (!is_done()) {
		return String();
	}
	const k::ExitKind exit = record->outcome.exit;
	return exit == k::ExitKind::OK ? "ok" : (exit == k::ExitKind::FAULT ? "fault" : "stop");
}

Variant PetTask::result() const {
	if (!is_done()) {
		return Variant();
	}
	const exec::Image &image = record->task->image();
	const exec::Outcome &out = record->outcome;
	switch (out.exit) {
		case k::ExitKind::OK: {
			const exec::EntryInfo &info = image.entry(uint32_t(image.find_entry(record->entry)));
			return info.contract->outputs.empty() ? Variant() : Runtime::to_variant(image, info.contract->outputs[0], out.values.data());
		}
		case k::ExitKind::STOP:
			return int64_t(out.values[0]);
		default:
			return text(Runtime::fault_text(image, out.values[0]));
	}
}

void PetTask::stop() {
	if (record) {
		Runtime::get().stop(*record, 0);
	}
}

void PetExecTest::_bind_methods() {
	ClassDB::bind_static_method("PetExecTest", D_METHOD("allow_unadmitted", "allow"), &PetExecTest::allow_unadmitted);
	ClassDB::bind_static_method("PetExecTest", D_METHOD("run_cases", "runs", "dir"), &PetExecTest::run_cases);
	ClassDB::bind_static_method("PetExecTest", D_METHOD("start_task", "script", "entry", "args"), &PetExecTest::start_task);
	ClassDB::bind_static_method("PetExecTest", D_METHOD("last_report"), &PetExecTest::last_report);
	ClassDB::bind_static_method("PetExecTest", D_METHOD("depth"), &PetExecTest::depth);
	ClassDB::bind_static_method("PetExecTest", D_METHOD("record_stack", "record"), &PetExecTest::record_stack);
	ClassDB::bind_static_method("PetExecTest", D_METHOD("stack_marks"), &PetExecTest::stack_marks);
	ClassDB::bind_static_method("PetExecTest", D_METHOD("notify_on_thread", "stack_bytes", "object", "what"), &PetExecTest::notify_on_thread);
}

void PetExecTest::allow_unadmitted(bool p_allow) {
	PetLoader::unadmitted = p_allow;
}

PackedStringArray PetExecTest::run_cases(const String &p_runs, const String &p_dir) {
	PackedStringArray out;
	std::vector<exec::ScriptCase> cases;
	std::string error;
	if (!exec::parse_cases(p_runs.utf8().get_data(), cases, error)) {
		out.push_back(text("FAIL " + error));
		return out;
	}
	for (const exec::ScriptCase &c : cases) {
		std::string name = c.program.substr(0, c.program.size() - 2);
		for (char &ch : name) {
			ch = ch == '/' ? '-' : ch;
		}
		const PackedByteArray bytes = FileAccess::get_file_as_bytes(p_dir.path_join(text(name + ".petk")));
		const std::string got = exec::run_case(c, bytes.ptr(), size_t(bytes.size()));
		const auto trimmed = [](const std::string &s) {
			const size_t start = s.find_first_not_of(' ');
			return start == std::string::npos ? std::string() : s.substr(start);
		};
		const std::string line = std::to_string(c.line);
		out.push_back(text(trimmed(got) == trimmed(c.expect) ? "ok " + line : "FAIL " + line + " " + c.program + " " + c.entry + "\n  want " + c.expect + "\n  got  " + got));
	}
	return out;
}

Ref<PetTask> PetExecTest::start_task(const Ref<Script> &p_script, const String &p_entry, const Array &p_args) {
	const Ref<PetScript> script = p_script;
	ERR_FAIL_COND_V(script.is_null() || !script->image, Ref<PetTask>());
	const int32_t entry = script->image->find_entry(p_entry.utf8().get_data());
	ERR_FAIL_COND_V_MSG(entry < 0 || !script->image->entry(uint32_t(entry)).parks, Ref<PetTask>(), "no task body " + p_entry);
	std::vector<const Variant *> args;
	for (int64_t i = 0; i < p_args.size(); i++) {
		args.push_back(&p_args[i]);
	}
	String why;
	Ref<PetTask> task;
	task.instantiate();
	task->record = Runtime::get().start(script->image, uint32_t(entry), nullptr, args.data(), int(args.size()), why);
	ERR_FAIL_COND_V_MSG(!task->record, Ref<PetTask>(), why);
	return task;
}

String PetExecTest::last_report() {
	return text(Runtime::get().last_report);
}

int64_t PetExecTest::depth() {
	return exec::this_thread().depth;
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
