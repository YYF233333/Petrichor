#include "adapter/runtime.h"

#include "adapter/crossing.h"
#include "adapter/engine.h"
#include "adapter/pet_script.h"
#include "adapter/statics.h"
#include "exec/function.h"
#include "exec/sigma.h"
#include "library/bind.h"
#include "library/hold.h"
#include "library/native.h"
#include "library/value.h"
#include "ops/ops.h"

#include <godot_cpp/classes/class_db_singleton.hpp>
#include <godot_cpp/core/object.hpp>
#include <godot_cpp/godot.hpp>
#include <godot_cpp/variant/callable_custom.hpp>
#include <godot_cpp/variant/utility_functions.hpp>

#include <algorithm>
#include <atomic>
#include <cstring>

using namespace godot;

namespace petrichor {

namespace {

using exec::Slot;
using exec::ValueKind;

using exec::NO_SITE;
// spec §4.1.3 第 2 点.
constexpr int64_t MAX_DEPTH = 1024;

Slot make_fault(const char *p_kind) {
	return Runtime::fault(p_kind);
}

ValueKind kind_of(const exec::Image &p_image, k::TyId p_type) {
	k::TyId inner = exec::NO_TYPE;
	return p_image.kind(p_type, inner);
}

bool starts_with(const std::string &p_text, const char *p_prefix) {
	return p_text.rfind(p_prefix, 0) == 0;
}

Object *object(Slot p_id) {
	return p_id ? ObjectDB::get_instance(p_id) : nullptr;
}

TaskRecord *running_task() {
	const Ctx &ctx = current_ctx();
	return ctx.run ? reinterpret_cast<TaskRecord *>(uintptr_t(ctx.n)) : nullptr;
}

// The context and the program while a run goes on, and those before it after.
struct Entered {
	Ctx saved;
	const Within within;
	Entered(Ctx p_ctx, const exec::Image &p_image) :
			saved(current_ctx()), within(p_image) { current_ctx() = p_ctx; }
	~Entered() { current_ctx() = saved; }
};

class WaitCallable : public CallableCustom {
public:
	uint64_t ticket;

	explicit WaitCallable(uint64_t p_ticket) :
			ticket(p_ticket) {}

	static bool equal(const CallableCustom *p_a, const CallableCustom *p_b) {
		return static_cast<const WaitCallable *>(p_a)->ticket == static_cast<const WaitCallable *>(p_b)->ticket;
	}
	static bool less(const CallableCustom *p_a, const CallableCustom *p_b) {
		return static_cast<const WaitCallable *>(p_a)->ticket < static_cast<const WaitCallable *>(p_b)->ticket;
	}

	uint32_t hash() const override { return uint32_t(ticket ^ (ticket >> 32)); }
	String get_as_text() const override { return "<Petrichor wait>"; }
	CompareEqualFunc get_compare_equal_func() const override { return &WaitCallable::equal; }
	CompareLessFunc get_compare_less_func() const override { return &WaitCallable::less; }
	// A revoked wait answers false, so that an emission already under way
	// skips it (docs/engine-facts.md, emission snapshot).
	bool is_valid() const override { return Runtime::get().ticket_live(ticket); }
	ObjectID get_object() const override { return ObjectID(); }
	void call(const Variant **p_args, int p_count, Variant &r_return, GDExtensionCallError &r_error) const override {
		r_error = { GDEXTENSION_CALL_OK, 0, 0 };
		Runtime::get().wake(ticket, p_args, p_count);
	}
};

// The texts that a program gives to its errors, in assert() and expect(), each by
// the number in the uppermost bits of its fault. The oldest go when there are many:
// such an error shows its kind alone.
constexpr int MESSAGE_SHIFT = 44;

class Messages {
	static constexpr size_t KEPT = 1024;
	std::mutex mutex;
	uint64_t last = 0;
	std::pair<uint64_t, std::string> kept[KEPT];

public:
	uint64_t keep(std::string p_text) {
		const std::lock_guard<std::mutex> lock(mutex);
		last = last + 1 < uint64_t(1) << (64 - MESSAGE_SHIFT) ? last + 1 : 1;
		kept[last % KEPT] = { last, std::move(p_text) };
		return last;
	}
	// As it follows the name of the error, or nothing.
	std::string find(uint64_t p_number) {
		const std::lock_guard<std::mutex> lock(mutex);
		const auto &[number, text] = kept[p_number % KEPT];
		return p_number && number == p_number && !text.empty() ? ": " + text : "";
	}
} messages;

uint64_t kind_of_fault(Slot p_fault) {
	return (p_fault >> 32 & ((1u << (MESSAGE_SHIFT - 32)) - 1)) - 1;
}

// "ok(1)", "stop(reason0)", "fault(CallDepth)".
std::string outcome_text(const exec::Image &p_image, const std::string &p_entry, const exec::Outcome &p_outcome) {
	if (p_outcome.status == exec::Outcome::STUCK) {
		return "stuck";
	}
	switch (p_outcome.exit) {
		case k::ExitKind::OK: {
			std::string text;
			size_t at = 0;
			for (k::TyId t : p_image.entry(uint32_t(p_image.find_entry(p_entry))).contract->outputs) {
				Variant value;
				const bool out = Runtime::to_variant(p_image, t, p_outcome.values.data() + at, value);
				text += (text.empty() ? "" : ", ") + (out ? std::string(value.stringify().utf8().get_data()) : std::string(Runtime::gone(p_image, t)));
				at += p_image.width(t);
			}
			return "ok(" + text + ")";
		}
		case k::ExitKind::STOP:
			return "stop(reason" + std::to_string(p_outcome.values[0]) + ")";
		default: {
			const uint64_t kind = kind_of_fault(p_outcome.values[0]);
			return "fault(" + std::string(kind < ops::FAULTS_COUNT ? ops::FAULTS[kind].name : "?") + ")";
		}
	}
}

} // namespace

Ctx &current_ctx() {
	thread_local Ctx ctx;
	return ctx;
}

namespace {

thread_local const exec::Image *naming = nullptr;

} // namespace

Within::Within(const exec::Image &p_image) :
		outer(naming) {
	naming = &p_image;
}

Within::~Within() {
	naming = outer;
}

const exec::Image *Within::image() {
	return naming;
}

Runtime &Runtime::get() {
	static Runtime runtime;
	return runtime;
}

void Runtime::clear() {
	clear_engine();
	for (size_t i = 0; i < waits.size(); i++) {
		close_wait(uint64_t(waits[i].generation) << 32 | i);
	}
	std::lock_guard<std::mutex> lock(mutex);
	waits.clear();
	tasks.clear();
	wait_sites.clear();
	start_sites.clear();
	object_sites.clear();
}

// Σ ------------------------------------------------------------------------------

bool Runtime::check_sigma(const exec::Image &p_image, std::string &r_error) {
	return exec::check_sigma(p_image, GodotFacts(), r_error);
}

// Storage families -------------------------------------------------------------

bool Runtime::bind_storage(const exec::Image &p_image, uint32_t p_storage, const Types &p_types, exec::StorageFns &r_fns, std::string &r_error) {
	const Within within(p_image);
	const k::Storage &st = p_image.program().storages[p_storage];
	const std::string name = p_image.str(st.name);
	if (library::has_row(name)) {
		return library::bind_storage(p_image, p_storage, p_types, r_fns, r_error);
	}
	// rt.callable[F]: a call may enter the function. That of a method needs the
	// binding of its receiver.
	if (name == "rt.callable" && p_types.size() == 1 && p_types[0]->kind == ValueKind::FUNC) {
		const auto callable = [](exec::Thread &, void *, const Slot *p_key, Slot *r_out) {
			const exec::BindingRef *receiver = exec::receiver_of(p_key[0]);
			r_out[0] = !receiver || PetInstance::bound(receiver->binding), r_out[1] = 1;
		};
		r_fns = { callable, callable, [](exec::Thread &, void *, const Slot *, const Slot *, Slot *) {}, nullptr };
		return true;
	}
	if (is_static_row(name) && p_types.empty()) {
		return bind_static(p_image, p_storage, r_fns, r_error);
	}
	if (!p_types.empty()) {
		r_error = "the run time has no storage family " + p_image.row_text(st.name, st.targs);
		return false;
	}
	if (starts_with(name, "member.")) {
		return bind_member(p_image, p_storage, r_fns, r_error);
	}
	// Read-only: a load and a check read alike, and nothing swaps.
	using Load = void (*)(exec::Thread &, void *, const Slot *, Slot *);
	const auto read_only = [&](Load p_load, void *p_context) {
		r_fns = { p_load, p_load, [](exec::Thread &, void *, const Slot *, const Slot *, Slot *) {}, p_context };
		return true;
	};
	if (name == "rt.depth") {
		return read_only([](exec::Thread &p_thread, void *, const Slot *, Slot *r_out) { r_out[0] = Slot(p_thread.depth), r_out[1] = 1; }, nullptr);
	}
	if (name == "rt.object_alive") {
		return read_only([](exec::Thread &, void *, const Slot *p_key, Slot *r_out) { r_out[0] = p_key[0] && gdextension_interface::object_get_instance_from_id(p_key[0]), r_out[1] = 1; }, nullptr);
	}
	// rt.binding_live.C: whether the binding that a reference of C carries
	// still holds (spec §8.2.2).
	if (starts_with(name, "rt.binding_live.")) {
		if (st.locators.size() != 1 || kind_of(p_image, st.locators[0]) != ValueKind::BINDING) {
			r_error = name + " takes one reference of a bound class";
			return false;
		}
		return read_only([](exec::Thread &, void *, const Slot *p_key, Slot *r_out) { r_out[0] = PetInstance::bound(p_key[1]) != nullptr, r_out[1] = 1; }, nullptr);
	}
	// plan(t): Full(r) once a stop for reason r is planned.
	if (name == "rt.task_plan") {
		return read_only([](exec::Thread &, void *, const Slot *p_key, Slot *r_out) {
			const TaskRecord *task = reinterpret_cast<const TaskRecord *>(uintptr_t(p_key[0]));
			r_out[0] = task->stop_reason, r_out[1] = task->stop_planned;
		},
				nullptr);
	}
	r_error = "the run time has no storage family " + name;
	return false;
}

namespace {

template <class T>
void keep_text(const std::string &p_text, std::shared_ptr<const void> &r_kept, Slot &r_value) {
	const auto text = std::make_shared<const T>(godot_string(p_text));
	r_value = 0;
	std::memcpy(&r_value, text.get(), sizeof(T));
	r_kept = text;
}

} // namespace

bool Runtime::make_text(exec::k::Lit::Kind p_kind, const std::string &p_text, std::shared_ptr<const void> &r_kept, Slot &r_value) {
	if (p_kind == exec::k::Lit::STR) {
		keep_text<String>(p_text, r_kept, r_value);
	} else if (p_kind == exec::k::Lit::NAME) {
		keep_text<StringName>(p_text, r_kept, r_value);
	} else {
		keep_text<NodePath>(p_text, r_kept, r_value);
	}
	return true;
}

bool Runtime::bind_prim(const exec::Image &p_image, uint32_t p_prim, const Types &p_types, exec::PrimFn &r_fn, std::string &r_error) {
	const Within within(p_image);
	return library::bind_prim(p_image, p_prim, p_types, r_fn, r_error);
}

exec::TypeRecords &Runtime::records() {
	static struct : exec::TypeRecords {
		void hold(exec::TypeRecord &r_type) override {
			const library::Holding holding = library::holding_of(r_type);
			r_type.copy = holding.copy;
			r_type.drop = holding.drop;
			if (r_type.kind == ValueKind::FUNC) {
				r_type.copy = exec::hold_function;
				r_type.drop = exec::drop_function;
			}
			if (r_type.kind == ValueKind::TASK) {
				r_type.drop = [](const exec::TypeRecord &, Slot *p_task) { get().release(reinterpret_cast<TaskRecord *>(uintptr_t(*p_task))); };
			}
		}
	} all;
	return all;
}

// Requests -----------------------------------------------------------------------

// Each row has the line that ops.txt makes for its name, which the loader
// checked first (check_sigma): its name carries its static argument
// (rt.fail.SlotEmpty for rt.fail[K]), and its replies come in the table's
// order.
bool Runtime::bind_request(const exec::Image &p_image, uint32_t p_request, const Types &p_types, exec::RequestFn &r_fn, std::string &r_error) {
	const Within within(p_image);
	const k::Request &r = p_image.program().requests[p_request];
	const std::string name = p_image.str(r.name);
	if (library::has_row(name)) {
		return library::bind_request(p_image, p_request, p_types, r_fn, r_error);
	}
	if (starts_with(name, "engine.") || is_engine_row(name)) {
		return bind_engine(p_image, p_request, r_fn, r_error);
	}
	if (is_static_row(name)) {
		return bind_ensure_class(p_image, p_request, p_types, r_fn, r_error);
	}
	std::lock_guard<std::mutex> lock(mutex);
	if (!p_types.empty()) {
		// object.new[C](Type[C]): an object with the binding of the program's
		// own class C, whose members nothing has set yet.
		const std::string cls = p_types[0]->text;
		if (name != "object.new" || p_types.size() != 1) {
			r_error = "the run time has no " + p_image.row_text(r.name, r.targs);
			return false;
		}
		if (p_image.request_text(p_request) != "request object.new[" + cls + "](Type[" + cls + "]) yields { made(" + cls + ") failed(Fault) fault }") {
			r_error = "the run time's line for object.new is another";
			return false;
		}
		if (p_types[0]->kind != ValueKind::BINDING) {
			r_error = "object.new makes objects of a script's class";
			return false;
		}
		const ProgramClasses *classes = ProgramClasses::of(p_image, r_error);
		const ScriptClass *made = classes ? classes->find(cls) : nullptr;
		if (!made) {
			r_error = classes ? "an object of " + cls + ", a class of another file, is not implemented yet" : r_error;
			return false;
		}
		object_sites.push_back({ &p_image, made });
		r_fn = { &Runtime::object_new, &object_sites.back() };
		return true;
	}
	// rt.fail_with.K(Site, String) borrow [1] { failed(Fault) fault }: raises it with
	// a text of the program.
	if (starts_with(name, "rt.fail_with.")) {
		const ops::Fault *kind = ops::find_fault(name.substr(std::strlen("rt.fail_with.")));
		if (!kind || p_image.request_text(p_request) != "request " + name + "(Site, String) borrow [1] { failed(Fault) fault }") {
			r_error = "the run time's line for " + name + " is another";
			return false;
		}
		r_fn = { &Runtime::fail_with, reinterpret_cast<void *>(uintptr_t(kind - ops::FAULTS)) };
		return true;
	}
	// rt.fail.K(Site) fails K { failed(Fault) fault }: raises the ProgramError
	// K at the site.
	if (r.fails) {
		r_fn = { &Runtime::fail, reinterpret_cast<void *>(uintptr_t(ops::find_fault(p_image.str(*r.fails)) - ops::FAULTS)) };
		return true;
	}
	const auto after = [&](const char *p_prefix) { return split_member(std::string_view(name).substr(std::strlen(p_prefix))); };
	// task.wait_signal.Class.signal(source) { waiting(Ticket[P]) failed(Fault) fault }
	if (starts_with(name, "task.wait_signal.")) {
		wait_sites.push_back({ after("task.wait_signal.").second, 0, 1 });
		r_fn = { &Runtime::wait_signal, &wait_sites.back() };
		return true;
	}
	// task.start.E(Ctx, C) { started(Task[R]) failed(Fault) fault }: E, a task
	// body of the program, on its receiver.
	if (starts_with(name, "task.start.")) {
		const int32_t entry = p_image.find_entry(name.substr(std::strlen("task.start.")));
		const k::Contract *c = entry < 0 ? nullptr : p_image.entry(uint32_t(entry)).contract;
		if (!c || !c->final || c->ctxs.size() != 1 || c->ctxs[0] != k::ExecCtx::RUN || r.params != c->inputs) {
			r_error = "it starts no task body of the program on its receiver";
			return false;
		}
		StartSite site{ &p_image, uint32_t(entry), 0, false, 0, 1 };
		for (k::TyId t : r.params) {
			site.width += p_image.width(t);
		}
		site.method = kind_of(p_image, r.params[1]) == ValueKind::BINDING;
		start_sites.push_back(site);
		r_fn = { &Runtime::task_start, &start_sites.back() };
		return true;
	}
	// task.detach(Task, C): C keeps the task in root(b) of the binding its
	// reference carries.
	if (name == "task.detach") {
		if (r.params.size() != 2 || kind_of(p_image, r.params[1]) != ValueKind::BINDING) {
			r_error = "task.detach keeps the task in root(b) of a reference of a bound class";
			return false;
		}
		r_fn = { &Runtime::task_detach, nullptr };
		return true;
	}
	if (name == "task.release") {
		r_fn = { &Runtime::task_release, nullptr };
		return true;
	}
	r_error = "the run time has no request " + name;
	return false;
}

uint32_t Runtime::fail_with(exec::Thread &, void *p_context, const Slot *p_args, Slot *r_payload) {
	r_payload[0] = messages.keep(utf8_of(*reinterpret_cast<const String *>(p_args + 1))) << MESSAGE_SHIFT | (uint64_t(uintptr_t(p_context)) + 1) << 32 | uint32_t(p_args[0]);
	return 0;
}

uint32_t Runtime::fail(exec::Thread &, void *p_context, const Slot *p_args, Slot *r_payload) {
	r_payload[0] = (uint64_t(uintptr_t(p_context)) + 1) << 32 | uint32_t(p_args[0]);
	return 0;
}

uint32_t Runtime::object_new(exec::Thread &, void *p_site, const Slot *, Slot *r_payload) {
	const ObjectSite &site = *static_cast<const ObjectSite *>(p_site);
	const PetInstance *instance = PetScript::make(*site.image, *site.cls);
	if (!instance) {
		r_payload[0] = make_fault("NullFromEngine");
		return 1;
	}
	r_payload[0] = instance->id;
	r_payload[1] = instance->binding;
	return 0;
}

// Tasks and waits ------------------------------------------------------------------

uint32_t Runtime::wait_signal(exec::Thread &, void *p_context, const Slot *p_args, Slot *r_payload) {
	const WaitSite &site = *static_cast<const WaitSite *>(p_context);
	TaskRecord *task = running_task();
	if (!task) {
		r_payload[0] = make_fault("TaskNotOwner");
		return site.failed;
	}
	const uint64_t ticket = get().open_wait(task, p_args[0], site.signal);
	if (!ticket) {
		r_payload[0] = make_fault("SignalSourceGone");
		return site.failed;
	}
	r_payload[0] = ticket;
	return site.waiting;
}

// Registers the wait with a connection of its own, without CONNECT_ONE_SHOT:
// the engine would drop that before it calls, also from another thread
// (docs/engine-facts.md, E7). The callable takes the ticket itself.
uint64_t Runtime::open_wait(TaskRecord *p_task, uint64_t p_source, const StringName &p_signal) {
	Object *source = object(p_source);
	if (!source) {
		return 0;
	}
	uint64_t ticket;
	Callable callable;
	{
		std::lock_guard<std::mutex> lock(mutex);
		size_t index = 0;
		while (index < waits.size() && waits[index].live) {
			index++;
		}
		if (index == waits.size()) {
			waits.emplace_back();
		}
		Wait &w = waits[index];
		w.generation++;
		ticket = uint64_t(w.generation) << 32 | index;
		w.live = true;
		w.task = p_task;
		w.thread = std::this_thread::get_id();
		w.source = p_source;
		w.signal = p_signal;
		w.callable = Callable(memnew(WaitCallable(ticket)));
		callable = w.callable;
	}
	if (source->connect(p_signal, callable) != OK) {
		close_wait(ticket);
		return 0;
	}
	return ticket;
}

bool Runtime::ticket_live(uint64_t p_ticket) {
	std::lock_guard<std::mutex> lock(mutex);
	const size_t index = uint32_t(p_ticket);
	return index < waits.size() && waits[index].live && waits[index].generation == uint32_t(p_ticket >> 32);
}

void Runtime::close_wait(uint64_t p_ticket) {
	Callable callable;
	StringName signal;
	uint64_t source;
	{
		std::lock_guard<std::mutex> lock(mutex);
		const size_t index = uint32_t(p_ticket);
		if (index >= waits.size() || !waits[index].live || waits[index].generation != uint32_t(p_ticket >> 32)) {
			return;
		}
		Wait &w = waits[index];
		w.live = false;
		callable = w.callable;
		signal = w.signal;
		source = w.source;
		w.callable = Callable();
	}
	if (Object *o = object(source)) {
		if (o->is_connected(signal, callable)) {
			o->disconnect(signal, callable);
		}
	}
}

std::shared_ptr<TaskRecord> Runtime::find(TaskRecord *p_task) {
	std::lock_guard<std::mutex> lock(mutex);
	for (const std::shared_ptr<TaskRecord> &t : tasks) {
		if (t.get() == p_task) {
			return t;
		}
	}
	return nullptr;
}

void Runtime::forget(TaskRecord *p_task) {
	std::shared_ptr<TaskRecord> last; // Destroyed after the lock.
	std::lock_guard<std::mutex> lock(mutex);
	for (size_t i = 0; i < tasks.size(); i++) {
		if (tasks[i].get() == p_task) {
			last = std::move(tasks[i]);
			tasks.erase(tasks.begin() + i);
			break;
		}
	}
}

void Runtime::wake(uint64_t p_ticket, const Variant **p_args, int p_count) {
	TaskRecord *sleeper;
	{
		std::lock_guard<std::mutex> lock(mutex);
		const size_t index = uint32_t(p_ticket);
		if (index >= waits.size() || !waits[index].live || waits[index].generation != uint32_t(p_ticket >> 32)) {
			return;
		}
		// Another thread's emission reaches the wait but takes nothing
		// (spec §5.3.6 第 1 点).
		if (waits[index].thread != std::this_thread::get_id()) {
			sleeper = nullptr;
		} else {
			sleeper = waits[index].task;
		}
	}
	if (!sleeper) {
		last_report = "ProgramError: a signal emitted on another thread reached the wait of a task, which goes on waiting";
		UtilityFunctions::push_error(godot_string(last_report));
		return;
	}
	close_wait(p_ticket);
	const std::shared_ptr<TaskRecord> task = find(sleeper);
	if (!task || task->ticket != p_ticket) {
		return;
	}
	task->ticket = 0;
	// At depth 1024 the task takes its park's deep arm, which raises CallDepth
	// and hands on or releases what it holds (Task::resume).
	exec::Thread &thread = exec::this_thread();
	const exec::Image &image = task->task->image();
	const k::TyId type = task->task->resume_type();
	std::vector<Slot> value;
	if (kind_of(image, type) != ValueKind::TUPLE && !(p_count == 1 && to_slots(image, type, *p_args[0], value))) {
		exec::Outcome out;
		out.exit = k::ExitKind::FAULT;
		out.values = { make_fault("SignalSourceGone") };
		settle(task, out);
		return;
	}
	exec::Outcome out;
	{
		Entered in({ Slot(uintptr_t(task.get())), 1 }, image);
		out = task->task->resume(thread, value.data());
	}
	settle(task, std::move(out));
}

void Runtime::settle(const std::shared_ptr<TaskRecord> &p_task, exec::Outcome p_outcome) {
	if (p_outcome.status == exec::Outcome::PARKED) {
		p_task->ticket = p_outcome.ticket;
		return;
	}
	p_task->outcome = std::move(p_outcome);
	p_task->done = true;
	const exec::Image &image = p_task->task->image();
	if (p_task->outcome.status == exec::Outcome::STUCK) {
		report_stuck(p_task->entry);
	} else if (p_task->outcome.exit == k::ExitKind::FAULT) {
		report(image, p_task->outcome.values[0], p_task->entry);
	}
	if (log_tasks) {
		task_log.push_back(p_task->entry + " " + outcome_text(image, p_task->entry, p_task->outcome));
	}
	finish(image, p_task->outcome);
	if (!p_task->held) {
		forget(p_task.get());
	}
}

// What a final exit hands to the finisher is let go, the last one first (spec
// §4.2.1).
void Runtime::finish(const exec::Image &p_image, const exec::Outcome &p_outcome) {
	for (auto at = p_outcome.hand.rbegin(); at != p_outcome.hand.rend(); ++at) {
		if (const exec::TypeRecord &type = p_image.record(at->first); type.drop) {
			std::vector<Slot> value = at->second;
			type.drop(type, value.data());
		}
	}
}

void Runtime::stop(TaskRecord &p_task, uint64_t p_reason) {
	if (p_task.done) {
		return;
	}
	if (!p_task.task->asleep() || running_task() == &p_task) {
		if (!p_task.stop_planned) {
			p_task.stop_planned = true;
			p_task.stop_reason = p_reason;
		}
		return;
	}
	close_wait(p_task.ticket);
	p_task.ticket = 0;
	const std::shared_ptr<TaskRecord> task = find(&p_task);
	exec::Outcome out;
	{
		Entered in({ Slot(uintptr_t(&p_task)), 1 }, p_task.task->image());
		out = p_task.task->stop(exec::this_thread(), p_reason);
	}
	settle(task, std::move(out));
}

void Runtime::close_root(uint64_t p_binding) {
	std::vector<std::shared_ptr<TaskRecord>> owned;
	{
		std::lock_guard<std::mutex> lock(mutex);
		for (const std::shared_ptr<TaskRecord> &t : tasks) {
			if (!t->done && (t->root == p_binding || t->receiver == p_binding)) {
				owned.push_back(t);
			}
		}
	}
	for (const std::shared_ptr<TaskRecord> &t : owned) {
		stop(*t, OWNER_FREED);
	}
}

void Runtime::release(TaskRecord *p_task) {
	p_task->held = false;
	if (p_task->done) {
		forget(p_task);
	} else if (!p_task->root) {
		stop(*p_task, REQUESTED);
	}
}

TaskRecord *Runtime::start(const StartSite &p_site, exec::Thread &p_thread, const Slot *p_args) {
	std::shared_ptr<TaskRecord> task = std::make_shared<TaskRecord>();
	task->thread = std::this_thread::get_id();
	task->entry = p_site.image->entry(p_site.entry).name;
	task->owner = { p_args[0], p_args[1] };
	task->receiver = p_site.method ? p_args[3] : 0;
	std::vector<Slot> args(p_args, p_args + p_site.width);
	args[0] = Slot(uintptr_t(task.get()));
	args[1] = 1;
	task->task = exec::Task::make(p_site.image->shared_from_this(), p_site.entry, args.data());
	{
		std::lock_guard<std::mutex> lock(mutex);
		tasks.push_back(task);
	}
	exec::Outcome out;
	{
		Entered in({ args[0], 1 }, *p_site.image);
		out = task->task->start(p_thread);
	}
	settle(task, std::move(out));
	return task.get();
}

// A task is started for the context that asks, its direct owner (spec
// §5.3.1). It runs to its first park or its end before the handle comes
// back; a fault on the way ends the task, not the asker.
uint32_t Runtime::task_start(exec::Thread &p_thread, void *p_context, const Slot *p_args, Slot *r_payload) {
	const StartSite &site = *static_cast<const StartSite *>(p_context);
	const char *fault = p_thread.depth >= MAX_DEPTH ? "CallDepth" : (site.method && !PetInstance::bound(p_args[3]) ? "BindingTerminated" : nullptr);
	if (fault) {
		r_payload[0] = make_fault(fault);
		return site.failed;
	}
	r_payload[0] = Slot(uintptr_t(get().start(site, p_thread, p_args)));
	return site.started;
}

// Moves the task to root(b) of the binding that the reference carries, which
// must hold, asked by the task's direct owner on its thread (spec §5.3.1).
uint32_t Runtime::task_detach(exec::Thread &, void *, const Slot *p_args, Slot *r_payload) {
	TaskRecord *task = reinterpret_cast<TaskRecord *>(uintptr_t(p_args[0]));
	const bool owner = !task->root && task->owner == current_ctx() && task->thread == std::this_thread::get_id();
	const char *fault = !owner ? "TaskNotOwner" : (!PetInstance::bound(p_args[2]) ? "BindingTerminated" : nullptr);
	if (fault) {
		r_payload[0] = make_fault(fault);
		return 1;
	}
	task->root = p_args[2];
	return 0;
}

uint32_t Runtime::task_release(exec::Thread &, void *, const Slot *p_args, Slot *) {
	get().release(reinterpret_cast<TaskRecord *>(uintptr_t(p_args[0])));
	return 0;
}

// The host's entries -----------------------------------------------------------------

namespace {

// The first block's parameters as the host fills them: the Ctx, the owner,
// the arguments in turn. The owner of a bound class carries the binding the
// host enters on (spec §8.2.2).
bool arguments(const exec::Image &p_image, uint32_t p_entry, const PetInstance &p_self, Ctx p_ctx, const Variant **p_args, int p_count, std::vector<Slot> &r_slots, bool &r_dying, GDExtensionCallError &r_error) {
	const Within within(p_image);
	const std::vector<std::pair<k::VarId, k::TyId>> &params = p_image.program().entries[p_entry].blocks[0].params;
	r_slots = { p_ctx.n, p_ctx.run, p_self.id };
	if (params.size() >= 2 && kind_of(p_image, params[1].second) == ValueKind::BINDING) {
		r_slots.push_back(p_self.binding);
	}
	if (size_t(p_count) != params.size() - 2) {
		r_error.error = size_t(p_count) < params.size() - 2 ? GDEXTENSION_CALL_ERROR_TOO_FEW_ARGUMENTS : GDEXTENSION_CALL_ERROR_TOO_MANY_ARGUMENTS;
		r_error.expected = int32_t(params.size() - 2);
		return false;
	}
	// Where the values begin that the entry gets with a hold of its own, and lets
	// go: the receiver, unless the entry only borrows it, and the arguments.
	std::vector<std::pair<size_t, const exec::TypeRecord *>> given;
	if (const exec::TypeRecord &self = p_image.record(params[1].second); self.holds) {
		// One that is being destroyed takes no hold, and still runs (spec §4.2.2 第 2 点).
		r_dying = !library::hold_object(p_self.id);
		if (!r_dying) {
			given.emplace_back(2, &self);
		}
	}
	for (int i = 0; i < p_count; i++) {
		const k::TyId type = params[size_t(i) + 2].second;
		const size_t start = r_slots.size();
		if (!Runtime::to_slots(p_image, type, *p_args[i], r_slots)) {
			const Crossing *c = find_crossing(p_image.record(type));
			r_error.error = GDEXTENSION_CALL_ERROR_INVALID_ARGUMENT;
			r_error.argument = i;
			r_error.expected = c ? c->type : Variant::NIL;
			// The entry does not run, so nobody else lets the ones before it go.
			for (const auto &[at, held] : given) {
				if (held->drop) {
					held->drop(*held, r_slots.data() + at);
				}
			}
			return false;
		}
		given.emplace_back(start, &p_image.record(type));
	}
	return true;
}

std::atomic<uint64_t> next_sync{ 1 };

} // namespace

Slot Runtime::run_static(exec::Thread &p_thread, const exec::Image &p_image, uint32_t p_entry) {
	const std::shared_ptr<const exec::Image> keep = p_image.shared_from_this();
	const Ctx ctx{ next_sync++, 0 };
	const Slot args[2] = { ctx.n, ctx.run };
	exec::Outcome out;
	{
		Entered in(ctx, p_image);
		out = exec::run_sync(p_thread, p_image, p_entry, args);
	}
	finish(p_image, out);
	if (out.status == exec::Outcome::STUCK) {
		report_stuck(p_image.entry(p_entry).name);
		return fault("StaticFailed");
	}
	return out.exit == k::ExitKind::FAULT ? out.values[0] : 0;
}

Variant Runtime::call(const exec::Image &p_image, uint32_t p_entry, const PetInstance &p_self, const Variant **p_args, int p_count, GDExtensionCallError &r_error) {
	// The engine reads all three, whatever the first says
	// (core/object/script_language_extension.h:949-958; 6b1d992).
	r_error = { GDEXTENSION_CALL_OK, 0, 0 };
	// The run may end the binding it runs on, set_script deleting the script
	// instance and with it the last reference to the script that holds the
	// image (core/object/object.cpp:1060-1062,
	// core/object/script_language_extension.h:1038-1039; 6b1d992).
	const std::shared_ptr<const exec::Image> keep = p_image.shared_from_this();
	const Ctx ctx{ next_sync++, 0 };
	std::vector<Slot> slots;
	bool is_dying = false;
	if (!arguments(p_image, p_entry, p_self, ctx, p_args, p_count, slots, is_dying, r_error)) {
		return Variant();
	}
	std::optional<library::Dying> dying;
	if (is_dying) {
		dying.emplace(p_self.id);
	}
	exec::Outcome out;
	{
		Entered in(ctx, p_image);
		exec::Thread &thread = exec::this_thread();
		const Lending lending(thread, p_self.id);
		out = exec::run_sync(thread, p_image, p_entry, slots.data());
	}
	finish(p_image, out);
	const exec::EntryInfo &info = p_image.entry(p_entry);
	if (out.status == exec::Outcome::STUCK) {
		report_stuck(info.name);
		return Variant();
	}
	if (out.exit == k::ExitKind::FAULT) {
		report(p_image, out.values[0], info.name);
	}
	if (out.exit != k::ExitKind::OK) {
		return Variant();
	}
	const std::vector<k::TyId> &outputs = info.contract->outputs;
	Variant result;
	if (!outputs.empty()) {
		if (!to_variant(p_image, outputs[0], out.values.data(), result)) {
			report(p_image, fault(gone(p_image, outputs[0])), info.name);
		}
		if (const exec::TypeRecord &given = p_image.record(outputs[0]); given.drop) {
			given.drop(given, out.values.data());
		}
	}
	return result;
}

// Values ---------------------------------------------------------------------------

bool Runtime::to_variant(const exec::Image &p_image, k::TyId p_type, const Slot *p_slots, Variant &r_value) {
	const Within within(p_image);
	const Crossing *c = find_crossing(p_image.record(p_type));
	if (!c) {
		r_value = Variant();
		return true;
	}
	return c->give(p_image.record(p_type), p_slots, r_value);
}

const char *Runtime::gone(const exec::Image &p_image, k::TyId p_type) {
	return p_image.record(p_type).kind == ValueKind::BINDING ? "BindingTerminated" : "ObjectFreed";
}

bool Runtime::to_slots(const exec::Image &p_image, k::TyId p_type, const Variant &p_value, std::vector<Slot> &r_out) {
	const Within within(p_image);
	const Crossing *c = find_crossing(p_image.record(p_type));
	if (!c) {
		return false;
	}
	const size_t at = r_out.size();
	r_out.resize(at + p_image.width(p_type));
	return c->receive(p_image.record(p_type), p_value, r_out.data() + at);
}

// A Fault is the site where it arose, in the image that raised it, then the row of
// ops::FAULTS, and the number of its message.
Slot Runtime::fault(const char *p_kind, uint32_t p_site) {
	const ops::Fault *kind = ops::find_fault(p_kind);
	return (uint64_t(kind - ops::FAULTS) + 1) << 32 | p_site;
}

std::string Runtime::fault_text(const exec::Image &p_image, Slot p_fault) {
	const uint64_t kind = kind_of_fault(p_fault);
	const uint32_t site = uint32_t(p_fault);
	std::string text = "ProgramError: ";
	text += kind < ops::FAULTS_COUNT ? ops::FAULTS[kind].name : "?";
	if (site != NO_SITE) {
		text += " at " + p_image.site(site);
	}
	return text;
}

void Runtime::report(const exec::Image &p_image, Slot p_fault, const std::string &p_entry) {
	say(p_image, p_fault, " (" + p_entry + ")", messages.find(p_fault >> MESSAGE_SHIFT));
}

void Runtime::refuse(const exec::Image &p_image, const char *p_kind, uint32_t p_site, const std::string &p_what) {
	say(p_image, fault(p_kind, p_site), "", " (" + p_what + ")");
}

// `p_entry` is in last_report alone: the engine shows the function of the place.
void Runtime::say(const exec::Image &p_image, Slot p_fault, const std::string &p_entry, const std::string &p_what) {
	const uint32_t site = uint32_t(p_fault);
	const std::string text = fault_text(p_image, p_fault);
	last_report = text + p_entry + p_what;
	const uint32_t line = site == NO_SITE ? 0 : p_image.line(site);
	const std::string path = line ? utf8_of(PetScript::source_path(&p_image)) : "";
	if (path.empty()) {
		UtilityFunctions::push_error(godot_string(last_report));
		return;
	}
	// As GDScript's errors: the engine shows the file and the line, and the
	// editor goes there. The site names its function before the `#`.
	const std::string &place = p_image.site(site);
	const std::string what = text.substr(0, text.size() - place.size() - std::strlen(" at ")) + p_what;
	gdextension_interface::print_script_error(what.c_str(), place.substr(0, place.rfind('#')).c_str(), path.c_str(), int32_t(line), true);
}

// Only a program that no checker admitted gets stuck (exec::Outcome::STUCK).
void Runtime::report_stuck(const std::string &p_entry) {
	last_report = "the run of " + p_entry + " did what admission rules out (a stop without a stop arm, or a park in sync(i)) and is dropped";
	UtilityFunctions::push_error(godot_string(last_report));
}

} // namespace petrichor
