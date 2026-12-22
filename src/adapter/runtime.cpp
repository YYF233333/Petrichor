#include "adapter/runtime.h"

#include "adapter/pet_script.h"
#include "exec/sigma.h"
#include "ops/ops.h"

#include <godot_cpp/classes/class_db_singleton.hpp>
#include <godot_cpp/core/object.hpp>
#include <godot_cpp/godot.hpp>
#include <godot_cpp/variant/callable_custom.hpp>
#include <godot_cpp/variant/utility_functions.hpp>

#include <atomic>
#include <cstring>

using namespace godot;

namespace petrichor {

namespace {

using exec::Slot;
using exec::ValueKind;

constexpr uint32_t NO_SITE = 0xFFFFFFFF;
// spec §4.1.3 第 2 点.
constexpr int64_t MAX_DEPTH = 1024;
constexpr size_t MAX_ENGINE_ARGS = 8;

Slot make_fault(const char *p_kind) {
	return Runtime::fault(p_kind);
}

ValueKind kind_of(const exec::Image &p_image, k::TyId p_type) {
	k::TyId inner = exec::NO_TYPE;
	return p_image.kind(p_type, inner);
}

std::string name_of(const exec::Image &p_image, k::TyId p_type) {
	const k::TyNode::Named *n = p_type < p_image.program().types.size() ? p_image.program().types[p_type].if_is<k::TyNode::Named>() : nullptr;
	return n && n->args.empty() ? p_image.str(n->name) : std::string();
}

bool starts_with(const std::string &p_text, const char *p_prefix) {
	return p_text.rfind(p_prefix, 0) == 0;
}

ValueKind kind_for(int64_t p_type) {
	return p_type == Variant::INT ? ValueKind::INT : (p_type == Variant::BOOL ? ValueKind::BOOL : (p_type == Variant::OBJECT ? ValueKind::OBJECT : ValueKind::OTHER));
}

Object *object(Slot p_id) {
	return p_id ? ObjectDB::get_instance(p_id) : nullptr;
}

TaskRecord *running_task() {
	const Ctx &ctx = current_ctx();
	return ctx.run ? reinterpret_cast<TaskRecord *>(uintptr_t(ctx.n)) : nullptr;
}

// The context while a run goes on, and the one before it after.
struct Entered {
	Ctx saved;
	explicit Entered(Ctx p_ctx) :
			saved(current_ctx()) { current_ctx() = p_ctx; }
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
		r_error.error = GDEXTENSION_CALL_OK;
		Runtime::get().wake(ticket, p_args, p_count);
	}
};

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
				text += (text.empty() ? "" : ", ") + (out ? std::string(value.stringify().utf8().get_data()) : std::string("BindingTerminated"));
				at += p_image.width(t);
			}
			return "ok(" + text + ")";
		}
		case k::ExitKind::STOP:
			return "stop(reason" + std::to_string(p_outcome.values[0]) + ")";
		default: {
			const uint64_t kind = (p_outcome.values[0] >> 32) - 1;
			return "fault(" + std::string(kind < ops::FAULTS_COUNT ? ops::FAULTS[kind].name : "?") + ")";
		}
	}
}

} // namespace

Ctx &current_ctx() {
	thread_local Ctx ctx;
	return ctx;
}

Runtime &Runtime::get() {
	static Runtime runtime;
	return runtime;
}

void Runtime::clear() {
	for (size_t i = 0; i < waits.size(); i++) {
		close_wait(uint64_t(waits[i].generation) << 32 | i);
	}
	std::lock_guard<std::mutex> lock(mutex);
	waits.clear();
	tasks.clear();
	wait_sites.clear();
	engine_calls.clear();
	start_sites.clear();
}

// Σ ------------------------------------------------------------------------------

namespace {

std::string utf8(const String &p_text) {
	return p_text.utf8().get_data();
}

// A type of the engine's API as Σ spells it: int, bool or a class.
std::optional<ops::EngineType> engine_type(const Dictionary &p_info) {
	switch (int64_t(p_info.get("type", 0))) {
		case Variant::INT:
			return ops::EngineType{ "int", false };
		case Variant::BOOL:
			return ops::EngineType{ "bool", false };
		case Variant::OBJECT: {
			const String cls = p_info.get("class_name", String());
			return ops::EngineType{ cls.is_empty() ? "Object" : utf8(cls), true };
		}
		default:
			return std::nullopt;
	}
}

std::pair<StringName, StringName> split_member(std::string_view p_class_dot_member) {
	const size_t dot = p_class_dot_member.rfind('.');
	if (dot == std::string_view::npos) {
		return {};
	}
	return { StringName(godot_string(std::string(p_class_dot_member.substr(0, dot)))), StringName(godot_string(std::string(p_class_dot_member.substr(dot + 1)))) };
}

// The method as this Godot's ClassDB lists it, its bases' included; empty
// where there is none.
Dictionary method_info(const StringName &p_class, const StringName &p_method) {
	ClassDBSingleton *db = ClassDBSingleton::get_singleton();
	if (p_class.is_empty() || !db->class_exists(p_class)) {
		return Dictionary();
	}
	Dictionary info;
	for (const Variant &m : db->class_get_method_list(p_class, false)) {
		if (StringName(Dictionary(m)["name"]) == p_method) {
			info = m;
		}
	}
	return info;
}

// What this Godot's ClassDB says of its methods, signals and classes.
class GodotFacts final : public exec::EngineFacts {
public:
	std::vector<std::string> method_lines(std::string_view p_class_dot_method) const override {
		const auto [cls, method] = split_member(p_class_dot_method);
		const Dictionary info = method_info(cls, method);
		const int64_t flags = info.get("flags", 0);
		// The run time calls a method on its receiver, with a fixed count of
		// arguments.
		if (info.is_empty() || (flags & (GDEXTENSION_METHOD_FLAG_STATIC | GDEXTENSION_METHOD_FLAG_VARARG))) {
			return {};
		}
		std::vector<ops::EngineType> operands{ { utf8(cls), true } };
		for (const Variant &arg : Array(info.get("args", Array()))) {
			const std::optional<ops::EngineType> type = engine_type(arg);
			if (!type) {
				return {};
			}
			operands.push_back(*type);
		}
		const Dictionary returned = info.get("return", Dictionary());
		std::optional<ops::EngineType> result;
		if (int64_t(returned.get("type", 0)) != Variant::NIL) {
			result = engine_type(returned);
			if (!result) {
				return {};
			}
		} else if (int64_t(returned.get("usage", 0)) & PROPERTY_USAGE_NIL_IS_VARIANT) {
			return {};
		}
		// Whether an object result is audited non-null is the compiler's
		// (src/compiler/binding_metadata.txt), which this library lacks: the
		// run time keeps either line, giving null as the line says.
		std::vector<std::string> lines{ ops::engine_sigma_line(p_class_dot_method, operands, result, false) };
		if (result && result->object) {
			lines.push_back(ops::engine_sigma_line(p_class_dot_method, operands, result, true));
		}
		return lines;
	}

	std::optional<std::string> signal_payload(std::string_view p_class_dot_signal) const override {
		const auto [cls, signal] = split_member(p_class_dot_signal);
		ClassDBSingleton *db = ClassDBSingleton::get_singleton();
		if (cls.is_empty() || !db->class_exists(cls) || !db->class_has_signal(cls, signal)) {
			return std::nullopt;
		}
		const Array args = Dictionary(db->class_get_signal(cls, signal)).get("args", Array());
		if (args.is_empty()) {
			return "()";
		}
		const std::optional<ops::EngineType> type = args.size() == 1 ? engine_type(args[0]) : std::nullopt;
		return type ? std::optional<std::string>(type->text) : std::nullopt;
	}

	bool derives(std::string_view p_class, std::string_view p_base) const override {
		const StringName cls(godot_string(std::string(p_class))), base(godot_string(std::string(p_base)));
		ClassDBSingleton *db = ClassDBSingleton::get_singleton();
		return db->class_exists(cls) && db->class_exists(base) && db->is_parent_class(cls, base);
	}
};

} // namespace

bool Runtime::check_sigma(const exec::Image &p_image, std::string &r_error) {
	return exec::check_sigma(p_image, GodotFacts(), r_error);
}

// Storage families -------------------------------------------------------------

bool Runtime::bind_storage(const exec::Image &p_image, uint32_t p_storage, exec::StorageFns &r_fns, std::string &r_error) {
	const k::Storage &st = p_image.program().storages[p_storage];
	const std::string name = p_image.str(st.name);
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

// Requests -----------------------------------------------------------------------

// Each row has the line that ops.txt makes for its name, which the loader
// checked first (check_sigma): its name carries its static argument
// (rt.fail.SlotEmpty for rt.fail[K]), and its replies come in the table's
// order.
bool Runtime::bind_request(const exec::Image &p_image, uint32_t p_request, const std::vector<k::TyId> &p_static, exec::RequestFn &r_fn, std::string &r_error) {
	const k::Request &r = p_image.program().requests[p_request];
	const std::string name = p_image.str(r.name);
	if (!p_static.empty()) {
		r_error = "the run time's rows carry their static arguments in the name";
		return false;
	}
	std::lock_guard<std::mutex> lock(mutex);
	// rt.fail.K(Site) fails K { failed(Fault) fault }: raises the ProgramError
	// K at the site.
	if (r.fails) {
		r_fn = { &Runtime::fail, reinterpret_cast<void *>(uintptr_t(ops::find_fault(p_image.str(*r.fails)) - ops::FAULTS)) };
		return true;
	}
	const auto after = [&](const char *p_prefix) { return split_member(std::string_view(name).substr(std::strlen(p_prefix))); };
	// engine.call.Class.method(receiver, arguments) { ok(R) [null(Fault) fault] }:
	// the method of the running engine, by the hash it gives.
	if (starts_with(name, "engine.call.")) {
		const auto [cls, method] = after("engine.call.");
		const Dictionary info = method_info(cls, method);
		const GDExtensionMethodBindPtr bind = info.is_empty() ? nullptr : gdextension_interface::classdb_get_method_bind(cls._native_ptr(), method._native_ptr(), int64_t(info.get("hash", 0)));
		const Dictionary result = info.get("return", Dictionary());
		const ValueKind returned = kind_for(int64_t(result.get("type", 0)));
		// A RefCounted result comes with a holding, which this run time does
		// not take over yet.
		if (!bind || r.params.size() > MAX_ENGINE_ARGS + 1 || (returned == ValueKind::OBJECT && ClassDBSingleton::get_singleton()->is_parent_class(StringName(result.get("class_name", String())), "RefCounted"))) {
			r_error = "this run time does not call the method";
			return false;
		}
		EngineCall call{ bind, {}, returned, 0, r.replies.size() == 2 ? 1 : exec::NO_ANSWER };
		for (size_t i = 1; i < r.params.size(); i++) {
			call.args.push_back(kind_of(p_image, r.params[i]));
		}
		engine_calls.push_back(call);
		r_fn = { &Runtime::engine_call, &engine_calls.back() };
		return true;
	}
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

uint32_t Runtime::fail(exec::Thread &, void *p_context, const Slot *p_args, Slot *r_payload) {
	r_payload[0] = (uint64_t(uintptr_t(p_context)) + 1) << 32 | uint32_t(p_args[0]);
	return 0;
}

uint32_t Runtime::engine_call(exec::Thread &, void *p_context, const Slot *p_args, Slot *r_payload) {
	const EngineCall &c = *static_cast<const EngineCall *>(p_context);
	const GDExtensionObjectPtr self = gdextension_interface::object_get_instance_from_id(p_args[0]);
	if (!self) {
		// The program checked the receiver alive just before (rt.object_alive).
		if (c.null != exec::NO_ANSWER) {
			r_payload[0] = make_fault("ObjectFreed");
			return c.null;
		}
		if (c.result != ValueKind::OTHER) {
			r_payload[0] = 0;
		}
		if (c.result == ValueKind::OBJECT) {
			r_payload[1] = 0;
		}
		return c.ok;
	}
	int64_t ints[MAX_ENGINE_ARGS];
	uint8_t bools[MAX_ENGINE_ARGS];
	GDExtensionObjectPtr objects[MAX_ENGINE_ARGS];
	GDExtensionConstTypePtr args[MAX_ENGINE_ARGS];
	const Slot *at = p_args + exec::width::OBJECT; // After the receiver.
	for (size_t i = 0; i < c.args.size(); i++) {
		const Slot value = at[0];
		at += c.args[i] == ValueKind::INT || c.args[i] == ValueKind::BOOL ? 1 : exec::width::OBJECT;
		switch (c.args[i]) {
			case ValueKind::INT:
				ints[i] = int64_t(value);
				args[i] = &ints[i];
				break;
			case ValueKind::BOOL:
				bools[i] = value != 0;
				args[i] = &bools[i];
				break;
			default:
				objects[i] = value ? gdextension_interface::object_get_instance_from_id(value) : nullptr;
				args[i] = &objects[i];
				break;
		}
	}
	union {
		int64_t i;
		uint8_t b;
		GDExtensionObjectPtr o;
	} result{};
	gdextension_interface::object_method_bind_ptrcall(c.bind, self, args, &result);
	switch (c.result) {
		case ValueKind::INT:
			r_payload[0] = Slot(result.i);
			break;
		case ValueKind::BOOL:
			r_payload[0] = result.b != 0;
			break;
		case ValueKind::OBJECT:
			if (!result.o && c.null != exec::NO_ANSWER) {
				r_payload[0] = make_fault("NullFromEngine");
				return c.null;
			}
			r_payload[0] = result.o ? gdextension_interface::object_get_instance_id(result.o) : 0;
			r_payload[1] = 0;
			break;
		default:
			break;
	}
	return c.ok;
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
		Entered in({ Slot(uintptr_t(task.get())), 1 });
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

// What a final exit hands to the finisher: each Task handle is released.
void Runtime::finish(const exec::Image &p_image, const exec::Outcome &p_outcome) {
	for (const auto &[type, slots] : p_outcome.hand) {
		k::TyId inner = exec::NO_TYPE;
		const ValueKind kind = p_image.kind(type, inner);
		if (kind == ValueKind::TASK || (kind == ValueKind::EMPTY_PLUS && kind_of(p_image, inner) == ValueKind::TASK && slots[1])) {
			release(reinterpret_cast<TaskRecord *>(uintptr_t(slots[0])));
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
		Entered in({ Slot(uintptr_t(&p_task)), 1 });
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
		Entered in({ args[0], 1 });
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
bool arguments(const exec::Image &p_image, uint32_t p_entry, const PetInstance &p_self, Ctx p_ctx, const Variant **p_args, int p_count, std::vector<Slot> &r_slots, GDExtensionCallError &r_error) {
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
	for (int i = 0; i < p_count; i++) {
		const k::TyId type = params[size_t(i) + 2].second;
		if (!Runtime::to_slots(p_image, type, *p_args[i], r_slots)) {
			const ValueKind kind = kind_of(p_image, type);
			r_error.error = GDEXTENSION_CALL_ERROR_INVALID_ARGUMENT;
			r_error.argument = i;
			r_error.expected = kind == ValueKind::INT ? Variant::INT : (kind == ValueKind::BOOL ? Variant::BOOL : Variant::OBJECT);
			return false;
		}
	}
	return true;
}

std::atomic<uint64_t> next_sync{ 1 };

} // namespace

Variant Runtime::call(const exec::Image &p_image, uint32_t p_entry, const PetInstance &p_self, const Variant **p_args, int p_count, GDExtensionCallError &r_error) {
	r_error.error = GDEXTENSION_CALL_OK;
	// The run may end the binding it runs on, set_script deleting the script
	// instance and with it the last reference to the script that holds the
	// image (core/object/object.cpp:1060-1062,
	// core/object/script_language_extension.h:1038-1039; 6b1d992).
	const std::shared_ptr<const exec::Image> keep = p_image.shared_from_this();
	const Ctx ctx{ next_sync++, 0 };
	std::vector<Slot> slots;
	if (!arguments(p_image, p_entry, p_self, ctx, p_args, p_count, slots, r_error)) {
		return Variant();
	}
	exec::Outcome out;
	{
		Entered in(ctx);
		out = exec::run_sync(exec::this_thread(), p_image, p_entry, slots.data());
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
	if (!outputs.empty() && !to_variant(p_image, outputs[0], out.values.data(), result)) {
		report(p_image, fault("BindingTerminated"), info.name);
	}
	return result;
}

// Values ---------------------------------------------------------------------------

bool Runtime::to_variant(const exec::Image &p_image, k::TyId p_type, const Slot *p_slots, Variant &r_value) {
	switch (kind_of(p_image, p_type)) {
		case ValueKind::INT:
			r_value = int64_t(p_slots[0]);
			return true;
		case ValueKind::BOOL:
			r_value = p_slots[0] != 0;
			return true;
		case ValueKind::OBJECT:
			r_value = object(p_slots[0]);
			return true;
		case ValueKind::BINDING: {
			// The object goes out only while the binding holds (spec §6.1.1).
			const bool holds = !p_slots[0] || PetInstance::bound(p_slots[1]);
			r_value = holds ? Variant(object(p_slots[0])) : Variant();
			return holds;
		}
		default:
			r_value = Variant();
			return true;
	}
}

bool Runtime::to_slots(const exec::Image &p_image, k::TyId p_type, const Variant &p_value, std::vector<Slot> &r_out) {
	switch (kind_of(p_image, p_type)) {
		case ValueKind::INT:
			if (p_value.get_type() != Variant::INT) {
				return false;
			}
			r_out.push_back(Slot(int64_t(p_value)));
			return true;
		case ValueKind::BOOL:
			if (p_value.get_type() != Variant::BOOL) {
				return false;
			}
			r_out.push_back(bool(p_value));
			return true;
		case ValueKind::OBJECT: {
			// Of the declared class, which engine calls take as given.
			Object *o = p_value.get_type() == Variant::OBJECT ? static_cast<Object *>(p_value) : nullptr;
			const std::string cls = name_of(p_image, p_type);
			if (!o || (!cls.empty() && !o->is_class(godot_string(cls)))) {
				return false;
			}
			r_out.push_back(uint64_t(o->get_instance_id()));
			r_out.push_back(0); // Read by no one (exec/widths.txt).
			return true;
		}
		case ValueKind::BINDING: {
			// A reference of a script's class takes the binding the object
			// has now, which must be of that class (spec §6.1.1).
			Object *o = p_value.get_type() == Variant::OBJECT ? static_cast<Object *>(p_value) : nullptr;
			const PetInstance *instance = o ? PetInstance::of(o->get_instance_id()) : nullptr;
			if (!instance || instance->script->cls != name_of(p_image, p_type)) {
				return false;
			}
			r_out.push_back(instance->id);
			r_out.push_back(instance->binding);
			return true;
		}
		default:
			return false;
	}
}

// A Fault is the row of ops::FAULTS and the site where it arose, in the image
// that raised it.
Slot Runtime::fault(const char *p_kind) {
	const ops::Fault *kind = ops::find_fault(p_kind);
	return (uint64_t(kind - ops::FAULTS) + 1) << 32 | NO_SITE;
}

std::string Runtime::fault_text(const exec::Image &p_image, Slot p_fault) {
	const uint64_t kind = (p_fault >> 32) - 1;
	const uint32_t site = uint32_t(p_fault);
	std::string text = "ProgramError: ";
	text += kind < ops::FAULTS_COUNT ? ops::FAULTS[kind].name : "?";
	if (site != NO_SITE) {
		text += " at " + p_image.site(site);
	}
	return text;
}

void Runtime::report(const exec::Image &p_image, Slot p_fault, const std::string &p_entry) {
	last_report = fault_text(p_image, p_fault) + " (" + p_entry + ")";
	UtilityFunctions::push_error(godot_string(last_report));
}

// Only a program that no checker admitted gets stuck (exec::Outcome::STUCK).
void Runtime::report_stuck(const std::string &p_entry) {
	last_report = "the run of " + p_entry + " did what admission rules out (a stop without a stop arm, or a park in sync(i)) and is dropped";
	UtilityFunctions::push_error(godot_string(last_report));
}

} // namespace petrichor
