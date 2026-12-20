#include "adapter/runtime.h"

#include "ops/ops.h"

#include <godot_cpp/classes/class_db_singleton.hpp>
#include <godot_cpp/core/object.hpp>
#include <godot_cpp/godot.hpp>
#include <godot_cpp/variant/callable_custom.hpp>
#include <godot_cpp/variant/utility_functions.hpp>

#include <charconv>
#include <cstring>

using namespace godot;

namespace petrichor {

namespace {

using exec::Slot;
using exec::ValueKind;

constexpr uint32_t NO_SITE = 0xFFFFFFFF;
constexpr uint32_t NO_REPLY = 0xFFFFFFFF;
// spec §4.1.3 第 2 点.
constexpr int64_t MAX_DEPTH = 1024;
constexpr size_t MAX_ENGINE_ARGS = 8;

// A Fault is the row of ops::FAULTS and the site where it arose, in the image
// that raised it.
Slot make_fault(const char *p_kind, uint32_t p_site) {
	const ops::Fault *kind = ops::find_fault(p_kind);
	return (uint64_t(kind - ops::FAULTS) + 1) << 32 | p_site;
}

ValueKind kind_of(const exec::Image &p_image, k::TyId p_type) {
	k::TyId inner = exec::NO_TYPE;
	return p_image.kind(p_type, inner);
}

std::string name_of(const exec::Image &p_image, k::TyId p_type) {
	const k::TyNode::Named *n = p_type < p_image.program().types.size() ? p_image.program().types[p_type].if_is<k::TyNode::Named>() : nullptr;
	return n && n->args.empty() ? p_image.str(n->name) : std::string();
}

uint32_t reply(const k::Request &p_request, const exec::Image &p_image, const char *p_tag) {
	for (uint32_t i = 0; i < p_request.replies.size(); i++) {
		if (p_image.str(p_request.replies[i].tag) == p_tag) {
			return i;
		}
	}
	return NO_REPLY;
}

bool fault_reply(const exec::Image &p_image, const k::Request &p_request, uint32_t p_reply) {
	if (p_reply == NO_REPLY) {
		return true;
	}
	const k::Reply &y = p_request.replies[p_reply];
	return y.payload.size() == 1 && kind_of(p_image, y.payload[0]) == ValueKind::FAULT && y.kind == k::ReplyKind::FAULT;
}

Object *object(Slot p_id) {
	return p_id ? ObjectDB::get_instance(p_id) : nullptr;
}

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

} // namespace

TaskRecord *&current_task() {
	thread_local TaskRecord *task = nullptr;
	return task;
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
}

// Storage families -------------------------------------------------------------

bool Runtime::bind_storage(const exec::Image &p_image, uint32_t p_storage, exec::StorageFns &r_fns, std::string &r_error) {
	const k::Storage &st = p_image.program().storages[p_storage];
	const std::string name = p_image.str(st.name);
	const auto shape = [&](std::initializer_list<ValueKind> p_locators, ValueKind p_content) {
		bool fits = st.access == k::Access::READ && st.locators.size() == p_locators.size() && kind_of(p_image, st.content) == p_content;
		size_t i = 0;
		for (ValueKind locator : p_locators) {
			fits = fits && kind_of(p_image, st.locators[i++]) == locator;
		}
		if (!fits) {
			r_error = "the run time's " + name + " has another form";
		}
		return fits;
	};
	const auto no_swap = [](exec::Thread &, void *, const Slot *, const Slot *, Slot *) {};
	if (name == "rt.depth") {
		r_fns = { [](exec::Thread &p_thread, void *, const Slot *, Slot *r_out) { r_out[0] = Slot(p_thread.depth), r_out[1] = 1; }, no_swap, nullptr };
		return shape({}, ValueKind::INT);
	}
	if (name == "rt.object_alive") {
		r_fns = { [](exec::Thread &, void *, const Slot *p_key, Slot *r_out) { r_out[0] = p_key[0] && gdextension_interface::object_get_instance_from_id(p_key[0]), r_out[1] = 1; }, no_swap, nullptr };
		return shape({ ValueKind::OBJECT }, ValueKind::BOOL);
	}
	// plan(t): Full(r) once a stop for reason r is planned.
	if (name == "rt.task_plan") {
		r_fns = { [](exec::Thread &, void *, const Slot *p_key, Slot *r_out) {
					 const TaskRecord *task = reinterpret_cast<const TaskRecord *>(uintptr_t(p_key[0]));
					 r_out[0] = task->stop_reason, r_out[1] = task->stop_planned;
				 },
			no_swap, nullptr };
		return shape({ ValueKind::TASK }, ValueKind::REASON);
	}
	r_error = "the run time has no storage family " + name;
	return false;
}

// Requests -----------------------------------------------------------------------

bool Runtime::bind_request(const exec::Image &p_image, uint32_t p_request, const std::vector<k::TyId> &p_static, exec::RequestFn &r_fn, std::string &r_error) {
	const k::Request &r = p_image.program().requests[p_request];
	const std::string name = p_image.str(r.name);
	std::lock_guard<std::mutex> lock(mutex);
	// rt.fail[K](Site) { failed(Fault) fault }: raises the ProgramError K.
	if (name == "rt.fail") {
		const ops::Fault *kind = p_static.size() == 1 ? ops::find_fault(name_of(p_image, p_static[0])) : nullptr;
		if (!kind) {
			r_error = "rt.fail names no fault kind of src/ops/ops.txt";
			return false;
		}
		if (r.params.size() != 1 || kind_of(p_image, r.params[0]) != ValueKind::SITE || r.replies.size() != 1 || !fault_reply(p_image, r, 0)) {
			r_error = "the run time's rt.fail has another form";
			return false;
		}
		r_fn = { &Runtime::fail, reinterpret_cast<void *>(uintptr_t(kind - ops::FAULTS)) };
		return true;
	}
	// engine.call[Class, method, h<hash>](receiver, arguments): the method
	// that the compiler saw, by the hash it recorded.
	if (name.rfind("engine.call", 0) == 0) {
		uint64_t hash = 0;
		const std::string h = p_static.size() == 3 ? name_of(p_image, p_static[2]) : std::string();
		if (h.size() < 2 || h[0] != 'h' || std::from_chars(h.data() + 1, h.data() + h.size(), hash).ec != std::errc()) {
			r_error = "an engine call names a class, a method and its hash";
			return false;
		}
		const StringName cls(name_of(p_image, p_static[0]).c_str());
		const StringName method(name_of(p_image, p_static[1]).c_str());
		const GDExtensionMethodBindPtr bind = gdextension_interface::classdb_get_method_bind(cls._native_ptr(), method._native_ptr(), GDExtensionInt(hash));
		if (!bind) {
			r_error = "this Godot has no " + name_of(p_image, p_static[0]) + "." + name_of(p_image, p_static[1]) + " with hash " + h.substr(1);
			return false;
		}
		// The row must read and write what the method takes and gives.
		Dictionary info;
		for (const Variant &m : ClassDBSingleton::get_singleton()->class_get_method_list(cls, false)) {
			if (String(Dictionary(m)["name"]) == String(method)) {
				info = m;
			}
		}
		const Array args = info.get("args", Array());
		const Dictionary result = info.get("return", Dictionary());
		EngineCall call{ bind, {}, ValueKind::OTHER, reply(r, p_image, "ok"), reply(r, p_image, "null") };
		bool fits = !info.is_empty() && r.params.size() == size_t(args.size()) + 1 && args.size() <= int64_t(MAX_ENGINE_ARGS) && kind_of(p_image, r.params[0]) == ValueKind::OBJECT && call.ok != NO_REPLY && fault_reply(p_image, r, call.null);
		const auto kind_for = [](int64_t p_type) {
			return p_type == Variant::INT ? ValueKind::INT : (p_type == Variant::BOOL ? ValueKind::BOOL : (p_type == Variant::OBJECT ? ValueKind::OBJECT : ValueKind::OTHER));
		};
		for (int64_t i = 0; fits && i < args.size(); i++) {
			const ValueKind kind = kind_for(int64_t(Dictionary(args[i]).get("type", 0)));
			fits = kind != ValueKind::OTHER && kind == kind_of(p_image, r.params[size_t(i) + 1]);
			call.args.push_back(kind);
		}
		const int64_t returned = result.get("type", 0);
		if (fits) {
			const std::vector<k::TyId> &payload = r.replies[call.ok].payload;
			call.result = returned == Variant::NIL ? ValueKind::OTHER : kind_for(returned);
			fits = returned == Variant::NIL ? payload.empty() : (call.result != ValueKind::OTHER && payload.size() == 1 && kind_of(p_image, payload[0]) == call.result);
			// A RefCounted result comes with a holding, which this run time
			// does not take over yet.
			fits = fits && !(call.result == ValueKind::OBJECT && ClassDBSingleton::get_singleton()->is_parent_class(StringName(result.get("class_name", String())), "RefCounted"));
		}
		if (!fits) {
			r_error = "the row does not read and write what the method takes and gives";
			return false;
		}
		engine_calls.push_back(call);
		r_fn = { &Runtime::engine_call, &engine_calls.back() };
		return true;
	}
	// task.wait_signal[Class, signal](source) { waiting(Ticket[A]) failed(Fault) fault }
	if (name == "task.wait_signal") {
		const uint32_t waiting = reply(r, p_image, "waiting"), failed = reply(r, p_image, "failed");
		if (p_static.size() != 2 || r.params.size() != 1 || kind_of(p_image, r.params[0]) != ValueKind::OBJECT || waiting == NO_REPLY || failed == NO_REPLY || !fault_reply(p_image, r, failed) || r.replies[waiting].payload.size() != 1 || kind_of(p_image, r.replies[waiting].payload[0]) != ValueKind::TICKET) {
			r_error = "the run time's task.wait_signal has another form";
			return false;
		}
		wait_sites.push_back({ StringName(name_of(p_image, p_static[1]).c_str()), waiting, failed });
		r_fn = { &Runtime::wait_signal, &wait_sites.back() };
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
		if (c.null != NO_REPLY) {
			r_payload[0] = make_fault("ObjectFreed", NO_SITE);
			return c.null;
		}
		std::memset(r_payload, 0, sizeof(Slot) * (c.result == ValueKind::OTHER ? 0 : 1));
		return c.ok;
	}
	int64_t ints[MAX_ENGINE_ARGS];
	uint8_t bools[MAX_ENGINE_ARGS];
	GDExtensionObjectPtr objects[MAX_ENGINE_ARGS];
	GDExtensionConstTypePtr args[MAX_ENGINE_ARGS];
	for (size_t i = 0; i < c.args.size(); i++) {
		const Slot value = p_args[1 + i];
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
			if (!result.o && c.null != NO_REPLY) {
				r_payload[0] = make_fault("NullFromEngine", NO_SITE);
				return c.null;
			}
			r_payload[0] = result.o ? gdextension_interface::object_get_instance_id(result.o) : 0;
			break;
		default:
			break;
	}
	return c.ok;
}

// Tasks and waits ------------------------------------------------------------------

uint32_t Runtime::wait_signal(exec::Thread &, void *p_context, const Slot *p_args, Slot *r_payload) {
	const WaitSite &site = *static_cast<const WaitSite *>(p_context);
	TaskRecord *task = current_task();
	if (!task) {
		r_payload[0] = make_fault("TaskNotOwner", NO_SITE);
		return site.failed;
	}
	std::string why;
	const uint64_t ticket = get().open_wait(task, p_args[0], site.signal, why);
	if (!ticket) {
		r_payload[0] = make_fault("SignalSourceGone", NO_SITE);
		return site.failed;
	}
	r_payload[0] = ticket;
	return site.waiting;
}

// Registers the wait with a connection of its own, without CONNECT_ONE_SHOT:
// the engine would drop that before it calls, also from another thread
// (docs/engine-facts.md, E7). The callable takes the ticket itself.
uint64_t Runtime::open_wait(TaskRecord *p_task, uint64_t p_source, const StringName &p_signal, std::string &r_error) {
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
	for (const std::shared_ptr<TaskRecord> &t : tasks) {
		if (t.get() == p_task) {
			return t;
		}
	}
	return nullptr;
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
		UtilityFunctions::push_error(String(last_report.c_str()));
		return;
	}
	close_wait(p_ticket);
	const std::shared_ptr<TaskRecord> task = find(sleeper);
	if (!task || task->ticket != p_ticket) {
		return;
	}
	task->ticket = 0;
	exec::Thread &thread = exec::this_thread();
	if (thread.depth >= MAX_DEPTH) {
		// Not resumed: the task ends in the error (spec §4.1.3 第 2 点).
		exec::Outcome out;
		out.exit = k::ExitKind::FAULT;
		out.values = { make_fault("CallDepth", NO_SITE) };
		settle(task, out);
		return;
	}
	const exec::Image &image = task->task->image();
	const k::TyId type = task->task->resume_type();
	std::vector<Slot> value;
	if (kind_of(image, type) != ValueKind::TUPLE && !(p_count == 1 && to_slots(image, type, *p_args[0], value))) {
		exec::Outcome out;
		out.exit = k::ExitKind::FAULT;
		out.values = { make_fault("SignalSourceGone", NO_SITE) };
		settle(task, out);
		return;
	}
	TaskRecord *outer = current_task();
	current_task() = task.get();
	exec::Outcome out = task->task->resume(thread, value.data());
	current_task() = outer;
	settle(task, std::move(out));
}

void Runtime::settle(const std::shared_ptr<TaskRecord> &p_task, exec::Outcome p_outcome) {
	if (p_outcome.status == exec::Outcome::PARKED) {
		p_task->ticket = p_outcome.ticket;
		return;
	}
	p_task->outcome = std::move(p_outcome);
	p_task->done = true;
	if (p_task->outcome.exit == k::ExitKind::FAULT) {
		report(p_task->task->image(), p_task->outcome.values[0], p_task->entry);
	}
	for (size_t i = 0; i < tasks.size(); i++) {
		if (tasks[i] == p_task) {
			tasks.erase(tasks.begin() + i);
			break;
		}
	}
}

void Runtime::stop(TaskRecord &p_task, uint64_t p_reason) {
	if (p_task.done) {
		return;
	}
	if (!p_task.task->asleep() || current_task() == &p_task) {
		p_task.stop_planned = true;
		p_task.stop_reason = p_reason;
		return;
	}
	close_wait(p_task.ticket);
	p_task.ticket = 0;
	const std::shared_ptr<TaskRecord> task = find(&p_task);
	TaskRecord *outer = current_task();
	current_task() = &p_task;
	exec::Outcome out = p_task.task->stop(exec::this_thread(), p_reason);
	current_task() = outer;
	settle(task, std::move(out));
}

// The host's entries -----------------------------------------------------------------

namespace {

// The first block's parameters as the host fills them: the Ctx, the owner
// for a parameter named self, the arguments in turn.
bool arguments(const exec::Image &p_image, uint32_t p_entry, Object *p_self, const Slot p_ctx[2], const Variant **p_args, int p_count, std::vector<Slot> &r_slots, GDExtensionCallError &r_error) {
	const k::Entry &e = p_image.program().entries[p_entry];
	int next = 0;
	for (const auto &[var, type] : e.blocks[0].params) {
		const ValueKind kind = kind_of(p_image, type);
		if (kind == ValueKind::CTX) {
			r_slots.insert(r_slots.end(), p_ctx, p_ctx + 2);
		} else if (p_image.str(e.vars[var]) == "self" && kind == ValueKind::OBJECT) {
			r_slots.push_back(p_self ? uint64_t(p_self->get_instance_id()) : 0);
		} else if (next >= p_count) {
			r_error.error = GDEXTENSION_CALL_ERROR_TOO_FEW_ARGUMENTS;
			r_error.expected = next + 1;
			return false;
		} else if (!Runtime::to_slots(p_image, type, *p_args[next], r_slots)) {
			r_error.error = GDEXTENSION_CALL_ERROR_INVALID_ARGUMENT;
			r_error.argument = next;
			r_error.expected = kind == ValueKind::INT ? Variant::INT : (kind == ValueKind::BOOL ? Variant::BOOL : Variant::OBJECT);
			return false;
		} else {
			next++;
		}
	}
	if (next < p_count) {
		r_error.error = GDEXTENSION_CALL_ERROR_TOO_MANY_ARGUMENTS;
		r_error.expected = next;
		return false;
	}
	return true;
}

} // namespace

Variant Runtime::call(const std::shared_ptr<const exec::Image> &p_image, uint32_t p_entry, Object *p_self, const Variant **p_args, int p_count, GDExtensionCallError &r_error) {
	r_error.error = GDEXTENSION_CALL_OK;
	const exec::EntryInfo &info = p_image->entry(p_entry);
	if (info.parks) {
		String why;
		start(p_image, p_entry, p_self, p_args, p_count, why);
		return Variant();
	}
	const Slot ctx[2] = { next_sync++, 0 };
	std::vector<Slot> slots;
	if (!arguments(*p_image, p_entry, p_self, ctx, p_args, p_count, slots, r_error)) {
		return Variant();
	}
	const exec::Outcome out = exec::run_sync(exec::this_thread(), *p_image, p_entry, slots.data());
	if (out.exit != k::ExitKind::OK) {
		report(*p_image, out.values[0], info.name);
		return Variant();
	}
	const std::vector<k::TyId> &outputs = info.contract->outputs;
	if (outputs.empty()) {
		return Variant();
	}
	return to_variant(*p_image, outputs[0], out.values.data());
}

std::shared_ptr<TaskRecord> Runtime::start(const std::shared_ptr<const exec::Image> &p_image, uint32_t p_entry, Object *p_self, const Variant **p_args, int p_count, String &r_error) {
	std::shared_ptr<TaskRecord> task = std::make_shared<TaskRecord>();
	task->thread = std::this_thread::get_id();
	task->entry = p_image->entry(p_entry).name;
	const Slot ctx[2] = { Slot(uintptr_t(task.get())), 1 };
	std::vector<Slot> slots;
	GDExtensionCallError error;
	if (!arguments(*p_image, p_entry, p_self, ctx, p_args, p_count, slots, error)) {
		r_error = "the task's arguments do not fit";
		return nullptr;
	}
	task->task = exec::Task::make(p_image, p_entry, slots.data());
	tasks.push_back(task);
	TaskRecord *outer = current_task();
	current_task() = task.get();
	exec::Outcome out = task->task->start(exec::this_thread());
	current_task() = outer;
	settle(task, std::move(out));
	return task;
}

// Values ---------------------------------------------------------------------------

Variant Runtime::to_variant(const exec::Image &p_image, k::TyId p_type, const Slot *p_slots) {
	switch (kind_of(p_image, p_type)) {
		case ValueKind::INT:
			return int64_t(p_slots[0]);
		case ValueKind::BOOL:
			return p_slots[0] != 0;
		case ValueKind::OBJECT:
			return object(p_slots[0]);
		default:
			return Variant();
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
			if (!o || (!cls.empty() && !o->is_class(String(cls.c_str())))) {
				return false;
			}
			r_out.push_back(uint64_t(o->get_instance_id()));
			return true;
		}
		default:
			return false;
	}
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
	UtilityFunctions::push_error(String(last_report.c_str()));
}

} // namespace petrichor
