#include "adapter/runtime.h"
#include "adapter/signal.h"
#include "library/hold.h"
#include "library/item.h"

#include <godot_cpp/classes/engine.hpp>
#include <godot_cpp/classes/os.hpp>
#include <godot_cpp/classes/scene_tree.hpp>

#include <cmath>

using namespace godot;

namespace petrichor {

namespace {

using exec::Slot;
using exec::TypeRecord;

struct TaskSite {
	TaskRecord::Kind kind;
	const TypeRecord &ctx;
	const TypeRecord &result;
	const TypeRecord *payload;
	std::string name;
};

uint32_t failed(Slot *r_payload, const char *p_kind) {
	r_payload[0] = Runtime::fault(p_kind);
	return 1;
}

} // namespace

bool Runtime::bind_task(const exec::Image &p_image, uint32_t p_request, const Types &p_types, exec::RequestFn &r_fn, std::string &r_error) {
	const auto &row = p_image.program().requests[p_request];
	const auto &name = p_image.str(row.name);
	std::string expected;
	TaskRecord::Kind kind;
	if (name == "task.settled" && p_types.size() == 1) {
		const auto &t = p_types[0]->text;
		expected = "request task.settled[" + t + "](Ctx, Task[" + t + "]) borrow [1] { started(Task[Settled[" + t + "]]) failed(Fault) fault }";
		kind = TaskRecord::SETTLED;
	} else if (name == "task.of" && p_types.size() <= 2) {
		if (p_types.empty()) {
			expected = "request task.of(Ctx, Signal) borrow [1] yields { started(Task[Variant]) failed(Fault) fault }";
		} else {
			const auto &p = p_types.front()->text;
			const auto &t = p_types.back()->text;
			if (p_types.size() == 2 && signal_parameters(*p_types[0]) != signal_parameters(*p_types[1])) {
				r_error = "the result does not have the fields of the signal";
				return false;
			}
			expected = "request task.of[" + p + (p_types.size() == 2 ? ", " + t : "") + "](Ctx, Signal[" + p + "]) borrow [1] yields { started(Task[" + t + "]) failed(Fault) fault }";
		}
		kind = TaskRecord::SIGNAL;
	} else if (name == "task.delay") {
		expected = "request task.delay(Ctx, float) yields { started(Task[()]) failed(Fault) fault }";
		kind = TaskRecord::TIMER;
	} else if (name == "task.any" || name == "task.all") {
		kind = name == "task.any" ? TaskRecord::ANY : TaskRecord::ALL;
		const std::string type = p_types.empty() ? "" : "[" + p_types[0]->text + "]";
		expected = "request " + name + type + "(Ctx, Array[Task" + type + "]) borrow [1] { started(Task[" + (kind == TaskRecord::ANY ? "int" : "()") + "]) failed(Fault) fault }";
	} else {
		r_error = "the run time has no " + p_image.request_text(p_request);
		return false;
	}
	if (p_image.request_text(p_request) != expected) {
		r_error = "the run time's line for " + name + " is " + expected;
		return false;
	}
	const auto *result = p_image.record(row.replies.front().payload.front()).args.front();
	if (!result) {
		r_error = "the result of " + name + " has no layout";
		return false;
	}
	auto site = std::make_shared<TaskSite>(TaskSite{ kind, p_image.record(row.params.front()), *result, p_types.empty() ? nullptr : p_types[0], name });
	p_image.keep(site);
	r_fn = { &Runtime::builtin, site.get() };
	return true;
}

uint32_t Runtime::builtin(exec::Thread &, void *p_context, const Slot *p_args, Slot *r_payload) {
	const auto &site = *static_cast<const TaskSite *>(p_context);
	const TaskRef task(new TaskRecord(Ctx::read(site.ctx, p_args)));
	task->entry = site.name;
	task->kind = site.kind;
	task->outputs = { &site.result };
	p_args += site.ctx.width;
	auto &runtime = get();
	if (site.kind == TaskRecord::SIGNAL) {
		const auto source = site.payload ? library::lent<library::TypedSignal>(p_args)
										 : library::TypedSignal{ uint64_t(library::lent<Signal>(p_args).get_object_id()), 0, library::lent<Signal>(p_args).get_name() };
		if (!runtime.open_wait(task.get(), source, site.payload, !site.payload)) {
			return failed(r_payload, "SignalSourceGone");
		}
	} else if (site.kind == TaskRecord::TIMER) {
		const double seconds = library::float_of(*p_args);
		const auto *os = OS::get_singleton();
		if (!std::isfinite(seconds) || seconds < 0 || os->get_thread_caller_id() != os->get_main_thread_id()) {
			return failed(r_payload, "DelaySeconds");
		}
		auto *tree = Object::cast_to<SceneTree>(Engine::get_singleton()->get_main_loop());
		if (!tree) {
			return failed(r_payload, "DelaySeconds");
		}
		// 6b1d992 scene/main/scene_tree.cpp:794-818,1784-1793,1942
		const Variant timer = tree->call("create_timer", seconds);
		Object *source = timer;
		if (!source || !runtime.open_wait(task.get(), { source->get_instance_id(), 0, "timeout" }, &site.result)) {
			return failed(r_payload, "DelaySeconds");
		}
	} else {
		std::vector<TaskRef> targets;
		if (site.kind == TaskRecord::SETTLED) {
			targets.emplace_back(reinterpret_cast<TaskRecord *>(uintptr_t(*p_args)));
		} else {
			const auto &all = library::lent<Array>(p_args);
			if (site.kind == TaskRecord::ANY && all.is_empty()) {
				return failed(r_payload, "EmptyTasks");
			}
			for (int64_t i = 0; i < all.size(); ++i) {
				const auto item = library::boxed_item(all[i]);
				if (!item || item->type.kind != exec::ValueKind::TASK) {
					return failed(r_payload, "ElementType");
				}
				targets.emplace_back(reinterpret_cast<TaskRecord *>(uintptr_t(*item->at)));
			}
		}
		for (const auto &t : targets) {
			if (t->thread != task->thread) {
				return failed(r_payload, "ForeignThread");
			}
		}
		runtime.observe(task, targets);
	}
	{
		std::lock_guard<std::mutex> lock(runtime.mutex);
		runtime.tasks.push_back(task);
		if (task->stage != TaskRecord::DECIDED) {
			task->stage = task->ticket ? TaskRecord::PARKED : TaskRecord::FINISHING;
		}
	}
	runtime.drain();
	r_payload[0] = Slot(uintptr_t(task->retain()));
	return 0;
}

uint64_t Runtime::observe(const TaskRef &p_task, const std::vector<TaskRef> &p_targets) {
	std::lock_guard<std::mutex> lock(mutex);
	Wait wait(p_task);
	for (size_t i = 0; i < p_targets.size(); ++i) {
		const auto &t = p_targets[i];
		if (t->stage == TaskRecord::DONE) {
			if (p_task->kind == TaskRecord::ALL && t->outcome.exit == k::ExitKind::OK) {
				continue;
			}
			wait.select(t, i);
			break;
		}
		wait.watching.emplace(t->id, i);
	}
	if (!wait.target && wait.watching.empty()) {
		return 0;
	}
	p_task->ticket = next_ticket++;
	waits.emplace(p_task->ticket, std::move(wait));
	return p_task->ticket;
}

bool Runtime::Wait::ready() const {
	return target && (task->stage == TaskRecord::DECIDED || (task->stage == TaskRecord::PARKED && !task->closing()));
}

void Runtime::Wait::select(const TaskRef &p_target, size_t p_index) {
	target = p_target;
	index = p_index;
	watching.clear();
	// A combinator has its result before another cleanup can cancel it. A waiting frame is still revocable (§5.3.4).
	if (!task->task) {
		task->stage = TaskRecord::DECIDED;
	}
}

void Runtime::Wait::published(const TaskRef &p_target) {
	auto it = watching.find(p_target->id);
	if (it == watching.end() || task->closing()) {
		return;
	}
	if (task->kind == TaskRecord::ALL && watching.size() > 1 && p_target->outcome.exit == k::ExitKind::OK) {
		watching.erase(it);
	} else {
		select(p_target, it->second);
	}
}

void Runtime::receive(Wait &p_wait) {
	const auto task = p_wait.task;
	enum { ANSWER,
		SETTLE,
		STOP } action = ANSWER;
	std::vector<Slot> value;
	Slot error = 0;
	exec::Outcome failed;
	uint64_t reason = 0;
	{
		const TaskRef target = std::move(p_wait.target);
		const auto &end = target->outcome;
		const auto &result = task->task ? *task->task->image().record(task->task->resume_type()).cases[0].parts[0].type : *task->outputs.front();
		if (end.exit == k::ExitKind::FAULT) {
			if (task->task) {
				error = task->task->forward(end.values[0], end.at);
			} else {
				failed = end;
				action = SETTLE;
			}
		} else {
			const bool cancelled = end.exit == k::ExitKind::STOP;
			if (task->kind == TaskRecord::SETTLED) {
				value.resize(result.width);
				const auto &arm = result.cases[cancelled ? 1 : 0];
				const auto &type = *arm.parts.front().type;
				if (type.width && !library::copy_value(type, end.values.data(), value.data())) {
					value.clear();
					error = fault("HoldRefused");
				} else {
					result.mark(arm, value.data());
				}
			} else if (cancelled) {
				reason = end.values[0];
				std::lock_guard<std::mutex> lock(mutex);
				task->cancel(reason);
				action = STOP;
			} else {
				value.resize(result.width);
				if (task->kind == TaskRecord::ANY) {
					value[0] = p_wait.index;
				} else if (result.width && !library::copy_value(result, end.values.data(), value.data())) {
					value.clear();
					error = fault("HoldRefused");
				}
			}
		}
	}
	if (action == SETTLE) {
		settle(task, std::move(failed));
	} else if (action == STOP) {
		stop(task, reason);
	} else {
		answer(task, std::move(value), error);
	}
}

} // namespace petrichor
