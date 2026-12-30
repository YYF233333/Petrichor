#include "adapter/runtime.h"
#include "adapter/signal.h"
#include "library/hold.h"
#include "library/item.h"

#include <godot_cpp/classes/engine.hpp>
#include <godot_cpp/classes/os.hpp>
#include <godot_cpp/classes/scene_tree.hpp>

#include <cmath>
#include <unordered_set>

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
	uint64_t decided_ticket = 0;
	bool finish_now = false;
	{
		std::lock_guard<std::mutex> lock(runtime.mutex);
		runtime.link_task(task.get());
		if (task->stage == TaskRecord::DECIDED) {
			decided_ticket = task->ticket;
		} else if (task->ticket) {
			task->stage = TaskRecord::PARKED;
		} else {
			task->stage = TaskRecord::FINISHING;
			finish_now = true;
		}
	}
	if (decided_ticket) {
		Batch batch;
		batch.wave.push_back(decided_ticket);
		runtime.enqueue_local_batch(std::move(batch));
	} else if (finish_now) {
		runtime.enqueue_local_task(task);
	}
	runtime.drain();
	r_payload[0] = Slot(uintptr_t(task->retain()));
	return 0;
}

uint64_t Runtime::observe(const TaskRef &p_task, const std::vector<TaskRef> &p_targets) {
	std::vector<TaskRef> dropped;
	std::vector<std::pair<TaskRef, size_t>> pending;
	uint64_t ticket = 0;
	{
		std::lock_guard<std::mutex> lock(mutex);
		Wait wait(p_task);
		std::unordered_set<uint64_t> seen;
		for (size_t i = 0; i < p_targets.size(); ++i) {
			const auto &t = p_targets[i];
			if (t->stage == TaskRecord::DONE) {
				if (p_task->kind == TaskRecord::ALL && t->outcome.exit == k::ExitKind::OK) {
					continue;
				}
				wait.select(t, i, dropped);
				for (auto &entry : pending) {
					dropped.push_back(std::move(entry.first));
				}
				pending.clear();
				break;
			}
			if (seen.insert(t->id).second) {
				pending.emplace_back(t, i);
			}
		}
		if (!wait.target && pending.empty()) {
			return 0;
		}
		ticket = next_ticket++;
		p_task->ticket = ticket;
		wait.ticket = ticket;
		auto &stored = waits.emplace(ticket, std::move(wait)).first->second;
		stored.watching.reserve(pending.size());
		for (auto &[t, idx] : pending) {
			const size_t slot = stored.watching.size();
			auto at = t->observers.emplace(t->observers.end(), TaskRecord::Observer{ ticket, idx, slot });
			stored.watching.push_back({ std::move(t), at });
		}
	}
	return ticket;
}

bool Runtime::Wait::ready() const {
	return target && (task->stage == TaskRecord::DECIDED || (task->stage == TaskRecord::PARKED && !task->closing()));
}

void Runtime::Wait::unwatch_all(std::vector<TaskRef> &r_drop, TaskRecord *p_skip) {
	for (auto &w : watching) {
		if (w.task.get() != p_skip) {
			w.task->observers.erase(w.at);
		}
		r_drop.push_back(std::move(w.task));
	}
	watching.clear();
}

void Runtime::Wait::select(const TaskRef &p_target, size_t p_index, std::vector<TaskRef> &r_drop, TaskRecord *p_skip) {
	target = p_target;
	index = p_index;
	unwatch_all(r_drop, p_skip);
	// A combinator has its result before another cleanup can cancel it. A waiting frame is still revocable (§5.3.4).
	if (!task->task) {
		task->stage = TaskRecord::DECIDED;
	}
}

bool Runtime::Wait::published(const TaskRef &p_target, size_t p_index, size_t p_watch_slot, std::vector<TaskRef> &r_drop) {
	auto detach_target = [&] {
		if (p_watch_slot >= watching.size() || watching[p_watch_slot].task.get() != p_target.get()) {
			return;
		}
		r_drop.push_back(std::move(watching[p_watch_slot].task));
		if (p_watch_slot + 1 < watching.size()) {
			watching[p_watch_slot] = std::move(watching.back());
			watching.pop_back();
			watching[p_watch_slot].at->watch_slot = p_watch_slot;
		} else {
			watching.pop_back();
		}
	};
	if (target || task->closing()) {
		detach_target();
		return false;
	}
	if (task->kind == TaskRecord::ALL && watching.size() > 1 && p_target->outcome.exit == k::ExitKind::OK) {
		detach_target();
		return false;
	}
	select(p_target, p_index, r_drop, p_target.get());
	return true;
}

void Runtime::prepare_combinator(Wait &p_wait, exec::Outcome &r_outcome, bool &r_cancelled, uint64_t &r_reason, bool &r_needs_report) {
	const auto &task = p_wait.task;
	const TaskRef target = std::move(p_wait.target);
	const auto &end = target->outcome;
	const auto &result = *task->outputs.front();
	r_cancelled = false;
	r_reason = 0;
	r_needs_report = false;
	if (end.exit == k::ExitKind::FAULT) {
		r_outcome = end;
		r_needs_report = !r_outcome.at.reported;
		return;
	}
	const bool cancelled = end.exit == k::ExitKind::STOP;
	if (task->kind == TaskRecord::SETTLED) {
		std::vector<Slot> value(result.width);
		const auto &arm = result.cases[cancelled ? 1 : 0];
		const auto &type = *arm.parts.front().type;
		if (type.width && !library::copy_value(type, end.values.data(), value.data())) {
			r_outcome.exit = k::ExitKind::FAULT;
			r_outcome.values = { fault("HoldRefused") };
			r_needs_report = true;
		} else {
			result.mark(arm, value.data());
			r_outcome.exit = k::ExitKind::OK;
			r_outcome.values = std::move(value);
		}
		return;
	}
	if (cancelled) {
		r_cancelled = true;
		r_reason = end.values[0];
		r_outcome.exit = k::ExitKind::STOP;
		r_outcome.values = { r_reason };
		return;
	}
	std::vector<Slot> value(result.width);
	if (task->kind == TaskRecord::ANY) {
		value[0] = p_wait.index;
		r_outcome.exit = k::ExitKind::OK;
		r_outcome.values = std::move(value);
	} else if (result.width && !library::copy_value(result, end.values.data(), value.data())) {
		r_outcome.exit = k::ExitKind::FAULT;
		r_outcome.values = { fault("HoldRefused") };
		r_needs_report = true;
	} else {
		r_outcome.exit = k::ExitKind::OK;
		r_outcome.values = std::move(value);
	}
}

void Runtime::receive(Wait &p_wait, bool p_enqueue) {
	const auto task = p_wait.task;
	if (!task->task) {
		exec::Outcome out;
		bool cancelled = false;
		uint64_t reason = 0;
		bool needs_report = false;
		prepare_combinator(p_wait, out, cancelled, reason, needs_report);
		if (cancelled) {
			std::lock_guard<std::mutex> lock(mutex);
			cancel_task(task.get(), reason);
		}
		settle(task, std::move(out), p_enqueue);
		return;
	}
	enum { ANSWER,
		STOP } action = ANSWER;
	std::vector<Slot> value;
	Slot error = 0;
	uint64_t reason = 0;
	{
		const TaskRef target = std::move(p_wait.target);
		const auto &end = target->outcome;
		const auto &result = *task->task->image().record(task->task->resume_type()).cases[0].parts[0].type;
		if (end.exit == k::ExitKind::FAULT) {
			error = task->task->forward(end.values[0], end.at);
		} else if (end.exit == k::ExitKind::STOP) {
			reason = end.values[0];
			{
				std::lock_guard<std::mutex> lock(mutex);
				cancel_task(task.get(), reason);
			}
			action = STOP;
		} else {
			value.resize(result.width);
			if (result.width && !library::copy_value(result, end.values.data(), value.data())) {
				value.clear();
				error = fault("HoldRefused");
			}
		}
	}
	if (action == STOP) {
		stop(task, reason, p_enqueue);
	} else {
		answer(task, std::move(value), error);
	}
}

} // namespace petrichor
