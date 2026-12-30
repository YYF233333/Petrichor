#include "adapter/runtime.h"

#include "adapter/crossing.h"
#include "adapter/engine.h"
#include "adapter/exec_test.h"
#include "adapter/load.h"
#include "adapter/pet_script.h"
#include "adapter/signal.h"
#include "adapter/statics.h"
#include "exec/function.h"
#include "exec/sigma.h"
#include "library/bind.h"
#include "library/handed.h"
#include "library/hold.h"
#include "library/item.h"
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
#include <deque>
#include <optional>
#include <utility>

using namespace godot;

namespace petrichor {

namespace {

using exec::Slot;
using exec::ValueKind;

using exec::NO_SITE;
std::atomic<uint64_t> next_scope{ 1 };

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

// The context while a run goes on, and the one before it after.
struct Entered {
	const Ctx saved;
	explicit Entered(Ctx p_ctx) :
			saved(current_ctx()) { current_ctx() = p_ctx; }
	~Entered() { current_ctx() = saved; }
	Entered(const Entered &) = delete;
	Entered &operator=(const Entered &) = delete;
};

// What a row's function finds as its context, for as long as the program is there.
template <class T>
T *keep(const exec::Image &p_image, T p_site) {
	const std::shared_ptr<T> kept = std::make_shared<T>(std::move(p_site));
	p_image.keep(kept);
	return kept.get();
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
		r_error = { GDEXTENSION_CALL_OK, 0, 0 };
		Runtime::get().wake(ticket, p_args, p_count);
	}
};

// A Fault is the row of ops::FAULTS and one more in its high half, and in its low half what
// exec::Thread::raise puts there.
Slot fault_of(uint64_t p_kind) {
	return (p_kind + 1) << 32 | NO_SITE;
}

const char *name_of(Slot p_fault) {
	const uint64_t kind = (p_fault >> 32) - 1;
	return kind < ops::FAULTS_COUNT ? ops::FAULTS[kind].name : "?";
}

// "ok(1)", "stop(reason0)", "fault(CallDepth)".
std::string outcome_text(const exec::Host::Types &p_outputs, const exec::Outcome &p_outcome) {
	if (p_outcome.status == exec::Outcome::STUCK) {
		return "stuck";
	}
	switch (p_outcome.exit) {
		case k::ExitKind::OK: {
			std::string text;
			size_t at = 0;
			for (const exec::TypeRecord *type : p_outputs) {
				Variant value;
				const bool out = Runtime::to_variant(*type, p_outcome.values.data() + at, value);
				text += (text.empty() ? "" : ", ") + (out ? std::string(value.stringify().utf8().get_data()) : std::string(Runtime::gone(*type)));
				at += type->width;
			}
			return "ok(" + text + ")";
		}
		case k::ExitKind::STOP:
			return "stop(reason" + std::to_string(p_outcome.values[0]) + ")";
		default:
			return "fault(" + std::string(name_of(p_outcome.values[0])) + ")";
	}
}

} // namespace

Ctx Ctx::read(const exec::TypeRecord &p_type, const Slot *p_slots) {
	const exec::Case &arm = p_type.case_of(p_slots);
	return { k::ExecCtx(&arm - p_type.cases.data()), p_slots[arm.parts.front().offset] };
}

void Ctx::write(const exec::TypeRecord &p_type, Slot *r_slots) const {
	const exec::Case &arm = p_type.cases[size_t(kind)];
	r_slots[arm.parts.front().offset] = payload;
	p_type.mark(arm, r_slots);
}

uint64_t Ctx::id() const {
	return kind == k::ExecCtx::SYNC ? payload : task()->id;
}

TaskRecord::TaskRecord(Ctx p_owner) :
		id(next_scope++), owner(p_owner), owner_id(owner.id()), owner_task(owner.task()) {}

namespace {

// An object without a binding of ours tells of its end by an instance binding, whose callback runs
// when ObjectDB has lost it (6b1d992, core/object/object.cpp:2430-2440). Runtime::clear takes these
// bindings back, as some objects outlive the library.
int WATCH_TOKEN = 0;
thread_local uint64_t watching_id = 0;
thread_local bool unwatching_source = false;

void *watch_create(void *, void *) {
	return reinterpret_cast<void *>(uintptr_t(watching_id));
}

void watch_free(void *, void *, void *p_binding) {
	if (unwatching_source || !p_binding) {
		return;
	}
	Runtime::get().source_freed(uint64_t(uintptr_t(p_binding)));
}

const GDExtensionInstanceBindingCallbacks WATCH_CALLBACKS = {
	&watch_create,
	&watch_free,
	nullptr,
};

} // namespace

struct Runtime::WorkItem {
	enum Kind {
		RETIRED,
		TASK,
		BATCH,
	} kind = TASK;
	std::unique_ptr<Retired> retired;
	TaskRef task;
	TaskRef cursor;
	uint64_t epoch = 0;
	std::unique_ptr<Batch> batch;

	static WorkItem make_retired(Retired p_retired) {
		WorkItem item;
		item.kind = RETIRED;
		item.retired = std::make_unique<Retired>(std::move(p_retired));
		return item;
	}
	static WorkItem make_task(TaskRef p_task) {
		WorkItem item;
		item.kind = TASK;
		item.task = std::move(p_task);
		return item;
	}
	static WorkItem make_batch(Batch p_batch) {
		WorkItem item;
		item.kind = BATCH;
		item.batch = std::make_unique<Batch>(std::move(p_batch));
		return item;
	}
};

// What a step sets off comes before what was left, in the order in which it happened. GDScript does it
// on the spot, one call inside the other. Here each step has a frame of its own (DrainScope), and the loop
// in drain() goes on with the uppermost. A script that a step enters drains only down to the floor: the
// rest is for the loop that made the step, so the machine stack does not grow with it (spec §5.3.2).
struct Runtime::ThreadWork {
	std::deque<std::deque<WorkItem>> stack; // Not a vector: to grow one, MSVC would copy the frames.
	size_t depth = 1;
	size_t active_floor = 0;
	bool alive = true;

	ThreadWork() {
		stack.resize(4);
	}
	~ThreadWork() {
		alive = false;
	}
	std::deque<WorkItem> &top() { return stack[depth - 1]; }
	bool has_work() const {
		return depth > active_floor + 1 || !stack[active_floor].empty();
	}
	void push_frame() {
		if (depth == stack.size()) {
			stack.emplace_back();
		}
		++depth;
	}
	void pop_empty_frames() {
		while (depth > active_floor + 1 && stack[depth - 1].empty()) {
			--depth;
		}
	}
};

Runtime::ThreadWork &Runtime::thread_work() {
	thread_local ThreadWork work;
	return work;
}

struct Runtime::DrainScope {
	ThreadWork &work;
	size_t prev_floor;

	explicit DrainScope(ThreadWork &p_work) :
			work(p_work), prev_floor(p_work.active_floor) {
		work.push_frame();
		work.active_floor = work.depth - 1;
	}
	~DrainScope() {
		work.active_floor = prev_floor;
	}
	DrainScope(const DrainScope &) = delete;
	DrainScope &operator=(const DrainScope &) = delete;
};

Ctx &current_ctx() {
	thread_local Ctx ctx;
	return ctx;
}

bool stop_pending() {
	const TaskRecord *task = current_ctx().task();
	return task && task->plan != TaskRecord::NONE;
}

Runtime &Runtime::get() {
	static Runtime runtime;
	return runtime;
}

exec::Domain &Runtime::project() {
	static const std::shared_ptr<exec::Domain> domain = exec::Domain::make(get(), &PetScript::read_unit);
	return *domain;
}

namespace {

template <class List, class Node, Node *Node::*Prev, Node *Node::*Next>
void list_push(List &r_list, Node *p_node) {
	p_node->*Prev = r_list.tail;
	p_node->*Next = nullptr;
	if (r_list.tail) {
		r_list.tail->*Next = p_node;
	} else {
		r_list.head = p_node;
	}
	r_list.tail = p_node;
}

template <class List, class Node, Node *Node::*Prev, Node *Node::*Next>
void list_unlink(List &r_list, Node *p_node) {
	if (p_node->*Prev) {
		(p_node->*Prev)->*Next = p_node->*Next;
	} else {
		r_list.head = p_node->*Next;
	}
	if (p_node->*Next) {
		(p_node->*Next)->*Prev = p_node->*Prev;
	} else {
		r_list.tail = p_node->*Prev;
	}
	p_node->*Prev = nullptr;
	p_node->*Next = nullptr;
}

} // namespace

void Runtime::clear() {
	{
		std::lock_guard<std::mutex> lock(mutex);
		const std::thread::id here = std::this_thread::get_id();
		std::vector<TaskRecord *> to_move;
		for (auto &[tid, list] : tasks_by_thread) {
			if (tid == here) {
				continue;
			}
			for (TaskRecord *t = list.head; t; t = t->thread_next) {
				if (t->stage != TaskRecord::RUNNING && t->stage != TaskRecord::DRAINING) {
					to_move.push_back(t);
				}
			}
		}
		for (TaskRecord *t : to_move) {
			auto &old_list = tasks_by_thread[t->thread];
			list_unlink<TaskList, TaskRecord, &TaskRecord::thread_prev, &TaskRecord::thread_next>(old_list, t);
			if (!old_list.head) {
				tasks_by_thread.erase(t->thread);
			}
			t->thread = here;
			list_push<TaskList, TaskRecord, &TaskRecord::thread_prev, &TaskRecord::thread_next>(tasks_by_thread[here], t);
		}
	}
	drain(true);
	std::vector<uint64_t> watched;
	decltype(waits) asleep;
	std::vector<TaskRef> dropped;
	decltype(debts) owed;
	{
		std::lock_guard<std::mutex> lock(mutex);
		watched.assign(watched_sources.begin(), watched_sources.end());
		watched_sources.clear();
		for (auto &[_, w] : waits) {
			unlink_wait(w);
			w.unwatch_all(dropped);
		}
		asleep.swap(waits);
		waits_by_binding.clear();
		waits_by_source.clear();
		for (auto &[_, list] : tasks_by_thread) {
			for (TaskRecord *t = list.head; t;) {
				TaskRecord *next = t->thread_next;
				t->thread_prev = nullptr;
				t->thread_next = nullptr;
				t->thread_linked = false;
				t->recv_prev = nullptr;
				t->recv_next = nullptr;
				t->recv_linked = false;
				t->owned.children.clear();
				t->owned.stopped_children.clear();
				t->observers.clear();
				dropped.emplace_back(t);
				t->release();
				t = next;
			}
		}
		tasks_by_thread.clear();
		by_receiver.clear();
		roots.clear();
		syncs.clear();
		for (auto &[_, list] : foreign_inbox) {
			for (auto &t : list) {
				dropped.push_back(std::move(t));
			}
		}
		foreign_inbox.clear();
		foreign_pending.store(false, std::memory_order_release);
		owed.swap(debts);
	}
	unwatching_source = true;
	for (uint64_t id : watched) {
		if (Object *o = object(id)) {
			gdextension_interface::object_free_instance_binding(o->_owner, &WATCH_TOKEN);
		}
	}
	unwatching_source = false;
	asleep.clear();
	dropped.clear();
	owed.clear();
	clear_engine();
	enum_tables.clear();
}

// Σ ------------------------------------------------------------------------------

bool Runtime::check_sigma(const exec::Image &p_image, std::string &r_error) {
	return exec::check_sigma(p_image, GodotFacts(), r_error);
}

// A binding is of one class for as long as it holds: another script on the object is another one.
exec::ClassOf Runtime::class_of() const {
	return [](const exec::BindingRef &p_reference) -> std::shared_ptr<const exec::Class> {
		const auto instance = PetInstance::bound(p_reference.binding);
		return instance ? std::shared_ptr<const exec::Class>(instance->script->image, instance->script->cls) : nullptr;
	};
}

// Storage families -------------------------------------------------------------

namespace {

struct MemberSite {
	const exec::Class *cls;
	const exec::Member *member;
};

bool load_member(exec::Thread &, void *p_site, const Slot *p_key, Slot *r_out) {
	const MemberSite &site = *static_cast<const MemberSite *>(p_site);
	const auto instance = PetInstance::bound(p_key[1]);
	return instance && instance->script->cls->extends(*site.cls) && site.member->layout.read(instance->members.get() + site.member->offset, r_out);
}

bool swap_member(exec::Thread &, void *p_site, const Slot *p_key, const Slot *p_new, Slot *r_out) {
	const MemberSite &site = *static_cast<const MemberSite *>(p_site);
	const auto instance = PetInstance::bound(p_key[1]);
	if (instance && instance->script->cls->extends(*site.cls)) {
		const bool full = site.member->layout.swap(instance->members.get() + site.member->offset, p_new, r_out);
		if (p_new && !instance->batches.empty()) {
			instance->batches.extract(site.member);
		}
		return full;
	}
	// Another thread has ended the binding. The program lets go of what it wrote as of an old value.
	if (p_new) {
		std::copy_n(p_new, site.member->layout.content().width, r_out);
	}
	return p_new;
}

bool bind_member(const exec::Image &p_image, uint32_t p_storage, exec::StorageFns &r_fns, std::string &r_error) {
	const k::Storage &st = p_image.program().storages[p_storage];
	const std::string name = p_image.str(st.name), prefix = "member.";
	const size_t dot = name.rfind('.');
	const std::string of = dot > prefix.size() ? name.substr(prefix.size(), dot - prefix.size()) : "";
	const exec::Class *cls = p_image.find_class(of);
	if (!cls) {
		r_error = "the program declares no class " + of;
		return false;
	}
	const auto member = std::find_if(cls->members.begin(), cls->members.end(), [&](const exec::Member &m) { return m.name == name.substr(dot + 1); });
	if (member == cls->members.end() || &member->layout.content() != &p_image.record(st.content) || st.access != k::Access::READ_WRITE || st.locators.size() != 1 || p_image.type_text(st.locators[0]) != of) {
		r_error = "a member is member." + of + ".<name>(" + of + "): T, writable, of a T with slots, and " + of + " is bound";
		return false;
	}
	r_fns = { load_member, load_member, swap_member, keep(p_image, MemberSite{ cls, &*member }) };
	return true;
}

} // namespace

const k::TypeDecl::Enum *enum_declaration(const exec::Image &p_image, const exec::TypeRecord &p_type) {
	for (const k::TypeDecl &decl : p_image.program().type_decls) {
		const auto *e = decl.if_is<k::TypeDecl::Enum>();
		if (e && p_image.str(e->name) == p_type.name) {
			return e;
		}
	}
	return nullptr;
}

bool Runtime::bind_storage(const exec::Image &p_image, uint32_t p_storage, const Types &p_types, exec::StorageFns &r_fns, std::string &r_error) {
	const k::Storage &st = p_image.program().storages[p_storage];
	const std::string name = p_image.str(st.name);
	if (library::has_row(name)) {
		return library::bind_storage(p_image, p_storage, p_types, r_fns, r_error);
	}
	// Read-only: a load and a check read alike, and nothing swaps.
	using Load = bool (*)(exec::Thread &, void *, const Slot *, Slot *);
	const auto read_only = [&](Load p_load, void *p_context) {
		r_fns = { p_load, p_load, [](exec::Thread &, void *, const Slot *, const Slot *, Slot *) { return false; }, p_context };
		return true;
	};
	if (name == "enum.table" && p_types.size() == 1) {
		const exec::TypeRecord &type = *p_types.front();
		const auto *decl = enum_declaration(p_image, type);
		const std::string expected = "storage enum.table[" + type.text + "](): Dictionary[String, " + type.text + "] ro shared empty SlotEmpty";
		if (!decl || type.kind != ValueKind::ENUM || p_image.storage_text(p_storage) != expected) {
			r_error = "expected the read-only table of a closed enum";
			return false;
		}
		std::lock_guard<std::mutex> lock(mutex);
		auto [entry, fresh] = enum_tables.try_emplace(&type);
		Dictionary &table = entry->second;
		if (fresh) {
			table = library::new_dictionary(*p_image.record(st.content).args[0], type);
			for (const auto &[key, number] : decl->cases) {
				table[godot_string(p_image.str(key))] = number;
			}
			table.make_read_only();
		}
		return read_only([](exec::Thread &, void *p_context, const Slot *, Slot *r_out) {
			std::memcpy(r_out, p_context, sizeof(Dictionary));
			return true;
		},
				keep(p_image, table));
	}
	if (name == "rt.callable" || name == "rt.call_depth") {
		if (p_types.size() != 1 || p_types[0]->kind != ValueKind::FUNC) {
			r_error = name + " takes a function signature";
			return false;
		}
		const std::string f = p_types[0]->text;
		const std::string expected = "storage " + name + "[" + f + "](" + f + "): " + (name == "rt.callable" ? "bool" : "int") + " ro shared";
		if (p_image.storage_text(p_storage) != expected) {
			r_error = "expected " + expected;
			return false;
		}
	}
	if (name == "rt.callable") {
		const auto callable = [](exec::Thread &, void *, const Slot *p_key, Slot *r_out) {
			const exec::BindingRef *receiver = exec::receiver_of(p_key[0]);
			// The entry of an engine's method raises ObjectFreed itself.
			r_out[0] = !receiver || !receiver->binding || PetInstance::live(*receiver);
			return true;
		};
		r_fns = { callable, callable, [](exec::Thread &, void *, const Slot *, const Slot *, Slot *) { return false; }, nullptr };
		return true;
	}
	// A bind adapter counts no layer and makes its own checked call.
	if (name == "rt.call_depth") {
		return read_only([](exec::Thread &p_thread, void *, const Slot *p_key, Slot *r_out) {
			const auto target = exec::function_of(p_key[0]).target;
			r_out[0] = target && target.info().counts ? p_thread.depth : 0;
			return true;
		},
				nullptr);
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
	if (name == "rt.depth") {
		return read_only([](exec::Thread &p_thread, void *, const Slot *, Slot *r_out) { r_out[0] = Slot(p_thread.depth); return true; }, nullptr);
	}
	if (name == "rt.object_alive") {
		return read_only([](exec::Thread &, void *, const Slot *p_key, Slot *r_out) { r_out[0] = p_key[0] && gdextension_interface::object_get_instance_from_id(p_key[0]); return true; }, nullptr);
	}
	// rt.binding_live.C: whether the binding that a reference of C carries
	// still holds (spec §8.2.2).
	if (starts_with(name, "rt.binding_live.")) {
		if (st.locators.size() != 1 || kind_of(p_image, st.locators[0]) != ValueKind::BINDING) {
			r_error = name + " takes one reference of a bound class";
			return false;
		}
		return read_only([](exec::Thread &, void *, const Slot *p_key, Slot *r_out) { r_out[0] = PetInstance::live(p_key[1]); return true; }, nullptr);
	}
	// plan(t): Full(r) once a stop for reason r is planned.
	if (name == "rt.task_plan") {
		return read_only([](exec::Thread &, void *, const Slot *p_key, Slot *r_out) {
			const TaskRecord *task = reinterpret_cast<const TaskRecord *>(uintptr_t(p_key[0]));
			r_out[0] = task->plan;
			return r_out[0] != TaskRecord::NONE;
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
			if (r_type.kind == ValueKind::SEG) {
				r_type.copy = exec::copy_seg;
				r_type.drop = exec::drop_seg;
			}
			if (r_type.kind == ValueKind::TASK) {
				r_type.copy = [](const exec::TypeRecord &, const Slot *p_task, Slot *r_out) {
					reinterpret_cast<TaskRecord *>(uintptr_t(*p_task))->retain();
					*r_out = *p_task;
					return true;
				};
				r_type.drop = [](const exec::TypeRecord &, Slot *p_task) { reinterpret_cast<TaskRecord *>(uintptr_t(*p_task))->release(); };
			}
		}
	} all;
	return all;
}

// Requests -----------------------------------------------------------------------

namespace {

struct Returning {
	exec::RequestFn fn;
	const k::Request &row;

	static uint32_t run(exec::Thread &p_thread, void *p_site, const Slot *p_args, Slot *r_payload) {
		const auto &site = *static_cast<const Returning *>(p_site);
		const uint32_t reply = site.fn.call(p_thread, site.fn.context, p_args, r_payload);
		if (site.row.replies[reply].kind == k::ReplyKind::NORMAL) {
			Runtime::get().drain();
		}
		return reply;
	}
};

} // namespace

// Each row has the line that ops.txt makes for its name, which the loader
// checked first (check_sigma): its name carries its static argument
// (rt.fail.SlotEmpty for rt.fail[K]), and its replies come in the table's
// order.
bool Runtime::bind_request(const exec::Image &p_image, uint32_t p_request, const Types &p_types, exec::RequestFn &r_fn, std::string &r_error) {
	const k::Request &r = p_image.program().requests[p_request];
	const std::string name = p_image.str(r.name);
	// Only a normal handoff can run deferred cleanup before the next
	// instruction. A fault must reach its owner first (§4.1.3, §5.3.6).
	const auto returning = [&](bool p_bound) {
		if (p_bound && r.yields && !r.releases) {
			r_fn = { Returning::run, keep(p_image, Returning{ r_fn, r }) };
		}
		return p_bound;
	};
	if (starts_with(name, "task.start.")) {
		const std::string body = name.substr(std::strlen("task.start."));
		const exec::EntryRef entry = p_image.find(body);
		const k::Contract *c = entry ? entry.info().contract : nullptr;
		const bool method = !r.enters || (body.size() >= 4 && body.compare(body.size() - 4, 4, ".run") == 0);
		if (!c || !c->final || c->ctxs.size() != 1 || c->ctxs[0] != k::ExecCtx::RUN || c->inputs.empty() || !entry.info().params.front()->is_context()) {
			r_error = body + " is not a task entry";
			return false;
		}
		if (method && (c->inputs.size() < 2 || entry.info().params[1]->kind != ValueKind::BINDING)) {
			r_error = body + " has no receiver";
			return false;
		}
		const auto &params = entry.info().params;
		if (r.params.size() != params.size() + p_types.size() || p_types.size() > 1 ||
				!std::equal(params.begin(), params.end(), r.params.begin(), [&](auto *t, auto u) { return t == &p_image.record(u); })) {
			r_error = "the inputs of " + body + " do not match";
			return false;
		}
		StartSite site{ entry, 0, method, p_types.empty() ? nullptr : p_types.front() };
		if (site.conversion && (site.conversion->kind != ValueKind::FUNC || r.params.back() != r.targs.front() || !r.enters)) {
			r_error = "the result conversion of " + body + " needs a function";
			return false;
		}
		for (const auto *type : params) {
			site.width += type->width;
		}
		r_fn = { &Runtime::task_start, keep(p_image, site) };
		return true;
	}
	// Do not run pending cleanup between installing a ticket and parking its frame.
	if (name == "signal.wait_raw") {
		if (p_image.request_text(p_request) != "request signal.wait_raw(Signal) borrow [0] yields { waiting(Ticket[Answer[Variant]]) failed(Fault) fault }") {
			r_error = "the run time's line for signal.wait_raw is another";
			return false;
		}
		r_fn = { &Runtime::wait_signal, nullptr };
		return true;
	}
	if (name == "task.settled" || name == "task.of" || name == "task.delay" || name == "task.any" || name == "task.all") {
		return returning(bind_task(p_image, p_request, p_types, r_fn, r_error));
	}
	if ((name == "signal.wait" || name == "task.wait") && p_types.size() == 1) {
		const bool signal = name == "signal.wait";
		const std::string &t = p_types[0]->text;
		if (p_image.request_text(p_request) != "request " + name + "[" + t + "](" + (signal ? "Signal[" : "Task[") + t + "]) borrow [0] yields { waiting(Ticket[Answer[" + t + "]]) failed(Fault) fault }") {
			r_error = "the run time's line for " + name + " is another";
			return false;
		}
		r_fn = signal ? exec::RequestFn{ &Runtime::wait_signal, keep(p_image, WaitSite{ {}, p_types[0] }) } : exec::RequestFn{ &Runtime::task_wait, nullptr };
		return true;
	}
	if ((name == "task.detach" || name == "task.cancel") && p_types.size() == 1) {
		const bool cancel = name == "task.cancel";
		const std::string &t = p_types[0]->text;
		const std::string borrow = p_types[0]->holds ? "1, 2" : "1";
		const std::string expected = "request " + name + "[" + t + "](Ctx, Task, " + t + (cancel ? "?" : "") + ") borrow [" + borrow + "]" + (cancel ? " yields" : "") + " { done() failed(Fault) fault }";
		if (p_image.request_text(p_request) != expected || (p_types[0]->kind != ValueKind::BINDING && !(cancel && t == "Object"))) {
			r_error = "the run time's line for " + name + " is " + expected;
			return false;
		}
		r_fn = { cancel ? &Runtime::task_cancel : &Runtime::task_detach, keep(p_image, Types{ &p_image.record(r.params[0]), &p_image.record(r.params[2]) }) };
		return returning(true);
	}
	if (name == "value.decode") {
		return returning(library::bind_decode(p_image, p_request, p_types, r_fn, r_error));
	}
	if (library::has_row(name)) {
		return returning(library::bind_request(p_image, p_request, p_types, r_fn, r_error));
	}
	if (starts_with(name, "signal.") || name == "func.to_callable" || name == "func.to_delivery") {
		return returning(bind_callback(p_image, p_request, p_types, r_fn, r_error));
	}
	if (starts_with(name, "engine.") || is_engine_row(name)) {
		return returning(bind_engine(p_image, p_request, r_fn, r_error));
	}
	if (name == "resource.preloaded") {
		return bind_preload(p_image, p_request, p_types, r_fn, r_error);
	}
	if (starts_with(name, "export.begin.member.")) {
		return returning(bind_export(p_image, p_request, p_types, r_fn, r_error));
	}
	if (is_static_row(name)) {
		return starts_with(name, "constant.") ? bind_constant(p_image, p_request, r_fn, r_error) : bind_ensure_class(p_image, p_request, p_types, r_fn, r_error);
	}
	if (!p_types.empty()) {
		// object.new[C](Type[C]): an object with the binding of the script's class
		// C, of this file or another, whose members nothing has set yet.
		const std::string cls = p_types[0]->text;
		// class.script[C](Type[C]): the resource that is the class C, which the first use makes.
		if (name == "class.script" && p_types.size() == 1) {
			const exec::Class *of = p_image.find_class(cls);
			if (!of || p_image.request_text(p_request) != "request class.script[" + cls + "](Type[" + cls + "]) yields { done(Script) failed(Fault) fault }") {
				r_error = of ? "the run time's line for class.script is another" : "the program declares no class " + cls;
				return false;
			}
			r_fn = { &Runtime::class_script, const_cast<exec::Class *>(of) };
			return returning(true);
		}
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
		const exec::Class *made = p_image.find_class(cls);
		if (!made || !made->can_instantiate) {
			r_error = made ? cls + " is abstract" : "the program declares no class " + cls;
			return false;
		}
		r_fn = { &Runtime::object_new, const_cast<exec::Class *>(made) };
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
		r_fn = { &Runtime::wait_signal, keep(p_image, WaitSite{ after("task.wait_signal.").second, nullptr }) };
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

namespace {

exec::Raised raised_at(Slot p_site, std::string p_message) {
	const exec::Place *place = exec::Place::from(p_site);
	return { place ? place->image->hold() : nullptr, place, std::move(p_message) };
}

} // namespace

uint32_t Runtime::fail_with(exec::Thread &p_thread, void *p_kind, const Slot *p_args, Slot *r_payload) {
	r_payload[0] = p_thread.raise(fault_of(uintptr_t(p_kind)), raised_at(p_args[0], utf8_of(*reinterpret_cast<const String *>(p_args + 1))));
	return 0;
}

// Without a place it is raised at that of the request.
uint32_t Runtime::fail(exec::Thread &p_thread, void *p_kind, const Slot *p_args, Slot *r_payload) {
	const Slot fault = fault_of(uintptr_t(p_kind));
	r_payload[0] = p_args[0] ? p_thread.raise(fault, raised_at(p_args[0], {})) : fault;
	return 0;
}

uint32_t Runtime::object_new(exec::Thread &, void *p_class, const Slot *, Slot *r_payload) {
	const auto instance = PetScript::make(*static_cast<const exec::Class *>(p_class));
	if (!instance) {
		r_payload[0] = make_fault("NullFromEngine");
		return 1;
	}
	r_payload[0] = instance->id;
	r_payload[1] = instance->binding;
	return 0;
}

uint32_t Runtime::class_script(exec::Thread &, void *p_class, const Slot *, Slot *r_payload) {
	const Ref<PetScript> script = PetScript::of_class(*static_cast<const exec::Class *>(p_class));
	if (script.is_null()) {
		r_payload[0] = make_fault("NullFromEngine");
		return 1;
	}
	r_payload[0] = script->get_instance_id();
	r_payload[1] = 0;
	library::hold_object(r_payload[0]);
	return 0;
}

// Tasks and waits ------------------------------------------------------------------

uint32_t Runtime::wait_signal(exec::Thread &, void *p_context, const Slot *p_args, Slot *r_payload) {
	TaskRecord *task = current_ctx().task();
	if (!task) {
		r_payload[0] = make_fault("TaskNotOwner");
		return 1;
	}
	uint64_t ticket;
	if (p_context) {
		const auto &site = *static_cast<const WaitSite *>(p_context);
		const auto &signal = site.payload ? library::lent<library::TypedSignal>(p_args) : library::TypedSignal{ p_args[0], 0, site.signal };
		ticket = get().open_wait(task, signal, site.payload);
	} else {
		const auto &raw = library::lent<Signal>(p_args);
		ticket = get().open_wait(task, { uint64_t(raw.get_object_id()), 0, raw.get_name() }, nullptr, true);
	}
	if (!ticket) {
		r_payload[0] = make_fault("SignalSourceGone");
		return 1;
	}
	r_payload[0] = ticket;
	return 0;
}

uint32_t Runtime::task_wait(exec::Thread &, void *, const Slot *p_args, Slot *r_payload) {
	auto *self = current_ctx().task();
	auto *target = reinterpret_cast<TaskRecord *>(uintptr_t(p_args[0]));
	if (!self || target->thread != std::this_thread::get_id()) {
		r_payload[0] = make_fault(self ? "ForeignThread" : "TaskNotOwner");
		return 1;
	}
	r_payload[0] = get().observe(TaskRef(self), { TaskRef(target) });
	return 0;
}

void Runtime::watch_source(uint64_t p_id, Object *p_source) {
	{
		std::lock_guard<std::mutex> lock(mutex);
		if (!watched_sources.insert(p_id).second) {
			return;
		}
	}
	watching_id = p_id;
	gdextension_interface::object_get_instance_binding(p_source->_owner, &WATCH_TOKEN, &WATCH_CALLBACKS);
	watching_id = 0;
}

void Runtime::link_wait(Wait &r_wait) {
	if (r_wait.src_linked) {
		return;
	}
	WaitList *list = r_wait.binding ? &waits_by_binding[r_wait.binding] : (r_wait.source ? &waits_by_source[r_wait.source] : nullptr);
	if (!list) {
		return;
	}
	list_push<WaitList, Wait, &Wait::src_prev, &Wait::src_next>(*list, &r_wait);
	r_wait.src_linked = true;
}

void Runtime::unlink_wait(Wait &r_wait) {
	if (!r_wait.src_linked) {
		return;
	}
	auto unlink_from = [&](auto &p_map, uint64_t p_key) {
		const auto it = p_map.find(p_key);
		if (it == p_map.end()) {
			return;
		}
		list_unlink<WaitList, Wait, &Wait::src_prev, &Wait::src_next>(it->second, &r_wait);
		if (!it->second.head) {
			p_map.erase(it);
		}
	};
	if (r_wait.binding) {
		unlink_from(waits_by_binding, r_wait.binding);
	} else if (r_wait.source) {
		unlink_from(waits_by_source, r_wait.source);
	}
	r_wait.src_linked = false;
}

void Runtime::link_task(TaskRecord *p_task) {
	p_task->retain();
	list_push<TaskList, TaskRecord, &TaskRecord::thread_prev, &TaskRecord::thread_next>(tasks_by_thread[p_task->thread], p_task);
	p_task->thread_linked = true;
	if (p_task->receiver) {
		list_push<TaskList, TaskRecord, &TaskRecord::recv_prev, &TaskRecord::recv_next>(by_receiver[p_task->receiver], p_task);
		p_task->recv_linked = true;
	}
	if (p_task->root) {
		auto &ch = roots[p_task->root].children;
		ch.emplace_hint(ch.end(), p_task->id, p_task);
	} else if (p_task->owner_task) {
		auto &ch = p_task->owner_task->owned.children;
		ch.emplace_hint(ch.end(), p_task->id, p_task);
	} else {
		auto &ch = syncs[p_task->owner_id].children;
		ch.emplace_hint(ch.end(), p_task->id, p_task);
	}
}

void Runtime::unlink_task(TaskRecord *p_task, std::vector<TaskRef> &r_drop) {
	if (p_task->thread_linked) {
		if (const auto it = tasks_by_thread.find(p_task->thread); it != tasks_by_thread.end()) {
			list_unlink<TaskList, TaskRecord, &TaskRecord::thread_prev, &TaskRecord::thread_next>(it->second, p_task);
		}
		p_task->thread_linked = false;
		r_drop.emplace_back(p_task);
		p_task->release();
	}
	if (p_task->recv_linked) {
		if (const auto it = by_receiver.find(p_task->receiver); it != by_receiver.end()) {
			list_unlink<TaskList, TaskRecord, &TaskRecord::recv_prev, &TaskRecord::recv_next>(it->second, p_task);
			if (!it->second.head) {
				by_receiver.erase(it);
			}
		}
		p_task->recv_linked = false;
	}
}

// CONNECT_ONE_SHOT would consume the wait even on the wrong thread
// (6b1d992, core/object/object.cpp:1301–1313).
uint64_t Runtime::open_wait(TaskRecord *p_task, const library::TypedSignal &p_signal, const exec::TypeRecord *p_payload, bool p_raw) {
	Object *source = object(p_signal.object);
	const auto instance = p_signal.binding ? PetInstance::bound(p_signal.binding) : nullptr;
	if (!source || (p_signal.binding && !instance)) {
		return 0;
	}
	const bool internal = instance && !instance->script->signals.has(p_signal.name);
	if (!p_signal.binding) {
		watch_source(p_signal.object, source);
	}
	uint64_t ticket;
	Callable callable;
	{
		std::lock_guard<std::mutex> lock(mutex);
		ticket = next_ticket++;
		if (!internal) {
			callable = Callable(memnew(WaitCallable(ticket)));
		}
		p_task->ticket = ticket;
		auto &wait = waits.try_emplace(ticket, TaskRef(p_task)).first->second;
		wait.source = p_signal.object;
		wait.binding = p_signal.binding;
		wait.ticket = ticket;
		wait.raw = p_raw;
		wait.payload = p_payload;
		wait.signal = p_signal.name;
		wait.callable = callable;
		link_wait(wait);
	}
	if (internal) {
		auto conn = connect_wait(*instance, p_signal.name, ticket, *p_payload);
		bool orphaned = false;
		{
			std::lock_guard<std::mutex> lock(mutex);
			if (const auto it = waits.find(ticket); it != waits.end()) {
				it->second.internal_conn = conn;
			} else {
				orphaned = true;
			}
		}
		if (orphaned) {
			disconnect_wait(p_signal.binding, conn);
		}
	} else if (source->connect(p_signal.name, callable) != OK) {
		decltype(waits)::node_type removed;
		{
			std::lock_guard<std::mutex> lock(mutex);
			if (const auto it = waits.find(ticket); it != waits.end()) {
				unlink_wait(it->second);
				removed = waits.extract(it);
			}
			if (p_task->ticket == ticket) {
				p_task->ticket = 0;
			}
		}
		return 0;
	}
	return ticket;
}

bool Runtime::ticket_live(uint64_t p_ticket) {
	std::lock_guard<std::mutex> lock(mutex);
	const auto it = waits.find(p_ticket);
	return it != waits.end() && it->second.task->plan == TaskRecord::NONE && (!it->second.source || gdextension_interface::object_get_instance_from_id(it->second.source));
}

void Runtime::Wait::disconnect() const {
	if (!source) {
		return;
	}
	if (callable.is_null()) {
		disconnect_wait(binding, internal_conn);
	} else if (Object *o = object(source)) {
		if (o->is_connected(signal, callable)) {
			o->disconnect(signal, callable);
		}
	}
}

void Runtime::wake(uint64_t p_ticket, const Variant **p_args, int p_count, const library::Lent *p_payload) {
	drain();
	TaskRef task;
	decltype(waits)::node_type claimed;
	{
		std::lock_guard<std::mutex> lock(mutex);
		const auto found = waits.find(p_ticket);
		if (found == waits.end() || found->second.task->plan != TaskRecord::NONE) {
			return;
		}
		const auto &sleeper = found->second.task;
		if (sleeper->thread == std::this_thread::get_id()) {
			if (sleeper->stage != TaskRecord::PARKED) {
				return;
			}
			// Take both ticket and frame before any disconnect or conversion can reenter.
			task = sleeper;
			unlink_wait(found->second);
			claimed = waits.extract(found);
			task->ticket = 0;
			task->stage = TaskRecord::RUNNING;
		}
	}
	if (!task) {
		report("ForeignThread", "a signal emitted on another thread reached the wait of a task, which goes on waiting");
		return;
	}
	claimed.mapped().disconnect();
	const auto &type = task->task ? task->task->image().record(task->task->resume_type()) : *task->outputs.front();
	const auto *ok = type.name == "Answer" ? type.find("ok") : nullptr;
	const auto &payload = ok ? *ok->parts.front().type : type;
	std::vector<Slot> value;
	Slot fault = 0;
	if (p_payload) {
		value.resize(payload.width);
		if (&p_payload->type != claimed.mapped().payload || (payload.width && !library::copy_value(payload, p_payload->at, value.data()))) {
			fault = make_fault("HoldRefused");
		}
	} else if (claimed.mapped().raw) {
		Variant raw;
		if (p_count == 1) {
			raw = *p_args[0];
		} else if (p_count > 1) {
			Array array;
			for (int i = 0; i < p_count; ++i) {
				array.push_back(*p_args[i]);
			}
			raw = array;
		}
		value.resize(payload.width);
		library::give(value.data(), std::move(raw));
	} else {
		const auto parameters = signal_parameters(payload);
		if (parameters.size() != size_t(p_count)) {
			fault = make_fault("CallArgs");
		}
		for (size_t i = 0; !fault && i < parameters.size(); ++i) {
			const size_t start = value.size();
			if (!to_slots(*parameters[i], *p_args[i], value)) {
				fault = make_fault("CallArgs");
				size_t offset = start;
				while (i) {
					const auto &part = *parameters[--i];
					offset -= part.width;
					library::Owned::release(part, value.data() + offset);
				}
			}
		}
	}
	claimed = {};
	answer(task, std::move(value), fault);
	task = TaskRef();
	drain();
}

void Runtime::answer(const TaskRef &p_task, std::vector<Slot> p_value, Slot p_fault) {
	if (!p_task->task) {
		exec::Outcome out;
		if (p_fault) {
			out.values = { p_fault };
			out.exit = k::ExitKind::FAULT;
		} else {
			out.values = std::move(p_value);
		}
		settle(p_task, std::move(out));
		return;
	}
	const exec::TypeRecord &type = p_task->task->image().record(p_task->task->resume_type());
	if (type.name == "Answer") {
		p_value.resize(type.width);
		if (p_fault) {
			p_value[0] = p_fault;
		}
		type.mark(type.cases[p_fault ? 1 : 0], p_value.data());
		p_fault = 0;
	}
	exec::Thread &thread = exec::this_thread();
	exec::Outcome out;
	bool received = false;
	const Constructions objects;
	{
		const Entered in(Ctx::running(*p_task));
		const uint64_t plan = p_task->plan;
		if (p_fault || plan != TaskRecord::NONE) {
			out = p_task->task->stop(thread, p_fault ? REQUESTED : plan);
			if (p_fault) {
				out.exit = k::ExitKind::FAULT;
				out.values = { p_fault };
			}
		} else {
			out = p_task->task->resume(thread, p_value.data(), &received);
		}
	}
	const bool failed = out.status != exec::Outcome::PARKED && out.exit != k::ExitKind::OK;
	settle(p_task, std::move(out));
	objects.finish(failed);
	if (!received && !p_fault && type.drop) {
		type.drop(type, p_value.data());
	}
}

void Runtime::on_fault(const exec::EntryInfo &p_entry, Slot p_fault, exec::Raised &r_at) {
	const Ctx owner = current_ctx();
	if (owner.evaluation == Ctx::Evaluation::METHOD_LIST) {
		return;
	}
	{
		std::lock_guard<std::mutex> lock(mutex);
		seal_owner(owner);
	}
	if (owner.evaluation == Ctx::Evaluation::CONSTANT) {
		return;
	}
	report(p_fault, r_at, owner.task() ? owner.task()->entry : p_entry.name);
}

bool Runtime::cancel_task(TaskRecord *p_task, uint64_t p_reason) {
	if ((p_task->stage == TaskRecord::RUNNING || p_task->stage == TaskRecord::PARKED) && p_task->plan == TaskRecord::NONE) {
		p_task->plan = p_reason;
		++seal_epoch;
		if (p_task->root) {
			roots[p_task->root].stopped_children.emplace(p_task->id, p_task);
		} else if (p_task->owner_task) {
			p_task->owner_task->owned.stopped_children.emplace(p_task->id, p_task);
		} else {
			syncs[p_task->owner_id].stopped_children.emplace(p_task->id, p_task);
		}
		return true;
	}
	return false;
}

void Runtime::propagate_cancel(const std::vector<TaskRecord *> &p_roots) {
	std::vector<TaskRecord *> stack(p_roots.begin(), p_roots.end());
	while (!stack.empty()) {
		TaskRecord *parent = stack.back();
		stack.pop_back();
		const uint64_t reason = parent->plan == TaskRecord::NONE ? REQUESTED : parent->plan.load();
		for (auto &[_, child] : parent->owned.children) {
			if (child->stage != TaskRecord::DONE && cancel_task(child, reason)) {
				stack.push_back(child);
			}
		}
	}
}

void Runtime::seal_owner(Ctx p_owner) {
	if (TaskRecord *task = p_owner.task()) {
		if (task->stage != TaskRecord::DONE) {
			const bool was_closing = task->closing();
			task->stage = TaskRecord::DRAINING;
			if (!was_closing || !task->owned.children.empty()) {
				++seal_epoch;
				propagate_cancel({ task });
			}
		}
		return;
	}
	const auto it = syncs.find(p_owner.id());
	if (it == syncs.end()) {
		return;
	}
	if (!it->second.closed) {
		it->second.closed = true;
		++seal_epoch;
	}
	std::vector<TaskRecord *> direct;
	for (auto &[_, child] : it->second.children) {
		if (cancel_task(child, REQUESTED)) {
			direct.push_back(child);
		}
	}
	propagate_cancel(direct);
}

Runtime::DirectOwner Runtime::direct_owner_locked(TaskRecord *p_task) {
	if (p_task->root) {
		const auto it = roots.find(p_task->root);
		return it == roots.end() ? DirectOwner{} : DirectOwner{ &it->second, it->second.closed, nullptr };
	}
	if (p_task->owner_task) {
		return DirectOwner{ &p_task->owner_task->owned, p_task->owner_task->closing(), p_task->owner_task };
	}
	const auto it = syncs.find(p_task->owner_id);
	return it == syncs.end() ? DirectOwner{} : DirectOwner{ &it->second, it->second.closed, nullptr };
}

void Runtime::erase_owner_if_idle_locked(TaskRecord *p_task) {
	if (p_task->root) {
		if (const auto it = roots.find(p_task->root); it != roots.end() && it->second.children.empty()) {
			roots.erase(it);
		}
	} else if (!p_task->owner_task) {
		if (const auto it = syncs.find(p_task->owner_id); it != syncs.end() && it->second.children.empty()) {
			syncs.erase(it);
		}
	}
}

TaskRecord *Runtime::owner_head_locked(const DirectOwner &p_owner, TaskRecord *p_candidate) {
	if (!p_owner.state) {
		return p_candidate;
	}
	if (p_owner.closed) {
		return p_owner.state->children.empty() ? nullptr : p_owner.state->children.begin()->second;
	}
	if (p_candidate->plan != TaskRecord::NONE) {
		auto &stopped = p_owner.state->stopped_children;
		return (!stopped.empty() && stopped.begin()->second == p_candidate) ? p_candidate : nullptr;
	}
	return p_candidate;
}

TaskRef Runtime::owner_ready_locked(const DirectOwner &p_owner) {
	if (!p_owner.state) {
		return {};
	}
	if (p_owner.closed) {
		if (!p_owner.state->children.empty()) {
			TaskRecord *next = p_owner.state->children.begin()->second;
			if (next->deferred || p_owner.state->deferred) {
				next->deferred = false;
				return TaskRef(next);
			}
			return {};
		}
		if (p_owner.task && (p_owner.task->deferred || p_owner.state->deferred) &&
				(p_owner.task->stage == TaskRecord::PARKED || p_owner.task->stage == TaskRecord::FINISHING || p_owner.task->stage == TaskRecord::DECIDED)) {
			p_owner.task->deferred = false;
			p_owner.state->deferred = false;
			return TaskRef(p_owner.task);
		}
		return {};
	}
	if (!p_owner.state->stopped_children.empty()) {
		TaskRecord *next = p_owner.state->stopped_children.begin()->second;
		if (next->deferred) {
			next->deferred = false;
			return TaskRef(next);
		}
	}
	return {};
}

std::vector<TaskRef> Runtime::close_root(uint64_t p_binding) {
	std::vector<TaskRef> own_local;
	std::vector<TaskRef> external_waiters;
	const std::thread::id here = std::this_thread::get_id();
	{
		std::lock_guard<std::mutex> lock(mutex);
		PetInstance::unbind(p_binding);
		if (roots.empty() && by_receiver.empty() && waits_by_binding.empty()) {
			return external_waiters;
		}
		const auto root_it = roots.find(p_binding);
		const auto recv_it = by_receiver.find(p_binding);
		const auto wait_it = waits_by_binding.find(p_binding);
		if (root_it == roots.end() && recv_it == by_receiver.end() && wait_it == waits_by_binding.end()) {
			return external_waiters;
		}
		std::vector<TaskRecord *> direct;
		if (root_it != roots.end()) {
			root_it->second.closed = true;
			++seal_epoch;
			for (auto &[_, t] : root_it->second.children) {
				if (cancel_task(t, OWNER_FREED)) {
					direct.push_back(t);
				}
			}
		}
		if (recv_it != by_receiver.end()) {
			for (TaskRecord *t = recv_it->second.head; t; t = t->recv_next) {
				if (cancel_task(t, OWNER_FREED)) {
					direct.push_back(t);
				}
			}
		}
		std::vector<TaskRecord *> wait_order;
		if (wait_it != waits_by_binding.end()) {
			for (Wait *w = wait_it->second.tail; w; w = w->src_prev) {
				TaskRecord *t = w->task.get();
				if (cancel_task(t, AWAITED_FREED)) {
					direct.push_back(t);
				}
				wait_order.push_back(t);
			}
		}
		propagate_cancel(direct);
		auto route = [&](TaskRecord *t, std::vector<TaskRef> &r_local) {
			if (t->stage == TaskRecord::DONE) {
				return;
			}
			if (t->thread == here) {
				r_local.emplace_back(t);
			} else {
				foreign_inbox[t->thread].emplace_back(t);
				foreign_pending.store(true, std::memory_order_release);
			}
		};
		if (root_it != roots.end() && !root_it->second.children.empty()) {
			root_it->second.deferred = true;
			if (TaskRef first = owner_ready_locked({ &root_it->second, true, nullptr })) {
				route(first.get(), own_local);
			}
		}
		if (recv_it != by_receiver.end()) {
			for (TaskRecord *t = recv_it->second.head; t; t = t->recv_next) {
				if (t->root != p_binding) {
					route(t, own_local);
				}
			}
		}
		for (TaskRecord *t : wait_order) {
			if (t->root != p_binding && t->receiver != p_binding) {
				route(t, external_waiters);
			}
		}
	}
	enqueue_tasks(std::move(own_local));
	return external_waiters;
}

void Runtime::enqueue_tasks(std::vector<TaskRef> p_tasks) {
	for (TaskRef &t : p_tasks) {
		enqueue_local_task(std::move(t));
	}
}

void Runtime::source_freed(uint64_t p_source) {
	std::vector<TaskRef> local_stopped;
	const std::thread::id here = std::this_thread::get_id();
	{
		std::lock_guard<std::mutex> lock(mutex);
		watched_sources.erase(p_source);
		const auto wait_it = waits_by_source.find(p_source);
		if (wait_it == waits_by_source.end()) {
			return;
		}
		std::vector<TaskRecord *> direct;
		std::vector<TaskRecord *> wait_order;
		for (Wait *w = wait_it->second.tail; w; w = w->src_prev) {
			TaskRecord *t = w->task.get();
			if (cancel_task(t, AWAITED_FREED)) {
				direct.push_back(t);
			}
			wait_order.push_back(t);
		}
		propagate_cancel(direct);
		for (TaskRecord *t : wait_order) {
			if (t->stage == TaskRecord::DONE) {
				continue;
			}
			if (t->thread == here) {
				local_stopped.emplace_back(t);
			} else {
				foreign_inbox[t->thread].emplace_back(t);
				foreign_pending.store(true, std::memory_order_release);
			}
		}
	}
	enqueue_tasks(std::move(local_stopped));
}

void Runtime::enqueue_retired(Retired p_retired) {
	ThreadWork &work = thread_work();
	if (!work.alive) {
		return;
	}
	work.top().push_back(WorkItem::make_retired(std::move(p_retired)));
}

void Runtime::enqueue_local_task(TaskRef p_task) {
	ThreadWork &work = thread_work();
	if (!work.alive) {
		return;
	}
	work.top().push_back(WorkItem::make_task(std::move(p_task)));
}

void Runtime::enqueue_local_batch(Batch p_batch) {
	ThreadWork &work = thread_work();
	if (!work.alive) {
		return;
	}
	work.top().push_back(WorkItem::make_batch(std::move(p_batch)));
}

void Runtime::settle(const TaskRef &p_task, exec::Outcome p_outcome, bool p_enqueue) {
	decltype(waits)::node_type unused;
	std::vector<TaskRef> drop_outside;
	const bool parked = p_outcome.status == exec::Outcome::PARKED;
	uint64_t ready_ticket = 0;
	bool enqueue_task = false;
	{
		std::lock_guard<std::mutex> lock(mutex);
		if (parked) {
			p_task->stage = TaskRecord::PARKED;
			if (p_task->plan != TaskRecord::NONE) {
				enqueue_task = true;
			} else if (p_task->ticket) {
				if (const auto it = waits.find(p_task->ticket); it != waits.end() && it->second.ready()) {
					ready_ticket = p_task->ticket;
				}
			}
		} else {
			// A stop can land between registration and park.
			if (p_task->ticket) {
				if (const auto it = waits.find(std::exchange(p_task->ticket, 0)); it != waits.end()) {
					unlink_wait(it->second);
					it->second.unwatch_all(drop_outside);
					unused = waits.extract(it);
				}
			}
			p_task->outcome = std::move(p_outcome);
			seal_owner(Ctx::running(*p_task));
		}
	}
	drop_outside.clear();
	if (parked) {
		if (enqueue_task && p_enqueue) {
			enqueue_local_task(p_task);
		} else if (ready_ticket) {
			Batch batch;
			batch.wake.push_back(ready_ticket);
			enqueue_local_batch(std::move(batch));
		}
		return;
	}
	if (unused) {
		unused.mapped().disconnect();
		unused = {};
	}
	if (p_task->outcome.status == exec::Outcome::STUCK) {
		report_stuck(p_task->entry);
	} else if (p_task->outcome.exit == k::ExitKind::FAULT) {
		report(p_task->outcome.values[0], p_task->outcome.at, p_task->entry);
	}
	{
		std::lock_guard<std::mutex> lock(mutex);
		p_task->stage = TaskRecord::FINISHING;
	}
	if (p_enqueue) {
		enqueue_local_task(p_task);
	}
}

bool Runtime::combinator_blocked_locked(TaskRecord *p_task) {
	const DirectOwner direct = direct_owner_locked(p_task);
	if (!direct.closed) {
		return false;
	}
	TaskRecord *top = p_task;
	while (!top->root && top->owner_task && top->owner_task->closing()) {
		top = top->owner_task;
	}
	TaskRecord *first = owner_head_locked(direct_owner_locked(top), top);
	while (first && !first->owned.children.empty()) {
		first = first->owned.children.begin()->second;
	}
	if (first != p_task) {
		top->deferred = true;
		p_task->deferred = true;
		return true;
	}
	return false;
}

TaskRecord *Runtime::locate_leaf_locked(TaskRecord *p_task, TaskRef &r_cursor, uint64_t &r_epoch, bool &r_blocked) {
	r_blocked = false;
	if (!p_task || p_task->stage == TaskRecord::DONE) {
		return nullptr;
	}
	if (r_cursor && r_epoch == seal_epoch) {
		TaskRecord *cur = r_cursor.get();
		while (cur && cur->stage == TaskRecord::DONE && cur != p_task) {
			cur = (!cur->root && cur->owner_task) ? cur->owner_task : nullptr;
		}
		if (cur && cur->stage != TaskRecord::DONE) {
			while (!cur->owned.children.empty()) {
				cur = cur->owned.children.begin()->second;
			}
			if (cur->stage == TaskRecord::RUNNING || cur->stage == TaskRecord::DRAINING) {
				for (TaskRecord *a = cur; a; a = (!a->root && a->owner_task) ? a->owner_task : nullptr) {
					a->deferred = true;
					a->owned.deferred = true;
					if (a == p_task) {
						break;
					}
				}
				p_task->deferred = true;
				p_task->owned.deferred = true;
				r_blocked = true;
				return nullptr;
			}
			r_cursor = TaskRef(cur);
			return cur;
		}
	}
	if (!p_task->closing() && p_task->stage != TaskRecord::DECIDED) {
		return nullptr;
	}
	TaskRecord *top = p_task;
	while (!top->root && top->owner_task && top->owner_task->closing()) {
		top = top->owner_task;
	}
	const DirectOwner owner = direct_owner_locked(top);
	TaskRecord *start = owner_head_locked(owner, top);
	if (!start) {
		if (owner.state && !owner.closed && top->plan != TaskRecord::NONE) {
			top->deferred = true;
			r_blocked = true;
		}
		return nullptr;
	}
	TaskRecord *leaf = start;
	while (!leaf->owned.children.empty()) {
		leaf = leaf->owned.children.begin()->second;
	}
	if (leaf->stage == TaskRecord::RUNNING || leaf->stage == TaskRecord::DRAINING) {
		for (TaskRecord *a = leaf; a; a = (!a->root && a->owner_task) ? a->owner_task : nullptr) {
			a->deferred = true;
			a->owned.deferred = true;
			if (a == start) {
				break;
			}
		}
		top->deferred = true;
		top->owned.deferred = true;
		if (owner.state && owner.closed) {
			owner.state->deferred = true;
		}
		r_blocked = true;
		return nullptr;
	}
	r_cursor = TaskRef(leaf);
	r_epoch = seal_epoch;
	return leaf;
}

TaskRef Runtime::publish_locked(TaskRecord *p_task, Batch &r_batch, std::vector<TaskRef> &r_drop) {
	p_task->stage = TaskRecord::DONE;
	const TaskRef published(p_task);
	auto obs = std::move(p_task->observers);
	p_task->observers.clear();
	for (const auto &[ticket, idx, slot] : obs) {
		const auto it = waits.find(ticket);
		if (it == waits.end()) {
			continue;
		}
		Wait &w = it->second;
		if (w.published(published, idx, slot, r_drop)) {
			if (w.task->task) {
				r_batch.wake.push_back(ticket);
			} else {
				r_batch.wave.push_back(ticket);
			}
		}
	}
	if (!p_task->root && p_task->outcome.exit == k::ExitKind::FAULT) {
		debts[p_task->owner_id].emplace(p_task->id, Failure{ p_task->outcome.values[0], p_task->outcome.at });
	}
	unlink_task(p_task, r_drop);

	const DirectOwner owner = direct_owner_locked(p_task);
	TaskRef unlocked;
	if (owner.state) {
		owner.state->children.erase(p_task->id);
		owner.state->stopped_children.erase(p_task->id);
		unlocked = owner_ready_locked(owner);
		erase_owner_if_idle_locked(p_task);
	}
	return unlocked;
}

namespace {

void drop_last(const exec::Image &p_image, exec::Outcome &r_outcome) {
	auto [id, value] = std::move(r_outcome.hand.back());
	r_outcome.hand.pop_back();
	const exec::TypeRecord &type = p_image.record(id);
	if (type.drop) {
		type.drop(type, value.data());
	}
}

} // namespace

void Runtime::stop(const TaskRef &p_task, uint64_t p_reason, bool p_enqueue) {
	exec::Outcome out;
	if (p_task->task) {
		const Entered in(Ctx::running(*p_task));
		out = p_task->task->stop(exec::this_thread(), p_reason);
	} else {
		out.exit = k::ExitKind::STOP;
		out.values = { p_reason };
	}
	settle(p_task, std::move(out), p_enqueue);
}

void Runtime::convert(TaskRecord &r_task) {
	const library::Owned hold(*std::exchange(r_task.conversion, nullptr), &r_task.converter);
	if (r_task.outcome.status != exec::Outcome::DONE || r_task.outcome.exit != k::ExitKind::OK) {
		return;
	}
	const auto &entry = exec::function_of(r_task.converter).target.info();
	const Ctx ctx = Ctx::running(r_task);
	std::vector<Slot> args(entry.params.front()->width);
	ctx.write(*entry.params.front(), args.data());
	args.insert(args.end(), r_task.outcome.values.begin(), r_task.outcome.values.end());
	r_task.outputs = entry.outputs;
	const Entered in(ctx);
	r_task.outcome = exec::run_function(exec::this_thread(), r_task.converter, args.data());
}

void Runtime::pull_foreign(ThreadWork &r_work) {
	std::vector<TaskRef> incoming;
	{
		std::lock_guard<std::mutex> lock(mutex);
		if (const auto it = foreign_inbox.find(std::this_thread::get_id()); it != foreign_inbox.end()) {
			incoming = std::move(it->second);
			foreign_inbox.erase(it);
			if (foreign_inbox.empty()) {
				foreign_pending.store(false, std::memory_order_release);
			}
		}
	}
	if (!incoming.empty()) {
		if (!r_work.top().empty()) {
			r_work.push_frame();
		}
		auto &frame = r_work.top();
		for (TaskRef &t : incoming) {
			frame.push_back(WorkItem::make_task(std::move(t)));
		}
	}
}

bool Runtime::cancel_leaving_thread(ThreadWork &r_work, bool p_initial) {
	std::vector<TaskRef> leaving;
	{
		std::lock_guard<std::mutex> lock(mutex);
		if (const auto it = tasks_by_thread.find(std::this_thread::get_id()); it != tasks_by_thread.end()) {
			std::vector<TaskRecord *> direct;
			for (TaskRecord *t = it->second.head; t; t = t->thread_next) {
				const bool newly_cancelled = cancel_task(t, REQUESTED);
				if (newly_cancelled) {
					direct.push_back(t);
				}
				if ((p_initial || newly_cancelled) && t->stage != TaskRecord::DONE && t->stage != TaskRecord::RUNNING && t->stage != TaskRecord::DRAINING) {
					leaving.emplace_back(t);
				}
			}
			propagate_cancel(direct);
			if (!it->second.head) {
				tasks_by_thread.erase(it);
			}
		}
	}
	if (leaving.empty()) {
		return false;
	}
	for (TaskRef &t : leaving) {
		r_work.top().push_back(WorkItem::make_task(std::move(t)));
	}
	return true;
}

void Runtime::step_retired(ThreadWork &r_work) {
	const size_t frame_idx = r_work.depth - 1;
	Retired &r = *r_work.stack[frame_idx].front().retired;
	if (r.next_incoming < r.incoming.size()) {
		const auto weak = r.incoming[r.next_incoming++];
		const DrainScope scope(r_work);
		disconnect_one_incoming(weak);
		return;
	}
	if (r.next_connection < r.connections.size()) {
		auto conn = std::move(r.connections[r.next_connection++]);
		const DrainScope scope(r_work);
		conn.reset();
		return;
	}
	while (r.cur_cls) {
		if (r.cur_member == 0) {
			r.cur_cls = r.cur_cls->base;
			r.cur_member = r.cur_cls ? r.cur_cls->members.size() : 0;
			continue;
		}
		const exec::Member &m = r.cur_cls->members[--r.cur_member];
		Slot *cell = r.members.get() + m.offset;
		if (m.layout.content().drop && m.layout.present(cell)) {
			const DrainScope scope(r_work);
			m.layout.release(cell);
			return;
		}
	}
	if (!r.batches.empty()) {
		auto node = r.batches.extract(r.batches.begin());
		const DrainScope scope(r_work);
		node = {};
		return;
	}
	r_work.stack[frame_idx].pop_front();
}

void Runtime::step_task(ThreadWork &r_work) {
	const size_t frame_idx = r_work.depth - 1;
	TaskRef root_task = r_work.stack[frame_idx].front().task;
	TaskRef cursor = r_work.stack[frame_idx].front().cursor;
	uint64_t epoch = r_work.stack[frame_idx].front().epoch;

	enum Action {
		POP_ONLY,
		STOP_PARKED,
		DECIDE_COMBINATOR,
		DROP_HAND,
		CONVERT,
		PUBLISH,
	} action = POP_ONLY;

	TaskRef leaf;
	decltype(waits)::node_type wait_node;
	std::vector<TaskRef> drop_outside;
	WorkItem popped;

	auto drop_safely = [&] {
		if (drop_outside.empty() && !wait_node && !leaf && !root_task && !cursor && !popped.task && !popped.cursor) {
			return;
		}
		const DrainScope scope(r_work);
		drop_outside.clear();
		wait_node = {};
		leaf = TaskRef();
		root_task = TaskRef();
		cursor = TaskRef();
		popped = {};
	};

	{
		std::lock_guard<std::mutex> lock(mutex);
		bool blocked = false;
		TaskRecord *target = locate_leaf_locked(root_task.get(), cursor, epoch, blocked);
		if (target) {
			leaf = TaskRef(target);
			r_work.stack[frame_idx].front().cursor = cursor;
			r_work.stack[frame_idx].front().epoch = epoch;
			if (target->stage == TaskRecord::PARKED) {
				if (target->ticket) {
					if (const auto it = waits.find(std::exchange(target->ticket, 0)); it != waits.end()) {
						unlink_wait(it->second);
						it->second.unwatch_all(drop_outside);
						wait_node = waits.extract(it);
					}
				}
				target->stage = TaskRecord::DRAINING;
				action = STOP_PARKED;
			} else if (target->stage == TaskRecord::DECIDED) {
				if (target->ticket) {
					if (const auto it = waits.find(std::exchange(target->ticket, 0)); it != waits.end()) {
						unlink_wait(it->second);
						it->second.unwatch_all(drop_outside);
						wait_node = waits.extract(it);
					}
				}
				target->stage = TaskRecord::DRAINING;
				action = DECIDE_COMBINATOR;
			} else if (target->stage == TaskRecord::FINISHING) {
				target->stage = TaskRecord::DRAINING;
				if (!target->outcome.hand.empty()) {
					action = DROP_HAND;
				} else {
					action = target->conversion ? CONVERT : PUBLISH;
				}
			}
		}
	}

	if (action == POP_ONLY) {
		popped = std::move(r_work.stack[frame_idx].front());
		r_work.stack[frame_idx].pop_front();
		drop_safely();
		return;
	}
	if (action == STOP_PARKED) {
		const DrainScope scope(r_work);
		drop_outside.clear();
		if (wait_node) {
			wait_node.mapped().disconnect();
			wait_node = {};
		}
		stop(leaf, leaf->plan, false);
		leaf = TaskRef();
		root_task = TaskRef();
		cursor = TaskRef();
		return;
	}
	if (action == DECIDE_COMBINATOR) {
		const DrainScope scope(r_work);
		drop_outside.clear();
		if (wait_node) {
			receive(wait_node.mapped(), false);
			wait_node = {};
		}
		leaf = TaskRef();
		root_task = TaskRef();
		cursor = TaskRef();
		return;
	}
	if (action == DROP_HAND) {
		{
			const DrainScope scope(r_work);
			drop_outside.clear();
			drop_last(leaf->task->image(), leaf->outcome);
		}
		{
			std::lock_guard<std::mutex> lock(mutex);
			if (leaf->stage == TaskRecord::DRAINING) {
				leaf->stage = TaskRecord::FINISHING;
			}
		}
		drop_safely();
		return;
	}
	if (action == CONVERT) {
		{
			const DrainScope scope(r_work);
			drop_outside.clear();
			collect(leaf->id, leaf->outputs, leaf->outcome);
			convert(*leaf);
		}
		{
			std::lock_guard<std::mutex> lock(mutex);
			if (leaf->stage == TaskRecord::DRAINING) {
				leaf->stage = TaskRecord::FINISHING;
			}
		}
		drop_safely();
		return;
	}
	{
		const DrainScope scope(r_work);
		drop_outside.clear();
		collect(leaf->id, leaf->outputs, leaf->outcome);
		if (leaf->task && PetExecTest::logging_tasks()) {
			PetExecTest::record_task(leaf->entry + " " + outcome_text(leaf->outputs, leaf->outcome));
		}
		leaf->task.reset();
		leaf->preloads.clear();
	}
	r_work.pop_empty_frames();
	if (r_work.depth > frame_idx + 1 && !r_work.stack[r_work.depth - 1].empty()) {
		{
			std::lock_guard<std::mutex> lock(mutex);
			if (leaf->stage == TaskRecord::DRAINING) {
				leaf->stage = TaskRecord::FINISHING;
			}
		}
		drop_safely();
		return;
	}

	Batch batch;
	TaskRef unlocked;
	bool popped_root = false;
	TaskRef next_cursor;
	{
		std::lock_guard<std::mutex> lock(mutex);
		if (!leaf->root && leaf->owner_task) {
			next_cursor = TaskRef(leaf->owner_task);
		}
		unlocked = publish_locked(leaf.get(), batch, drop_outside);
		popped_root = (leaf.get() == root_task.get());
	}

	if (popped_root) {
		popped = std::move(r_work.stack[frame_idx].front());
		r_work.stack[frame_idx].pop_front();
	} else {
		r_work.stack[frame_idx].front().cursor = std::move(next_cursor);
	}
	if (unlocked && unlocked.get() != root_task.get() && (popped_root || unlocked.get() != r_work.stack[frame_idx].front().cursor.get())) {
		r_work.stack[frame_idx].push_front(WorkItem::make_task(std::move(unlocked)));
	}
	r_work.pop_empty_frames();
	if (!batch.wave.empty() || !batch.wake.empty()) {
		if (!r_work.top().empty()) {
			r_work.push_frame();
		}
		r_work.top().push_back(WorkItem::make_batch(std::move(batch)));
	}
	drop_safely();
}

void Runtime::step_batch(ThreadWork &r_work) {
	const size_t frame_idx = r_work.depth - 1;
	while (r_work.stack[frame_idx].front().batch->wave_head < r_work.stack[frame_idx].front().batch->wave.size()) {
		const uint64_t ticket = r_work.stack[frame_idx].front().batch->wave[r_work.stack[frame_idx].front().batch->wave_head++];
		TaskRef comb;
		decltype(waits)::node_type wait_node;
		std::vector<TaskRef> drop_outside;
		bool blocked = false;
		{
			std::lock_guard<std::mutex> lock(mutex);
			const auto it = waits.find(ticket);
			if (it == waits.end() || !it->second.ready() || it->second.task->thread != std::this_thread::get_id()) {
				continue;
			}
			comb = it->second.task;
			if (combinator_blocked_locked(comb.get())) {
				blocked = true;
			} else {
				comb->ticket = 0;
				comb->stage = TaskRecord::DRAINING;
				unlink_wait(it->second);
				it->second.unwatch_all(drop_outside);
				wait_node = waits.extract(it);
			}
		}
		if (blocked || !wait_node) {
			{
				const DrainScope scope(r_work);
				drop_outside.clear();
				comb = TaskRef();
				wait_node = {};
			}
			r_work.pop_empty_frames();
			if (r_work.depth > frame_idx + 1 && !r_work.stack[r_work.depth - 1].empty()) {
				return;
			}
			continue;
		}
		exec::Outcome out;
		bool cancelled = false;
		uint64_t reason = 0;
		bool needs_report = false;
		{
			const DrainScope scope(r_work);
			drop_outside.clear();
			prepare_combinator(wait_node.mapped(), out, cancelled, reason, needs_report);
			wait_node = {};
		}
		if (needs_report) {
			const DrainScope scope(r_work);
			settle(comb, std::move(out));
			comb = TaskRef();
			return;
		}
		TaskRef unlocked;
		{
			std::lock_guard<std::mutex> lock(mutex);
			if (cancelled && comb->plan == TaskRecord::NONE) {
				comb->plan = reason;
			}
			comb->outcome = std::move(out);
			unlocked = publish_locked(comb.get(), *r_work.stack[frame_idx].front().batch, drop_outside);
		}
		if (unlocked) {
			r_work.stack[frame_idx].insert(r_work.stack[frame_idx].begin() + 1, WorkItem::make_task(std::move(unlocked)));
		}
		{
			const DrainScope scope(r_work);
			drop_outside.clear();
			comb = TaskRef();
		}
		r_work.pop_empty_frames();
		if (r_work.depth > frame_idx + 1 && !r_work.stack[r_work.depth - 1].empty()) {
			return;
		}
	}

	auto &batch = *r_work.stack[frame_idx].front().batch;
	if (batch.wake_head >= batch.wake.size()) {
		r_work.stack[frame_idx].pop_front();
		return;
	}
	const uint64_t ticket = batch.wake[batch.wake_head++];
	if (batch.wake_head >= batch.wake.size()) {
		r_work.stack[frame_idx].pop_front();
		r_work.pop_empty_frames();
	}

	TaskRef task;
	decltype(waits)::node_type wait_node;
	std::vector<TaskRef> drop_outside;
	{
		std::lock_guard<std::mutex> lock(mutex);
		const auto it = waits.find(ticket);
		if (it == waits.end() || !it->second.ready() || it->second.task->thread != std::this_thread::get_id()) {
			return;
		}
		task = it->second.task;
		task->ticket = 0;
		task->stage = TaskRecord::RUNNING;
		unlink_wait(it->second);
		it->second.unwatch_all(drop_outside);
		wait_node = waits.extract(it);
	}
	const DrainScope scope(r_work);
	drop_outside.clear();
	receive(wait_node.mapped());
	wait_node = {};
	task = TaskRef();
}

bool Runtime::drain(bool p_leaving) {
	ThreadWork &work = thread_work();
	if (!work.alive) {
		return false;
	}
	if (!p_leaving && !work.has_work() && !foreign_pending.load(std::memory_order_acquire)) {
		return false;
	}
	if (p_leaving) {
		cancel_leaving_thread(work, true);
	}
	bool did_any = false;
	for (;;) {
		if (foreign_pending.load(std::memory_order_acquire)) {
			pull_foreign(work);
		}
		work.pop_empty_frames();
		if (work.top().empty()) {
			if (p_leaving && cancel_leaving_thread(work, false)) {
				continue;
			}
			return did_any;
		}
		did_any = true;
		switch (work.top().front().kind) {
			case WorkItem::RETIRED:
				step_retired(work);
				break;
			case WorkItem::TASK:
				step_task(work);
				break;
			case WorkItem::BATCH:
				step_batch(work);
				break;
		}
	}
}

static void release_result(const exec::Host::Types &p_outputs, exec::Outcome &r_outcome) {
	if (r_outcome.status == exec::Outcome::DONE && r_outcome.exit == k::ExitKind::OK) {
		size_t offset = r_outcome.values.size();
		for (auto it = p_outputs.rbegin(); it != p_outputs.rend(); ++it) {
			offset -= (*it)->width;
			library::Owned::release(**it, r_outcome.values.data() + offset);
		}
	}
}

void Runtime::collect(uint64_t p_owner, const Types &p_outputs, exec::Outcome &r_outcome) {
	decltype(debts)::node_type due;
	{
		std::lock_guard<std::mutex> lock(mutex);
		due = debts.extract(p_owner);
	}
	if (!due || r_outcome.status != exec::Outcome::DONE) {
		return;
	}
	auto &entries = due.mapped();
	auto first = std::min_element(entries.begin(), entries.end(), [](const auto &a, const auto &b) {
		return a.second.at.order < b.second.at.order;
	});
	if (first == entries.end() || (r_outcome.exit == k::ExitKind::FAULT && r_outcome.at.order <= first->second.at.order)) {
		return;
	}
	release_result(p_outputs, r_outcome);
	r_outcome.exit = k::ExitKind::FAULT;
	r_outcome.values = { first->second.fault };
	r_outcome.at = std::move(first->second.at);
}

void Runtime::finish(Ctx p_owner, exec::EntryRef p_entry, exec::Outcome &r_outcome) {
	TaskRef first_child;
	{
		std::lock_guard<std::mutex> lock(mutex);
		if (r_outcome.exit != k::ExitKind::FAULT) {
			seal_owner(p_owner);
		}
		if (const auto it = syncs.find(p_owner.id()); it != syncs.end()) {
			it->second.closed = true;
			if (!it->second.children.empty()) {
				it->second.deferred = true;
				first_child = owner_ready_locked({ &it->second, true, nullptr });
			} else {
				syncs.erase(it);
			}
		}
	}
	if (first_child) {
		enqueue_local_task(std::move(first_child));
	}
	drain();
	while (!r_outcome.hand.empty()) {
		drop_last(*p_entry.image, r_outcome);
		drain();
	}
	collect(p_owner.id(), p_entry.info().outputs, r_outcome);
}

bool Runtime::foreign_root(uint64_t p_root) const {
	const auto it = roots.find(p_root);
	if (it == roots.end() || it->second.children.empty()) {
		return false;
	}
	return it->second.children.begin()->second->thread != std::this_thread::get_id();
}

bool Runtime::can_adopt_here(uint64_t p_root) {
	const std::lock_guard<std::mutex> lock(mutex);
	return !foreign_root(p_root);
}

TaskRecord *Runtime::start(const StartSite &p_site, exec::Thread &p_thread, const Slot *p_args, const char *&r_error) {
	const exec::TypeRecord &layout = *p_site.entry.info().params.front();
	const TaskRef task(new TaskRecord(Ctx::read(layout, p_args)));
	task->outputs = p_site.entry.info().outputs;
	task->entry = p_site.entry.info().name;
	task->receiver = p_site.binding(p_args);
	std::vector<Slot> args(p_args, p_args + p_site.width);
	const Ctx ctx = Ctx::running(*task);
	ctx.write(layout, args.data());
	task->task = exec::Task::make(p_site.entry.image->hold(), p_site.entry.entry, args.data());
	task->preloads = retain_running(*p_site.entry.image);
	{
		std::lock_guard<std::mutex> lock(mutex);
		if (p_site.method && !PetInstance::live(task->receiver)) {
			r_error = "BindingTerminated";
			return nullptr;
		}
		if (const uint64_t root = current_ctx().delivery_root) {
			if (foreign_root(root)) {
				r_error = "ForeignThread";
				return nullptr;
			}
			task->root = root;
			task->owner_task = nullptr;
		}
		if (p_site.conversion) {
			task->conversion = p_site.conversion;
			task->converter = p_args[p_site.width];
		}
		link_task(task.get());
	}
	const Constructions objects;
	exec::Outcome out;
	{
		const Entered in(ctx);
		out = task->task->start(p_thread);
	}
	const bool failed = out.status != exec::Outcome::PARKED && out.exit != k::ExitKind::OK;
	settle(task, std::move(out));
	objects.finish(failed);
	drain();
	return task->retain();
}

std::vector<exec::EntryRef> Runtime::request_entries(const exec::RequestFn &p_ask) {
	if (p_ask.call == &Runtime::task_start) {
		return { static_cast<const StartSite *>(p_ask.context)->entry };
	}
	if (p_ask.call == Returning::run) {
		return library::decode_defaults(static_cast<const Returning *>(p_ask.context)->fn);
	}
	return {};
}

const exec::Class *Runtime::made_class(const exec::RequestFn &p_ask) {
	return p_ask.call == &Runtime::object_new ? static_cast<const exec::Class *>(p_ask.context) : nullptr;
}

uint32_t Runtime::task_start(exec::Thread &p_thread, void *p_context, const Slot *p_args, Slot *r_payload) {
	const StartSite &site = *static_cast<const StartSite *>(p_context);
	const char *error = "CallDepth";
	TaskRecord *task = p_thread.depth >= MAX_DEPTH ? nullptr : get().start(site, p_thread, p_args, error);
	if (!task) {
		if (site.conversion) {
			library::Owned::release(*site.conversion, const_cast<Slot *>(p_args + site.width));
		}
		size_t offset = site.width;
		const auto &params = site.entry.info().params;
		for (auto it = params.rbegin(); it != params.rend(); ++it) {
			offset -= (*it)->width;
			if ((*it)->drop) {
				(*it)->drop(**it, const_cast<Slot *>(p_args + offset));
			}
		}
		r_payload[0] = make_fault(error);
		return 1;
	}
	r_payload[0] = Slot(uintptr_t(task));
	return 0;
}

uint32_t Runtime::task_detach(exec::Thread &, void *p_context, const Slot *p_args, Slot *r_payload) {
	Ctx owner = current_ctx();
	if (p_context) {
		const auto &layout = *static_cast<const Types *>(p_context)->front();
		owner = Ctx::read(layout, p_args);
		p_args += layout.width;
	}
	auto *task = reinterpret_cast<TaskRecord *>(uintptr_t(p_args[0]));
	Runtime &runtime = get();
	TaskRef src_ready;
	TaskRef dst_ready;
	{
		std::lock_guard<std::mutex> lock(runtime.mutex);
		const uint64_t root = p_args[2];
		const char *fault = nullptr;
		if (task->thread != std::this_thread::get_id()) {
			fault = "ForeignThread";
		} else if (!task->belongs_to(owner) || stop_pending()) {
			fault = "TaskNotOwner";
		} else if (!PetInstance::live(root)) {
			fault = "BindingTerminated";
		} else if (runtime.foreign_root(root)) {
			fault = "ForeignThread";
		}
		if (fault) {
			r_payload[0] = make_fault(fault);
			return 1;
		}
		if (task->stage != TaskRecord::DONE) {
			const DirectOwner src = runtime.direct_owner_locked(task);
			if (src.state) {
				src.state->children.erase(task->id);
				src.state->stopped_children.erase(task->id);
				src_ready = runtime.owner_ready_locked(src);
				runtime.erase_owner_if_idle_locked(task);
			}
			auto &dst = runtime.roots[root];
			dst.children.emplace_hint(dst.children.end(), task->id, task);
			if (task->plan != TaskRecord::NONE) {
				dst.stopped_children.emplace_hint(dst.stopped_children.end(), task->id, task);
			}
		}
		task->root = root;
		task->owner_task = nullptr;
		++runtime.seal_epoch;
		if (task->stage != TaskRecord::DONE && (task->closing() || task->stage == TaskRecord::DECIDED)) {
			if (task->plan != TaskRecord::NONE) {
				task->deferred = true;
				dst_ready = runtime.owner_ready_locked(runtime.direct_owner_locked(task));
			} else {
				task->deferred = false;
				dst_ready = TaskRef(task);
			}
		}
		if (const auto owed = runtime.debts.find(task->owner_id); owed != runtime.debts.end()) {
			owed->second.erase(task->id);
			if (owed->second.empty()) {
				runtime.debts.erase(owed);
			}
		}
	}
	if (src_ready) {
		runtime.enqueue_local_task(std::move(src_ready));
	}
	if (dst_ready) {
		runtime.enqueue_local_task(std::move(dst_ready));
	}
	return 0;
}

uint32_t Runtime::task_cancel(exec::Thread &, void *p_context, const Slot *p_args, Slot *r_payload) {
	const auto &types = *static_cast<const Types *>(p_context);
	const auto owner = Ctx::read(*types[0], p_args);
	p_args += types[0]->width;
	auto *task = reinterpret_cast<TaskRecord *>(uintptr_t(p_args[0]));
	const bool self = !types[1]->case_of(p_args + 1).parts.empty();
	Runtime &runtime = get();
	bool newly_cancelled = false;
	{
		std::lock_guard<std::mutex> lock(runtime.mutex);
		if (task->thread != std::this_thread::get_id()) {
			r_payload[0] = make_fault("ForeignThread");
			return 1;
		}
		if (!task->belongs_to(owner) && !(self && task->root && task->root == p_args[2])) {
			r_payload[0] = make_fault("TaskNotOwner");
			return 1;
		}
		if (runtime.cancel_task(task, REQUESTED)) {
			runtime.propagate_cancel({ task });
			newly_cancelled = true;
		}
	}
	if (newly_cancelled) {
		runtime.enqueue_local_task(TaskRef(task));
	}
	return 0;
}

TaskRecord::~TaskRecord() {
	if (stage == DONE) {
		release_result(outputs, outcome);
	}
}

uint32_t Runtime::task_release(exec::Thread &, void *, const Slot *p_args, Slot *) {
	reinterpret_cast<TaskRecord *>(uintptr_t(p_args[0]))->release();
	return 0;
}

// The host's entries -----------------------------------------------------------------

const exec::TypeRecord &Taken::type(size_t p_index) const {
	if (p_index >= most && rest) {
		return *rest;
	}
	if (together) {
		return *together->cases.back().parts[p_index].type;
	}
	return signature ? *signature->args[p_index] : *entry->params[before + p_index];
}

void Taken::join(const exec::TypeRecord *p_all) {
	together = p_all;
	rest = nullptr;
	if (p_all) {
		rest = exec::rest_of(*p_all);
		most = p_all->cases.back().parts.size() - size_t(rest != nullptr);
		least = most + 1 - p_all->cases.size();
	}
}

Taken Runtime::taken(const exec::TypeRecord &p_signature) {
	Taken all;
	all.signature = &p_signature;
	all.least = all.most = p_signature.args.size() - 1;
	all.join(exec::together(p_signature));
	return all;
}

Taken Runtime::taken(exec::EntryRef p_entry, bool p_on_object) {
	const exec::EntryInfo &info = p_entry.info();
	Taken all;
	all.entry = &info;
	all.before = p_on_object ? 2 : 1;
	all.least = all.most = info.params.size() - all.before;
	// The loader has seen that such a sum is Args[G] (exec::takes_arguments).
	const auto *args = all.most == 1 ? p_entry.image->program().types[info.contract->inputs[all.before]].if_is<k::TyNode::Sum>() : nullptr;
	if (args && args->role == k::SumRole::VALUE) {
		all.join(info.params[all.before]);
	}
	return all;
}

namespace {

// The first block's parameters as the host fills them: the Ctx, the owner with
// the binding that the host enters on (spec §8.2.2) if there is one, and the arguments.
bool arguments(const Taken &p_taken, const std::optional<exec::BindingRef> &p_self, Ctx p_ctx, const Variant **p_args, int p_count, std::vector<Slot> &r_slots, bool &r_dying, GDExtensionCallError &r_error) {
	const size_t count = size_t(p_count);
	if (count < p_taken.least || (!p_taken.rest && count > p_taken.most)) {
		r_error.error = count < p_taken.least ? GDEXTENSION_CALL_ERROR_TOO_FEW_ARGUMENTS : GDEXTENSION_CALL_ERROR_TOO_MANY_ARGUMENTS;
		r_error.expected = int32_t(count < p_taken.least ? p_taken.least : p_taken.most);
		return false;
	}
	const exec::TypeRecord &layout = *p_taken.entry->params.front();
	r_slots.resize(layout.width);
	p_ctx.write(layout, r_slots.data());
	// Where the values begin that the entry gets with a hold of its own, and lets
	// go: the receiver, unless the entry only borrows it, and the arguments.
	std::vector<std::pair<size_t, const exec::TypeRecord *>> given;
	const auto release_given = [&] {
		for (auto held = given.rbegin(); held != given.rend(); ++held) {
			if (held->second->drop) {
				held->second->drop(*held->second, r_slots.data() + held->first);
			}
		}
	};
	if (p_self) {
		const exec::TypeRecord &self = *p_taken.entry->params[1];
		// One that is being destroyed takes no hold, and still runs (spec §4.2.2 第 2 点).
		r_dying = self.holds && !library::hold_object(p_self->object_id);
		if (self.holds && !r_dying) {
			given.emplace_back(r_slots.size(), &self);
		}
		r_slots.push_back(p_self->object_id);
		r_slots.push_back(p_self->binding);
	}
	const size_t behind = r_slots.size();
	// Together they are the parts of the case for their number.
	const exec::Case *as = nullptr;
	const bool with_seg = p_taken.rest != nullptr && count >= p_taken.most;
	if (const exec::TypeRecord *all = p_taken.together) {
		as = with_seg ? &all->cases.back() : &all->cases[count - p_taken.least];
		r_slots.resize(behind + all->width);
		all->mark(*as, r_slots.data() + behind);
	}
	const size_t fixed = std::min(count, p_taken.most);
	for (size_t i = 0; i < fixed; i++) {
		const exec::TypeRecord &type = p_taken.type(i);
		const size_t at = as ? behind + as->parts[i].offset : r_slots.size();
		if (!as) {
			r_slots.resize(at + type.width);
		}
		const Crossing *c = find_crossing(type);
		if (!c || !c->receive(type, *p_args[i], r_slots.data() + at)) {
			r_error = { GDEXTENSION_CALL_ERROR_INVALID_ARGUMENT, int32_t(i), int32_t(c ? c->type : Variant::NIL) };
			// The entry does not run, so nobody else lets the ones before it go, the last one
			// first (spec §4.3.1 第 4 点). What that runs does not change the answer.
			release_given();
			return false;
		}
		given.emplace_back(at, &type);
	}
	if (with_seg) {
		const size_t extra = count - p_taken.most;
		Slot &seg_slot = r_slots[behind + as->parts.back().offset];
		if (extra == 0) {
			seg_slot = 0;
		} else {
			const exec::TypeRecord &elem = *p_taken.rest;
			const Crossing *c = find_crossing(elem);
			const uint32_t w = elem.width;
			std::vector<Slot> seg_slots(extra * w);
			for (size_t k = 0; k < extra; k++) {
				if (!c || !c->receive(elem, *p_args[p_taken.most + k], seg_slots.data() + k * w)) {
					r_error = { GDEXTENSION_CALL_ERROR_INVALID_ARGUMENT, int32_t(p_taken.most + k), int32_t(c ? c->type : Variant::NIL) };
					if (elem.drop) {
						while (k-- > 0) {
							elem.drop(elem, seg_slots.data() + k * w);
						}
					}
					release_given();
					return false;
				}
			}
			seg_slot = Slot(uintptr_t(new exec::Seg{ &elem, extra, std::move(seg_slots) }));
		}
	}
	return true;
}

// An error as another one tells of it: `SlotEmpty at res://ids.pet:4: its message`.
std::string error_text(Slot p_fault, const exec::Raised &p_at) {
	std::string text = name_of(p_fault);
	if (const exec::Place *place = p_at.place) {
		const std::string &path = place->image->path();
		text += " at " + (place->line && !path.empty() ? path + ":" + std::to_string(place->line) : place->text);
	}
	return p_at.message.empty() ? text : text + ": " + p_at.message;
}

} // namespace

exec::Outcome Runtime::run_initializer(exec::Thread &p_thread, exec::EntryRef p_entry, Ctx::Evaluation p_evaluation, Slot *r_field) {
	const std::shared_ptr<const exec::Image> keep = p_entry.image->hold();
	// A list runs a non-final constant expression. It owns no tasks and must not resume other ones.
	const bool listing = p_evaluation == Ctx::Evaluation::METHOD_LIST;
	if (!listing) {
		drain();
	}
	Ctx ctx = Ctx::sync(next_scope++);
	ctx.evaluation = p_evaluation;
	const exec::TypeRecord &layout = *p_entry.info().params.front();
	std::vector<Slot> args(layout.width + (r_field ? 1 : 0)); // Field defaults take inConst = false.
	ctx.write(layout, args.data());
	exec::Outcome out;
	{
		const Entered in(ctx);
		out = exec::run_sync(p_thread, *p_entry.image, p_entry.entry, args.data(), p_thread.asking());
	}
	if (listing) {
		return out;
	}
	finish(ctx, p_entry, out);
	if (!r_field) {
		release_result(p_entry.info().outputs, out);
	} else if (out.status == exec::Outcome::DONE && out.exit == k::ExitKind::OK) {
		std::copy(out.values.begin(), out.values.end(), r_field);
	}
	return out;
}

Slot library::field_default(exec::Thread &p_thread, exec::EntryRef p_entry, Slot *r_value) {
	if (p_thread.depth >= MAX_DEPTH) {
		const exec::Place *place = p_thread.asking();
		exec::Raised at{ place ? place->image->hold() : nullptr, place, {} };
		const Slot fault = Runtime::fault("CallDepth");
		p_entry.image->group->domain->on_fault(p_entry, fault, at);
		return p_thread.raise(fault, std::move(at));
	}
	exec::Outcome out = Runtime::get().run_initializer(p_thread, p_entry, Ctx::Evaluation::NORMAL, r_value);
	if (out.status != exec::Outcome::DONE || out.exit == k::ExitKind::STOP) {
		return Runtime::fault("CallFailed");
	}
	return out.exit == k::ExitKind::FAULT ? p_thread.raise(out.values[0], std::move(out.at)) : 0;
}

Slot Runtime::run_static(exec::Thread &p_thread, exec::EntryRef p_entry, std::string &r_why) {
	exec::Outcome out = run_initializer(p_thread, p_entry, Ctx::Evaluation::NORMAL);
	if (out.status == exec::Outcome::STUCK) {
		report_stuck(p_entry.info().name);
		r_why = "StaticFailed";
		return fault("StaticFailed");
	}
	if (out.exit != k::ExitKind::FAULT) {
		return 0;
	}
	r_why = error_text(out.values[0], out.at);
	// The error is said to be where it arose, which the run that ended has told. The one that
	// goes on numbers it for itself.
	return p_thread.raise(out.values[0], std::move(out.at));
}

Variant Runtime::call(exec::EntryRef p_entry, const PetInstance *p_self, const Variant **p_args, int p_count, GDExtensionCallError &r_error, std::optional<Failure> &r_failure, const Property *p_leaf) {
	const auto fails = [&](const char *p_kind) {
		if (p_leaf) {
			refuse(p_kind, p_leaf->declaration(), p_entry.info().name);
		} else {
			report(p_kind, p_entry.info().name);
		}
		r_failure = Failure{ fault(p_kind), {} };
		r_failure->at.reported = true;
	};
	// The engine reads all three, whatever the first says
	// (core/object/script_language_extension.h:949-958; 6b1d992).
	r_error = { GDEXTENSION_CALL_OK, 0, 0 };
	// The run may end the binding it runs on, set_script deleting the script
	// instance and with it the last reference to the script that holds the
	// image (core/object/object.cpp:1060-1062,
	// core/object/script_language_extension.h:1038-1039; 6b1d992).
	const exec::Image &image = *p_entry.image;
	const std::shared_ptr<const exec::Image> keep = image.hold();
	const exec::EntryInfo &info = p_entry.info();
	// The instance can go before the entry runs: to receive an array of a script's objects
	// can load that script (library::class_tag). The entry then finds the binding ended.
	std::optional<exec::BindingRef> self;
	if (p_self) {
		self = exec::BindingRef{ p_self->id, p_self->binding };
	}
	exec::Thread &thread = exec::this_thread();
	const Lending lending(thread, self ? self->object_id : 0);
	const auto preloads = retain_running(image); // Letting go of them can run code, still within the lending.
	drain();
	if (self && !PetInstance::live(self->binding)) {
		fails("BindingTerminated");
		return Variant();
	}
	const Ctx ctx = Ctx::sync(next_scope++);
	std::vector<Slot> slots;
	bool is_dying = false;
	const bool replacing = p_leaf && p_count;
	std::vector<Slot> value;
	if (replacing && !to_slots(p_leaf->type(), *p_args[0], value)) {
		r_error.error = GDEXTENSION_CALL_ERROR_INVALID_ARGUMENT;
		return Variant();
	}
	if (!arguments(taken(replacing ? p_leaf->get : p_entry, p_self != nullptr), self, ctx, p_args, replacing ? 0 : p_count, slots, is_dying, r_error)) {
		return Variant();
	}
	std::optional<library::Dying> dying;
	if (is_dying) {
		dying.emplace(self->object_id);
	}
	exec::Outcome out;
	{
		const Entered in(ctx);
		if (replacing) {
			auto instance = PetInstance::bound(self->binding);
			if (!instance) {
				library::Owned::release(p_leaf->type(), value.data());
				fails("BindingTerminated");
				return Variant();
			}
			out = p_leaf->write(thread, *instance, slots, value);
			if (out.exit == k::ExitKind::FAULT && !out.at.reported) {
				if (!out.at.place) {
					out.at.place = p_leaf->declaration();
					out.at.image = keep;
				}
				on_fault(info, out.values[0], out.at);
			}
		} else {
			out = exec::run_sync(thread, image, p_entry.entry, slots.data());
		}
	}
	finish(ctx, p_entry, out);
	if (out.status == exec::Outcome::STUCK) {
		report_stuck(info.name);
	}
	if (out.exit == k::ExitKind::FAULT) {
		r_failure = Failure{ out.values[0], std::move(out.at) };
	} else if (out.status != exec::Outcome::DONE || out.exit != k::ExitKind::OK) {
		r_failure = Failure{ fault("CallFailed"), {} };
	}
	if (r_failure || info.outputs.empty()) {
		return Variant();
	}
	const exec::TypeRecord &given = *info.outputs[0];
	Variant result;
	if (!(p_leaf ? p_leaf->give(out.values.data(), result) : to_variant(given, out.values.data(), result))) {
		fails(gone(p_leaf ? p_leaf->type() : given));
	}
	if (given.drop) {
		given.drop(given, out.values.data());
	}
	return result;
}

void Runtime::deliver(Slot p_function, const exec::TypeRecord &p_signature, std::variant<Callback, Emission> p_input, bool p_async) {
	const Callback *host = std::get_if<Callback>(&p_input);
	const exec::BindingRef *receiver = exec::receiver_of(p_function);
	const auto live = [receiver] { return !receiver || PetInstance::live(*receiver); };
	if (!live() || (p_async && !receiver)) {
		if (host && host->result) {
			host->error.error = GDEXTENSION_CALL_ERROR_INSTANCE_IS_NULL;
		}
		return;
	}
	const exec::EntryRef entry = exec::function_of(p_function).target;
	const auto keep = entry.image->hold();
	const exec::EntryInfo &info = entry.info();
	exec::Thread &thread = exec::this_thread();
	const Lending lending(thread, host && receiver ? receiver->object_id : 0);
	// A closure without a receiver can still call a method that takes the last script away.
	const auto preloads = retain_running(*entry.image);
	drain();
	Ctx ctx = Ctx::sync(next_scope++);
	if (p_async) {
		ctx.delivery_root = receiver->binding;
	}
	Taken inputs = taken(p_signature);
	inputs.entry = &info;
	std::vector<Slot> slots;
	if (host) {
		bool dying = false;
		if (!arguments(inputs, std::nullopt, ctx, host->args, host->count, slots, dying, host->error)) {
			if (!host->result) {
				host->error = { GDEXTENSION_CALL_OK, 0, 0 };
				report("CallArgs", info.name);
			}
			return;
		}
	} else {
		const auto &layout = *info.params.front();
		const auto &[payload, sender_id] = std::get<Emission>(p_input);
		const uint64_t source = sender_id;
		const auto params = signal_parameters(payload.type);
		const size_t n = params.size(), total = n + size_t(source != 0);
		if (const auto *all = inputs.together) {
			const bool with_seg = inputs.rest != nullptr && total >= inputs.most;
			const exec::Case &arm = with_seg ? all->cases.back() : all->cases[total - inputs.least];
			slots.resize(layout.width + all->width);
			ctx.write(layout, slots.data());
			Slot *args = slots.data() + layout.width;
			all->mark(arm, args);
			std::vector<const Slot *> src(n);
			const Slot *at = payload.at;
			for (size_t i = 0; i < n; i++) {
				src[i] = at;
				at += params[i]->width;
			}
			const auto copy_item = [&](size_t i, Slot *dst) -> bool {
				if (i < n) {
					return library::copy_value(*params[i], src[i], dst);
				}
				if (!library::hold_object(source)) {
					return false;
				}
				library::give(dst, library::ObjectRef{ source, 0 });
				return true;
			};
			const size_t fixed = std::min(total, inputs.most);
			for (size_t i = 0; i < fixed; i++) {
				if (!copy_item(i, args + arm.parts[i].offset)) {
					while (i-- > 0) {
						library::Owned::release(*arm.parts[i].type, args + arm.parts[i].offset);
					}
					report("HoldRefused", info.name);
					return;
				}
			}
			if (with_seg) {
				const size_t extra = total - inputs.most;
				Slot &seg_slot = args[arm.parts.back().offset];
				if (extra == 0) {
					seg_slot = 0;
				} else {
					const exec::TypeRecord &elem = *inputs.rest;
					const uint32_t w = elem.width;
					std::vector<Slot> seg_slots(extra * w);
					for (size_t k = 0; k < extra; k++) {
						if (!copy_item(inputs.most + k, seg_slots.data() + k * w)) {
							while (k-- > 0) {
								library::Owned::release(elem, seg_slots.data() + k * w);
							}
							for (size_t i = fixed; i-- > 0;) {
								library::Owned::release(*arm.parts[i].type, args + arm.parts[i].offset);
							}
							report("HoldRefused", info.name);
							return;
						}
					}
					seg_slot = Slot(uintptr_t(new exec::Seg{ &elem, extra, std::move(seg_slots) }));
				}
			}
		} else {
			const auto *sender = source ? &inputs.type(n) : nullptr;
			const size_t width = payload.type.width + (sender ? sender->width : 0);
			slots.resize(layout.width + width);
			ctx.write(layout, slots.data());
			Slot *args = slots.data() + layout.width;
			if (!library::copy_value(payload.type, payload.at, args)) {
				report("HoldRefused", info.name);
				return;
			}
			if (sender) {
				if (!library::hold_object(source)) {
					library::Owned::release(payload.type, args);
					report("HoldRefused", info.name);
					return;
				}
				library::give(args + payload.type.width, library::ObjectRef{ source, 0 });
			}
		}
	}
	const bool valid = live();
	if (!valid || (info.counts && thread.depth >= MAX_DEPTH)) {
		if (valid) {
			report("CallDepth", info.name);
		} else if (host && host->result) {
			host->error.error = GDEXTENSION_CALL_ERROR_INSTANCE_IS_NULL;
		}
		size_t at = slots.size();
		for (size_t i = p_signature.args.size() - 1; i-- > 0;) {
			const auto &type = *p_signature.args[i];
			at -= type.width;
			library::Owned::release(type, slots.data() + at);
		}
		return;
	}
	const Constructions objects;
	exec::Outcome out;
	{
		const Entered in(ctx);
		out = exec::run_function(thread, p_function, slots.data(), &p_signature);
	}
	if (out.status == exec::Outcome::STUCK) {
		report_stuck(info.name);
	}
	finish(ctx, entry, out);
	bool failed = out.status != exec::Outcome::DONE || out.exit != k::ExitKind::OK;
	if (!failed && !info.outputs.empty()) {
		const auto &result = *p_signature.args.back();
		if (host && host->result && !to_variant(result, out.values.data(), *host->result)) {
			failed = true;
			report(gone(result), info.name);
		}
		library::Owned::release(*info.outputs[0], out.values.data());
	}
	objects.finish(failed);
}

// Values ---------------------------------------------------------------------------

bool Runtime::to_variant(const exec::TypeRecord &p_type, const Slot *p_slots, Variant &r_value) {
	const Crossing *c = find_crossing(p_type);
	if (!c) {
		r_value = Variant();
		return true;
	}
	if (!c->give(p_type, p_slots, r_value)) {
		return false;
	}
	library::clean_handed(r_value);
	return true;
}

const char *Runtime::gone(const exec::TypeRecord &p_type) {
	const exec::TypeRecord *inner = library::maybe_object(p_type);
	return (inner ? inner : &p_type)->kind == ValueKind::BINDING ? "BindingTerminated" : "ObjectFreed";
}

bool Runtime::to_slots(const exec::TypeRecord &p_type, const Variant &p_value, std::vector<Slot> &r_out) {
	const Crossing *c = find_crossing(p_type);
	if (!c) {
		return false;
	}
	const size_t at = r_out.size();
	r_out.resize(at + p_type.width);
	return c->receive(p_type, p_value, r_out.data() + at);
}

Slot Runtime::fault(const char *p_kind) {
	return fault_of(uint64_t(ops::find_fault(p_kind) - ops::FAULTS));
}

void Runtime::report(Slot p_fault, exec::Raised &r_at, const std::string &p_entry) {
	if (std::exchange(r_at.reported, true)) {
		return;
	}
	say(p_fault, r_at.place, " (" + p_entry + ")", r_at.message.empty() ? "" : ": " + r_at.message);
}

void Runtime::report(const char *p_kind, const std::string &p_where) {
	say(fault(p_kind), nullptr, " (" + p_where + ")", "");
}

void Runtime::refuse(const char *p_kind, const exec::Place *p_place, const std::string &p_what) {
	say(fault(p_kind), p_place, "", " (" + p_what + ")");
}

// `p_entry` is in last_report alone: the engine shows the function of the place.
void Runtime::say(Slot p_fault, const exec::Place *p_place, const std::string &p_entry, const std::string &p_what) {
	const std::string text = "ProgramError: " + std::string(name_of(p_fault));
	const std::string report = text + (p_place ? " at " + p_place->text : "") + p_entry + p_what;
	PetExecTest::record_report(report);
	if (!p_place || !p_place->located()) {
		UtilityFunctions::push_error(godot_string(report));
		return;
	}
	// As GDScript's errors: the engine shows the file and the line, and the
	// editor goes there.
	const std::string what = text + p_what;
	gdextension_interface::print_script_error(what.c_str(), p_place->function().c_str(), p_place->image->path().c_str(), int32_t(p_place->line), true);
}

void Runtime::report_stuck(const std::string &p_entry) {
	const std::string report = "the run of " + p_entry + " did what admission rules out (a stop without a stop arm, or a park in sync(i)) and is dropped";
	PetExecTest::record_report(report);
	UtilityFunctions::push_error(godot_string(report));
}

} // namespace petrichor
