#include "adapter/statics.h"

#include "adapter/classes.h"
#include "adapter/runtime.h"

#include <algorithm>
#include <atomic>
#include <condition_variable>
#include <deque>
#include <map>
#include <memory>
#include <mutex>
#include <thread>
#include <vector>

namespace petrichor {

namespace {

using exec::Slot;
using exec::TypeRecord;

bool starts_with(const std::string &p_text, const std::string &p_prefix) {
	return p_text.compare(0, p_prefix.size(), p_prefix) == 0;
}

// A variable: its slots, then whether it is Full.
struct Cell {
	const TypeRecord *type;
	std::vector<Slot> slots;
};

enum class State : uint8_t {
	COLD,
	RUNNING,
	READY,
	FAILED,
};

struct Class {
	const exec::Image *image;
	Class *base = nullptr; // The script's class that it extends.
	int32_t entry = -1; // C.class.static, which sets its variables, or none.
	std::atomic<State> state{ State::COLD };
	std::thread::id runner; // Who sets it up, while it is RUNNING.
};

// Over the states of all classes, and who waits for which: a wait can close a
// circle through the classes of several programs.
std::mutex state_mutex;
std::condition_variable changed;
std::map<std::thread::id, const Class *> waiting;

// The classes of one program, for as long as its image.
class Statics {
	static std::mutex &all_mutex() {
		static std::mutex mutex;
		return mutex;
	}
	static std::map<const exec::Image *, std::weak_ptr<Statics>> &all() {
		static std::map<const exec::Image *, std::weak_ptr<Statics>> statics;
		return statics;
	}

	const exec::Image &image;
	std::map<std::string, Class> classes;
	std::deque<Cell> cells;

public:
	explicit Statics(const exec::Image &p_image) :
			image(p_image) {}
	~Statics() {
		for (auto cell = cells.rbegin(); cell != cells.rend(); ++cell) {
			if (cell->slots.back() && cell->type->drop) {
				cell->type->drop(*cell->type, cell->slots.data());
			}
		}
		std::lock_guard<std::mutex> lock(all_mutex());
		all().erase(&image);
	}
	Statics(const Statics &) = delete;
	Statics &operator=(const Statics &) = delete;

	static std::shared_ptr<Statics> of(const exec::Image &p_image) {
		std::lock_guard<std::mutex> lock(all_mutex());
		std::shared_ptr<Statics> found = all()[&p_image].lock();
		if (!found) {
			found = std::make_shared<Statics>(p_image);
			all()[&p_image] = found;
			p_image.keep(found);
		}
		return found;
	}

	// The class whose code the program has, or null with why.
	Class *find(const std::string &p_name, std::string &r_error) {
		if (const auto found = classes.find(p_name); found != classes.end()) {
			return &found->second;
		}
		const ProgramClasses *known = ProgramClasses::of(image, r_error);
		const ScriptClass *cls = known ? known->find(p_name) : nullptr;
		if (!cls) {
			r_error = known ? "the static side of " + p_name + ", a class of another file, is not implemented yet" : r_error;
			return nullptr;
		}
		Class *base = cls->base ? find(cls->base->name, r_error) : nullptr;
		if (cls->base && !base) {
			return nullptr;
		}
		Class &made = classes[p_name];
		made.image = &image;
		made.base = base;
		made.entry = image.find_entry(p_name + ".class.static");
		return &made;
	}

	Cell &cell(const TypeRecord &p_type) {
		return cells.emplace_back(Cell{ &p_type, std::vector<Slot>(p_type.width + 1) });
	}
};

void load(exec::Thread &, void *p_cell, const Slot *, Slot *r_out) {
	const Cell &cell = *static_cast<const Cell *>(p_cell);
	std::copy(cell.slots.begin(), cell.slots.end(), r_out);
}

void swap(exec::Thread &, void *p_cell, const Slot *, const Slot *p_new, Slot *r_out) {
	Cell &cell = *static_cast<Cell *>(p_cell);
	std::copy(cell.slots.begin(), cell.slots.end(), r_out);
	std::fill(cell.slots.begin(), cell.slots.end(), Slot(0));
	if (p_new) {
		std::copy_n(p_new, cell.type->width, cell.slots.begin());
		cell.slots.back() = 1;
	}
}

// Sets the class up unless that has been done, or is being done by this
// thread. 0, or the Fault.
Slot ensure(exec::Thread &p_thread, Class &r_class) {
	if (r_class.state.load(std::memory_order_acquire) == State::READY) {
		return 0;
	}
	const std::thread::id me = std::this_thread::get_id();
	{
		std::unique_lock<std::mutex> lock(state_mutex);
		while (r_class.state == State::RUNNING) {
			if (r_class.runner == me) {
				return 0; // It goes on with what is there so far (§5.2.2 第 2 点).
			}
			// Whether the thread that sets it up waits, over others, for this one.
			for (const Class *next = &r_class; next;) {
				if (next->runner == me) {
					return Runtime::fault("StaticFailed");
				}
				const auto on = waiting.find(next->runner);
				next = on == waiting.end() ? nullptr : on->second;
			}
			waiting[me] = &r_class;
			changed.wait(lock);
			waiting.erase(me);
		}
		if (r_class.state != State::COLD) {
			return r_class.state == State::READY ? 0 : Runtime::fault("StaticFailed");
		}
		r_class.runner = me;
		r_class.state = State::RUNNING;
	}
	// An error of the base's is this class's too.
	Slot failed = r_class.base ? ensure(p_thread, *r_class.base) : 0;
	if (!failed && r_class.entry >= 0) {
		failed = Runtime::get().run_static(p_thread, *r_class.image, uint32_t(r_class.entry));
	}
	// Not looked at yet: whether each variable that needs a value has one by now
	// (§5.2.2 第 1 点). That waits for the description of the class (BACKLOG.md).
	{
		std::lock_guard<std::mutex> lock(state_mutex);
		r_class.state.store(failed ? State::FAILED : State::READY, std::memory_order_release);
	}
	changed.notify_all();
	return failed;
}

uint32_t ensure_class(exec::Thread &p_thread, void *p_class, const Slot *, Slot *r_payload) {
	const Slot failed = ensure(p_thread, *static_cast<Class *>(p_class));
	if (failed) {
		r_payload[0] = failed;
	}
	return failed ? 1 : 0;
}

} // namespace

bool is_static_row(const std::string &p_name) {
	return p_name == "rt.ensure_class" || starts_with(p_name, "static.script.");
}

bool bind_static(const exec::Image &p_image, uint32_t p_storage, exec::StorageFns &r_fns, std::string &r_error) {
	const k::Storage &st = p_image.program().storages[p_storage];
	const std::string name = p_image.str(st.name), type = p_image.type_text(st.content);
	const std::string line = p_image.storage_text(p_storage);
	const TypeRecord &content = p_image.record(st.content);
	if (line != "storage " + name + "(): " + type + " shared empty SlotEmpty" && line != "storage " + name + "(): " + type + " ro shared empty SlotEmpty") {
		r_error = "the run time's line is storage " + name + "(): " + type + " shared empty SlotEmpty";
		return false;
	}
	const std::shared_ptr<Statics> statics = Statics::of(p_image);
	const std::string cls = name.substr(std::string("static.").size(), name.rfind('.') - std::string("static.").size());
	if (content.width == exec::NO_FORM || !statics->find(cls, r_error)) {
		r_error = r_error.empty() ? "no form for " + type : r_error;
		return false;
	}
	r_fns = { load, load, swap, &statics->cell(content) };
	return true;
}

bool bind_ensure_class(const exec::Image &p_image, uint32_t p_request, const exec::Host::Types &p_types, exec::RequestFn &r_fn, std::string &r_error) {
	const std::string cls = p_types.size() == 1 ? p_types[0]->text : "";
	const std::string expected = "request rt.ensure_class[" + cls + "](Ctx, Type[" + cls + "]) yields { ready() failed(Fault) fault }";
	if (p_image.request_text(p_request) != expected) {
		r_error = "the run time's line is " + expected;
		return false;
	}
	Class *found = Statics::of(p_image)->find(cls, r_error);
	r_fn = { ensure_class, found };
	return found;
}

} // namespace petrichor
