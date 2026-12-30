#include "adapter/statics.h"

#include "adapter/load.h"
#include "adapter/runtime.h"
#include "exec/domain.h"
#include "library/value.h"

#include <algorithm>
#include <atomic>
#include <condition_variable>
#include <iterator>
#include <map>
#include <memory>
#include <mutex>
#include <thread>
#include <vector>

namespace petrichor {

namespace {

using exec::Slot;
using exec::TypeRecord;

const std::string STATIC_PREFIX = "static.";
const std::string STATIC = STATIC_PREFIX + "script.";
const std::string KNOWN = "constant.known.";
const std::string PUBLISH = "constant.publish.";

bool starts_with(const std::string &p_text, const std::string &p_prefix) {
	return p_text.compare(0, p_prefix.size(), p_prefix) == 0;
}

struct Cell {
	exec::CellLayout layout;
	std::vector<Slot> slots;
	std::optional<Runtime::Failure> failure;
	std::weak_ptr<const exec::Image> origin;
	bool cleared = false; // By clear_statics: no reader makes the constant again.

	explicit Cell(const TypeRecord *p_state) :
			layout{ p_state }, slots(p_state->width) {
		layout.store(slots.data(), nullptr);
	}

	void empty() { layout.release(slots.data()); }
};

enum class State : uint8_t {
	COLD,
	RUNNING,
	READY,
	FAILED,
};

// A class as it is set up.
struct Side {
	const exec::Class *cls = nullptr;
	std::vector<Cell *> cells; // Its own variables, in the order of the program.
	Side *base = nullptr; // Of the script's class that it extends.
	exec::EntryRef entry; // C.class.static, which sets its variables, or nowhere.
	std::atomic<State> state{ State::COLD };
	std::thread::id runner; // Who sets it up, while it is RUNNING.
	std::string why; // The error that it FAILED by. A text, as that can be of a program that is gone since.
	uint64_t turn = 0; // Its key in `set_up`, from 1 on.

	Side() = default;
	~Side();
	Side(const Side &) = delete;
	Side &operator=(const Side &) = delete;
};

// Over the states of all classes, and who waits for which: a wait can close a
// circle through the classes of several programs.
std::mutex state_mutex;
std::condition_variable changed;
std::map<std::thread::id, const Side *> waiting;
// The classes that are READY or FAILED, in the order in which they got so, without those
// that clear_statics has been through.
std::map<uint64_t, Side *> set_up;
uint64_t turns = 0;

Side::~Side() {
	std::lock_guard<std::mutex> lock(state_mutex);
	set_up.erase(turn);
}

// The static side of one program's own classes, which every program that takes from it shares.
// It is there for as long as the image, which those that take from it keep.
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
	std::map<const exec::Class *, Side> sides;
	std::vector<std::pair<std::string, Cell>> cells; // In the order of the program, whoever asks first.

public:
	explicit Statics(const exec::Image &p_image) :
			image(p_image) {
		for (const k::Storage &st : image.program().storages) {
			const std::string &name = image.str(st.name);
			const TypeRecord *state = image.form(st.content).stored;
			if (starts_with(name, STATIC) && &image.owner(name) == &image && state) {
				cells.emplace_back(name, Cell(state));
			}
		}
	}
	~Statics() {
		for (auto at = cells.rbegin(); at != cells.rend(); ++at) {
			at->second.empty();
		}
		std::lock_guard<std::mutex> lock(all_mutex());
		all().erase(&image);
	}
	Statics(const Statics &) = delete;
	Statics &operator=(const Statics &) = delete;

	// Only while programs are linked, which one thread does at a time in each domain.
	static Statics &of(const exec::Image &p_image) {
		std::lock_guard<std::mutex> lock(all_mutex());
		std::shared_ptr<Statics> found = all()[&p_image].lock();
		if (!found) {
			found = std::make_shared<Statics>(p_image);
			all()[&p_image] = found;
			p_image.keep(found);
		}
		return *found;
	}

	// The side of a class, whose program can be another. Null with why.
	static Side *side(const exec::Class &p_class, std::string &r_error) {
		Statics &statics = of(*p_class.image);
		if (const auto found = statics.sides.find(&p_class); found != statics.sides.end()) {
			return &found->second;
		}
		Side *base = p_class.base ? side(*p_class.base, r_error) : nullptr;
		if (p_class.base && !base) {
			return nullptr;
		}
		const std::string name = p_class.name + ".class.static";
		const exec::EntryRef entry = p_class.image->find(name);
		if (entry && (entry.info().params.size() != 1 || !entry.info().params[0]->is_context())) {
			r_error = name + " takes a Ctx alone";
			return nullptr;
		}
		Side &made = statics.sides[&p_class];
		made.cls = &p_class;
		made.base = base;
		made.entry = entry;
		const std::string prefix = STATIC_PREFIX + p_class.name + ".";
		for (auto &[variable, cell] : statics.cells) {
			// Behind a further dot it is one of a class inside of this one.
			if (starts_with(variable, prefix) && variable.find('.', prefix.size()) == std::string::npos) {
				made.cells.push_back(&cell);
			}
		}
		return &made;
	}

	Cell *cell(const std::string &p_name) {
		const auto found = std::find_if(cells.begin(), cells.end(), [&](const auto &p_cell) { return p_cell.first == p_name; });
		return found == cells.end() ? nullptr : &found->second;
	}
};

bool load(exec::Thread &, void *p_cell, const Slot *, Slot *r_out) {
	const Cell &cell = *static_cast<const Cell *>(p_cell);
	return cell.layout.read(cell.slots.data(), r_out);
}

bool swap(exec::Thread &, void *p_cell, const Slot *, const Slot *p_new, Slot *r_out) {
	Cell &cell = *static_cast<Cell *>(p_cell);
	return cell.layout.swap(cell.slots.data(), p_new, r_out);
}

// Several threads can make a constant at once. The first to publish it wins, and
// the cell stays as it is from then on, so reading it needs no lock.
std::mutex constant_mutex;

uint32_t constant_known(exec::Thread &p_thread, void *p_cell, const Slot *, Slot *r_payload) {
	const Cell &cell = *static_cast<const Cell *>(p_cell);
	std::lock_guard<std::mutex> lock(constant_mutex);
	if (cell.failure) {
		exec::Raised at = cell.failure->at;
		at.image = cell.origin.lock();
		r_payload[0] = p_thread.raise(cell.failure->fault, std::move(at));
		return 1;
	}
	r_payload[0] = cell.cleared || cell.layout.present(cell.slots.data());
	return 0;
}

uint32_t constant_publish(exec::Thread &, void *p_cell, const Slot *p_args, Slot *) {
	Cell &cell = *static_cast<Cell *>(p_cell);
	{
		std::lock_guard<std::mutex> lock(constant_mutex);
		if (!cell.failure && !cell.layout.present(cell.slots.data())) {
			cell.layout.store(cell.slots.data(), p_args);
			return 0;
		}
	}
	const library::Owned spare(cell.layout.content(), p_args);
	return 0;
}

// Sets the class up unless that has been done, or is being done by this
// thread. 0, or the Fault, and then in `r_why` the error that the class failed by.
Slot ensure(exec::Thread &p_thread, Side &r_class, std::string &r_why) {
	if (r_class.state.load(std::memory_order_acquire) == State::READY) {
		return 0;
	}
	// Static access needs no instance. Load the declaring script before running even
	// its initializers or the first default argument (§5.2.1, §6.6.3).
	if (!prepare_entries(*r_class.cls->image, r_why)) {
		return p_thread.raise(Runtime::fault("StaticFailed"), { nullptr, nullptr, r_why });
	}
	const std::thread::id me = std::this_thread::get_id();
	{
		std::unique_lock<std::mutex> lock(state_mutex);
		while (r_class.state == State::RUNNING) {
			if (r_class.runner == me) {
				return 0; // It goes on with what is there so far (§5.2.2 第 2 点).
			}
			// Whether the thread that sets it up waits, over others, for this one.
			for (const Side *next = &r_class; next;) {
				if (next->runner == me) {
					r_why = "StaticFailed";
					return Runtime::fault("StaticFailed");
				}
				const auto on = waiting.find(next->runner);
				next = on == waiting.end() ? nullptr : on->second;
			}
			waiting[me] = &r_class;
			changed.wait(lock);
			waiting.erase(me);
		}
		if (r_class.state == State::READY) {
			return 0;
		}
		if (r_class.state == State::FAILED) {
			// Another error, which tells of the first (§5.2.2 第 1 点). Its place is where the
			// class is needed now, which the executor knows.
			r_why = r_class.why;
			return p_thread.raise(Runtime::fault("StaticFailed"), { nullptr, nullptr, "the class failed to set up before, by " + r_why });
		}
		r_class.runner = me;
		r_class.state = State::RUNNING;
	}
	// An error of the base's is this class's too.
	Slot failed = r_class.base ? ensure(p_thread, *r_class.base, r_why) : 0;
	// The entry itself ends with an error where a variable that needs a value has none
	// (lean/Front/Build/Emit/Class.lean).
	if (!failed && r_class.entry) {
		failed = Runtime::get().run_static(p_thread, r_class.entry, r_why);
	}
	{
		std::lock_guard<std::mutex> lock(state_mutex);
		if (failed) {
			r_class.why = r_why;
		}
		r_class.turn = ++turns;
		set_up.emplace(r_class.turn, &r_class);
		r_class.state.store(failed ? State::FAILED : State::READY, std::memory_order_release);
	}
	changed.notify_all();
	return failed;
}

uint32_t ensure_class(exec::Thread &p_thread, void *p_class, const Slot *, Slot *r_payload) {
	// A method list cannot use a default that reaches a static trigger, even if the class is ready.
	if (current_ctx().evaluation == Ctx::Evaluation::METHOD_LIST) {
		r_payload[0] = Runtime::fault("StaticFailed");
		return 1;
	}
	std::string why;
	const Slot failed = ensure(p_thread, *static_cast<Side *>(p_class), why);
	if (failed) {
		r_payload[0] = failed;
	}
	return failed ? 1 : 0;
}

} // namespace

bool is_static_row(const std::string &p_name) {
	return p_name == "rt.ensure_class" || starts_with(p_name, STATIC) || starts_with(p_name, KNOWN) || starts_with(p_name, PUBLISH);
}

bool bind_static(const exec::Image &p_image, uint32_t p_storage, exec::StorageFns &r_fns, std::string &r_error) {
	const k::Storage &st = p_image.program().storages[p_storage];
	const std::string name = p_image.str(st.name), type = p_image.type_text(st.content);
	const std::string line = p_image.storage_text(p_storage);
	if (line != "storage " + name + "(): " + type + " shared empty SlotEmpty" && line != "storage " + name + "(): " + type + " ro shared empty SlotEmpty") {
		r_error = "the run time's line is storage " + name + "(): " + type + " shared empty SlotEmpty";
		return false;
	}
	Cell *cell = Statics::of(p_image.owner(name)).cell(name);
	if (!cell || &cell->layout.content() != &p_image.record(st.content)) {
		r_error = "no form for " + type;
		return false;
	}
	r_fns = { load, load, swap, cell };
	return true;
}

bool bind_ensure_class(const exec::Image &p_image, uint32_t p_request, const exec::Host::Types &p_types, exec::RequestFn &r_fn, std::string &r_error) {
	const std::string name = p_types.size() == 1 ? p_types[0]->text : "";
	const std::string expected = "request rt.ensure_class[" + name + "](Ctx, Type[" + name + "]) yields { ready() failed(Fault) fault }";
	if (p_image.request_text(p_request) != expected) {
		r_error = "the run time's line is " + expected;
		return false;
	}
	const exec::Class *cls = p_image.find_class(name);
	if (!cls) {
		r_error = "the program declares no class " + name;
		return false;
	}
	Side *side = Statics::side(*cls, r_error);
	r_fn = { ensure_class, side };
	return side;
}

bool bind_constant(const exec::Image &p_image, uint32_t p_request, exec::RequestFn &r_fn, std::string &r_error) {
	const k::Request &r = p_image.program().requests[p_request];
	const std::string name = p_image.str(r.name);
	const bool publishes = starts_with(name, PUBLISH);
	const std::string variable = name.substr((publishes ? PUBLISH : KNOWN).size());
	Cell *cell = Statics::of(p_image.owner(variable)).cell(variable);
	if (!cell) {
		r_error = "the program has no " + variable;
		return false;
	}
	const TypeRecord &type = cell->layout.content();
	const std::string take = type.holds ? " take [0]" : "";
	const std::string expected = "request " + name + (publishes ? "(" + type.text + ")" + take + " { done() }" : "() { done(bool) failed(Fault) fault }");
	if (p_image.request_text(p_request) != expected || (publishes && &p_image.record(r.params[0]) != &type)) {
		r_error = "the run time's line is " + expected;
		return false;
	}
	r_fn = { publishes ? constant_publish : constant_known, cell };
	return true;
}

// Each stored constant has a C.var.K entry. A dependency can already
// have published its value. Keep a fault at its own site for every read.
bool prepare_constants(const exec::Image &p_image, std::string &r_error) {
	for (uint32_t i = 0; i < p_image.asks.size(); ++i) {
		const auto &ask = p_image.asks[i];
		if (ask.call != constant_publish) {
			continue;
		}
		const std::string &name = p_image.str(p_image.program().requests[i].name);
		std::string variable = name.substr(PUBLISH.size() + STATIC_PREFIX.size());
		variable.insert(variable.rfind('.') + 1, "var.");
		const auto entry = p_image.find(variable);
		if (!entry) {
			continue; // Preloaded resource containers are made at the use (§6.6.3).
		}
		auto &cell = *static_cast<Cell *>(ask.context);
		const auto &info = entry.info();
		if (info.params.size() != 1 || !info.params[0]->is_context() || info.outputs.size() != 1 ||
				info.outputs[0] != &cell.layout.content() || entry.image != &p_image) {
			r_error = "invalid constant initializer " + variable;
			return false;
		}
		{
			std::lock_guard<std::mutex> lock(constant_mutex);
			if (cell.failure || cell.cleared || cell.layout.present(cell.slots.data())) {
				continue;
			}
		}
		auto out = Runtime::get().run_initializer(exec::this_thread(), entry, Ctx::Evaluation::CONSTANT);
		if (out.status != exec::Outcome::DONE) {
			r_error = "could not evaluate " + variable;
			return false;
		}
		if (out.exit == k::ExitKind::FAULT) {
			std::lock_guard<std::mutex> lock(constant_mutex);
			if (!cell.failure && !cell.layout.present(cell.slots.data())) {
				cell.origin = out.at.image;
				out.at.image.reset();
				out.at.order = 0;
				cell.failure = Runtime::Failure{ out.values[0], std::move(out.at) };
			}
		}
	}
	return true;
}

void static_initializers(const exec::RequestFn &p_ask, std::vector<std::pair<const void *, exec::EntryRef>> &r_out) {
	if (p_ask.call != &ensure_class) {
		return;
	}
	for (const Side *side = static_cast<const Side *>(p_ask.context); side; side = side->base) {
		if (side->entry) {
			r_out.emplace_back(side, side->entry);
		}
	}
}

bool static_pending(const void *p_side) {
	return static_cast<const Side *>(p_side)->state.load(std::memory_order_acquire) == State::COLD;
}

void clear_statics(const exec::Domain &p_domain) {
	// Code that runs meanwhile can set up another class, which is the last one then. Each
	// has one turn, so this ends whatever that code puts into the variables.
	while (true) {
		std::shared_ptr<const exec::Image> keep; // What a variable has can be the last that needs the program.
		const Side *last = nullptr;
		{
			std::lock_guard<std::mutex> lock(state_mutex);
			const auto found = std::find_if(set_up.rbegin(), set_up.rend(), [&](const auto &p_entry) {
				return p_entry.second->cls->image->group->domain.get() == &p_domain;
			});
			if (found == set_up.rend()) {
				return;
			}
			last = found->second;
			keep = last->cls->image->hold();
			set_up.erase(std::next(found).base());
		}
		if (!keep.use_count()) {
			continue; // It is going already, and its variables with it.
		}
		for (auto cell = last->cells.rbegin(); cell != last->cells.rend(); ++cell) {
			// A number or the like holds nothing, and stays for the code that runs meanwhile.
			(*cell)->cleared = true;
			(*cell)->empty();
		}
	}
}

} // namespace petrichor
