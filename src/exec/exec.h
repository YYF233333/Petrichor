#pragma once

#include "exec/form.h"
#include "exec/kformat.gen.h"
#include "exec/value.h"

#include <cstddef>
#include <cstdint>
#include <deque>
#include <memory>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

// The executor of Core-K (spec §8.2.2): it loads an artifact into an image of
// executable code and runs its entries. It checks at load what the bytes must
// satisfy for it to run them without touching memory outside its frames, in
// time linear in their size, and nothing at run time that admission
// guarantees (principle A6.3). It knows nothing of Godot: the storage families
// (Σ③) and requests (Σ⑤) that a program uses are bound at load by a Host.
//
// Each script of a project has an image of its own. exec/domain.h links those
// that take from each other.

namespace petrichor::exec {

class Image;
class Thread;
struct Class;
struct EntryInfo;
struct Group;

// Where a call enters. The number of an entry says nothing without its image.
struct EntryRef {
	const Image *image = nullptr; // Null: nowhere.
	uint32_t entry = 0;

	explicit operator bool() const { return image; }
	bool operator==(const EntryRef &p_other) const { return image == p_other.image && entry == p_other.entry; }
	const EntryInfo &info() const;
};

// The place of a step in the source of a program. A Site of a run is the
// address of one, or 0.
struct Place {
	const Image *image;
	std::string text; // As print_loc writes it.
	// From 1 on; 0 where the program came without its table of lines
	// (exec/lines.h), or no source writes it.
	uint32_t line;
	// It is a declaration, for what no step of the source does: a first value goes to a member.
	// An error there is at the step that led to it, if one did (spec §4.1.3).
	bool declares = false;

	static const Place *from(Slot p_site) { return reinterpret_cast<const Place *>(uintptr_t(p_site)); }
	std::string function() const { return text.substr(0, text.rfind('#')); }
	bool located() const;
};

// What a Fault stands for beside its kind: where the error arose, and what the
// program says to it.
struct Raised {
	std::shared_ptr<const Image> image; // Keeps the place, also once the run is no longer in that code.
	const Place *place = nullptr;
	std::string message;
	uint64_t order = 0;
	bool reported = false;
};

// A successful read writes just the content. The return value says whether
// it was present. swap takes the old content out and stores p_new (or clears
// the cell for null). read is a check's load, omitted from the program trace.
// Only the executor knows how the resulting sum is laid out in the frame.
struct StorageFns {
	bool (*load)(Thread &p_thread, void *p_context, const Slot *p_locators, Slot *r_out);
	bool (*read)(Thread &p_thread, void *p_context, const Slot *p_locators, Slot *r_out);
	bool (*swap)(Thread &p_thread, void *p_context, const Slot *p_locators, const Slot *p_new, Slot *r_out);
	void *context;
};

// A request as a host gives it: it reads its arguments, writes the payload
// of its reply to `r_payload` and returns the reply's position in Σ⑤.
// NO_ANSWER leaves the run waiting, which only a test's host does.
struct FunctionSite;
struct RequestFn {
	uint32_t (*call)(Thread &p_thread, void *p_context, const Slot *p_args, Slot *r_payload);
	void *context;
};
constexpr uint32_t NO_ANSWER = 0xFFFFFFFF;

// A primitive that lean/Ops/Table.lean has not, as a host gives it: it reads
// its operands and writes its result where their slots are. The result
// overlaps no operand.
struct PrimFn {
	void (*call)(void *p_context, const void *const *p_args, void *r_result);
	void *context;
};

// The class whose instance the binding of a reference is, held, or null once the
// binding has ended.
using ClassOf = std::shared_ptr<const Class> (*)(const BindingRef &p_reference);

// Binds what a program declares to what runs it, once for each row that it
// uses. Each method reports why it cannot in `r_error`. `p_types` are the
// records of the row's type arguments: {Item} for array.at[Item]. What a row
// needs of them its function finds in the context, which stays as long as
// the image does. Binding a row runs no code of a program and loads no resource.
class Host {
public:
	using Types = std::vector<const TypeRecord *>;

	virtual ~Host() = default;
	// Whether the program's Σ is the one the host runs, before any row is
	// bound. A host that runs whatever Σ a program declares need not check.
	virtual bool check_sigma(const Image &, std::string &) { return true; }
	virtual bool bind_storage(const Image &p_image, uint32_t p_storage, const Types &p_types, StorageFns &r_fns, std::string &r_error) = 0;
	virtual bool bind_request(const Image &p_image, uint32_t p_request, const Types &p_types, RequestFn &r_fn, std::string &r_error) = 0;
	virtual bool needs_function_binding(const Image &) const { return false; }
	virtual void bind_function(const Image &, FunctionSite &) {}
	virtual bool bind_prim(const Image &p_image, uint32_t p_prim, const Types &p_types, PrimFn &r_fn, std::string &r_error);
	// The value in one slot of a String, StringName or NodePath that a program
	// spells out. Its uses borrow it from the image (spec §8.1), which keeps
	// `r_kept` as long as it lives. False: the host has no such values.
	virtual bool make_text(k::Lit::Kind p_kind, const std::string &p_text, std::shared_ptr<const void> &r_kept, Slot &r_value) { return false; }
	// The records of the types that its programs name (exec/type_record.h). By
	// default those that all hosts without `copy` and `drop` share.
	virtual TypeRecords &records();
	// By which a call through a slot finds what its receiver has in it. A host
	// without one has no objects whose methods are overridden.
	virtual ClassOf class_of() const;
	// The Fault of a call whose receiver's binding ends after the check. 0: the run is STUCK.
	virtual Slot binding_ended() const { return 0; }

	// Before the fault arm runs, even when another entry already reported the error (§8.2.2 Σ⑤).
	virtual void on_fault(const EntryInfo &p_entry, Slot p_fault, Raised &r_at) {}
};

// The low half of a Fault is the number that Thread::raise gave it. A request
// whose host does not know the place leaves this there, or raises it with a
// message alone. The executor then puts the error at the place of the request,
// or where no source writes that, at the nearest call on the way out that has
// one.
constexpr uint32_t NO_SITE = 0xFFFFFFFF;

struct LoadError {
	enum Kind {
		CORRUPT, // The bytes are no artifact of this format, or do not match their hash.
		NOT_ADMITTED, // No checker of this build admitted the program.
		MALFORMED, // An index, count or width that the program's own tables contradict.
		UNSUPPORTED, // A construct this executor does not run yet.
		UNBOUND, // The host has no storage family, request or call key of the program's as it declares them.
		UNLINKED, // A file that the program takes from is not there, does not load, or has another row than the program says.
	};
	Kind kind;
	std::string detail;
};

struct EntryInfo {
	std::string name;
	uint32_t start; // The first block's code.
	uint32_t slots; // The frame's size.
	uint32_t literal_base; // Literals take the slots from here to the end.
	std::vector<Slot> literals;
	std::vector<uint32_t> param_slots; // The first block's parameters.
	std::vector<uint32_t> param_widths;
	std::vector<const TypeRecord *> params, outputs; // Their types, and those of the results.
	const k::Contract *contract;
	std::vector<EntryRef> calls; // Direct, cross-file and nested function targets.
	const Place *init_declaration = nullptr;
	std::vector<uint32_t> asks;
	bool counts; // Entering counts a layer of call depth (δ = 1).
	bool final; // A task body or an independent sync(i).
};

// The precondition of Σ's call key (`call direct pre ...`), as a wake checks
// it on the store (CoreK.Pre.holds): a primitive, or one bool, on leaves that
// are literals or reads of one-slot contents.
struct CallPre {
	struct Leaf {
		uint32_t storage; // NO_FORM: `value` is a literal.
		Slot value;
		std::vector<Slot> locators;
	};
	Slot (*prim)(const Slot *p_args); // Null: the one leaf is the bool.
	std::vector<Leaf> leaves;
};

class Image {
public:
	const k::Artifact &artifact() const { return source; }
	const k::Program &program() const { return source.program; }
	const std::string &str(k::Str p_index) const { return source.str(p_index); }
	// The path of the script whose program it is; "" where nobody knows it.
	const std::string &path() const { return file; }
	// The program for as long as this is there, with all the code that its own
	// can enter without a dispatch.
	std::shared_ptr<const Image> hold() const;
	// How a value of the type sits in slots; one of kind OTHER and width
	// NO_FORM where the executor has no form for it. A borrow &A has A's.
	const TypeRecord &record(k::TyId p_type) const;
	const Form &form(k::TyId p_type) const;
	uint32_t width(k::TyId p_type) const { return record(p_type).width; }
	// The canonical text of the type and of a Σ row, as the program declares it.
	std::string type_text(k::TyId p_type) const;
	std::string storage_text(uint32_t p_storage) const;
	// The name of a row with its type arguments: `array.at[Item]`.
	std::string row_text(k::Str p_name, const std::vector<k::TyId> &p_types) const;
	std::string request_text(uint32_t p_request) const;
	// The kind of the type; the A of Ticket[A] in `r_inner`.
	ValueKind kind(k::TyId p_type, k::TyId &r_inner) const;
	// The program's own entry of the name, or -1.
	int32_t find_entry(const std::string &p_name) const;
	const EntryInfo &entry(uint32_t p_entry) const { return entries[p_entry]; }
	// The program whose own the row or entry of the name is: another file's where it takes the name
	// from there.
	const Image &owner(const std::string &p_name) const;
	// The entry of the name, there.
	EntryRef find(const std::string &p_name) const;
	// The script's class of the name that the program names, its own or another
	// file's, or null.
	const Class *find_class(const std::string &p_name) const;
	// The class of the file itself. Null with why where the program is not that of a file.
	const Class *file_class(std::string &r_why) const;
	// Where the program says that something stands, or null for a place that
	// none of its steps has.
	const Place *place_of(const k::Loc &p_loc) const;
	// Whether the call key's preconditions hold on the store now, where a
	// read of an Empty slot fails one.
	bool call_pres_hold(Thread &p_thread) const;

	Image();
	~Image();
	Image(const Image &) = delete;
	Image &operator=(const Image &) = delete;

	// Internal to the executor.
	k::Artifact source;
	std::string file;
	std::vector<Form> forms;
	std::vector<uint32_t> code;
	std::vector<EntryInfo> entries;
	std::unordered_map<std::string, uint32_t> entry_index;
	std::vector<StorageFns> storages;
	std::vector<RequestFn> asks; // By request, where the program asks it.
	std::vector<PrimFn> prims; // By primitive, where the host supplies it.
	std::vector<std::unique_ptr<FunctionSite>> functions; // The entries that function values call (exec/function.h).
	std::deque<Place> sites; // They keep their addresses.
	std::vector<CallPre> call_pres;
	// Where its rows with a name are: those that another file can take, or that it takes itself.
	struct Row {
		enum Table {
			TYPE,
			DECL,
			CONTRACT,
			STORAGE,
		};
		Table table;
		uint32_t index;
	};
	std::unordered_map<std::string, std::vector<Row>> rows;
	std::unordered_map<std::string, k::TyId> script_types; // The type of each script's class and interface that it names.
	// What it takes from other files.
	std::unordered_map<std::string, std::string> foreign; // The path of the script that has the name.
	std::unordered_map<std::string, const Image *> needs; // The program of each such script.
	std::unordered_map<std::string, const Class *> classes; // Each script's class that it names.
	std::vector<EntryRef> externs; // What CALLX enters.
	std::vector<const std::string *> slots; // The slots that CALLD looks into (Class::dispatch).
	ClassOf class_of = nullptr;
	Slot binding_ended = 0; // Host::binding_ended.
	const Group *group = nullptr;
	std::weak_ptr<const Group> held_by; // `group`, which owns the image.
	// Lives as long as the image: what keeps its text literals, and what a host
	// makes for it while it loads.
	mutable std::vector<std::shared_ptr<const void>> kept;
	void keep(std::shared_ptr<const void> p_held) const { kept.push_back(std::move(p_held)); }
};

inline const EntryInfo &EntryRef::info() const {
	return image->entry(entry);
}

inline bool Place::located() const {
	return line && !image->path().empty();
}

// Loads an artifact that takes nothing from another script. Without
// `p_require_admission`, a program that no checker admitted loads too; only
// tests and benchmarks of programs outside the checker's subset ask for that.
// `p_lines` is the artifact's table of lines, if there is one, and `p_path`
// the script, for an artifact that does not say it.
std::shared_ptr<const Image> load(const uint8_t *p_data, size_t p_size, Host &p_host, bool p_require_admission, LoadError &r_error, const std::vector<uint8_t> &p_lines = {}, const std::string &p_path = {});

// How a run of an entry ended, or that it stopped short.
struct Outcome {
	enum Status {
		DONE,
		PARKED, // A task body parked on `ticket`.
		WAITING, // A request gave NO_ANSWER; the run is dropped.
		// The run did what admission rules out (spec §8.2.3 第 5 点), which
		// only a program that no checker admitted does: a stop reached a call
		// without a stop arm, a sync run parked, or a call entered nothing. The
		// run is dropped.
		STUCK,
	};
	Status status = DONE;
	k::ExitKind exit = k::ExitKind::OK;
	std::vector<Slot> values; // The exit's payload: the results, or the Fault or Reason.
	Raised at; // Of a Fault.
	// What a final exit hands to the finisher, in establishment order, each
	// variable's type and slots.
	std::vector<std::pair<k::TyId, std::vector<Slot>>> hand;
	Slot ticket = 0;
};

struct Frame;

// The frames of one system thread: an area that grows in chunks and never
// moves a live frame, the active call depth (spec §4.1.3), and nothing else.
class Thread {
public:
	int64_t depth = 0;
	// The objects that calls between the host and a program borrow as their
	// receivers now, the innermost first. The host keeps the list.
	struct Lent {
		uint64_t object;
		const Lent *outer;
	};
	const Lent *lent = nullptr;

	// The Fault with the number of `p_at` in the run that goes on, from which its
	// Outcome takes it. An error goes to the end of the run that it arises in, as
	// nothing in a program holds it up (spec §4.1.3), so the run keeps what is
	// said of it, and a run without an error keeps nothing.
	Slot raise(Slot p_fault, Raised p_at);
	// Where an error of the request that the run asks now would be, or null.
	const Place *asking() const;
	// Internal to the executor: of the run that goes on, what it has raised, where an error is
	// if no step has a place, and the request that it asks, by the frame and the code.
	std::vector<Raised> *raised = nullptr;
	const Place *within = nullptr;
	const Frame *asker = nullptr;
	const uint32_t *asked = nullptr;

	// The area's top, which `release` returns to after `push`es above it.
	struct Mark {
		Slot *top;
		size_t chunk;
	};
	Mark mark() const { return { top, current }; }
	Slot *push(size_t p_slots);
	void release(Mark p_mark);

	Thread();
	~Thread();
	Thread(const Thread &) = delete;
	Thread &operator=(const Thread &) = delete;

private:
	struct Chunk {
		std::unique_ptr<Slot[]> slots;
		size_t size;
	};
	std::vector<Chunk> chunks;
	size_t current = 0;
	Slot *top = nullptr;
	Slot *end = nullptr;
};

Thread &this_thread();

// Runs an entry to its end, with its frames in the thread's area. `p_args` are
// the first block's parameters, slot after slot. A park is STUCK: only a task
// body waits. Whoever asks holds the image. `p_within` is the step that needs the run, if an
// error to which no step of the run gives a place belongs there.
Outcome run_sync(Thread &p_thread, const Image &p_image, uint32_t p_entry, const Slot *p_args, const Place *p_within = nullptr);

// A task body (spec §5.3): its frame lives on the heap, and it runs on the
// thread that starts it until it parks or ends. It keeps its image. Only its
// own frame parks: a park is in a final entry, which no call enters.
class Task {
public:
	static std::unique_ptr<Task> make(std::shared_ptr<const Image> p_image, uint32_t p_entry, const Slot *p_args);
	~Task();

	Outcome start(Thread &p_thread);
	Slot forward(Slot p_fault, const Raised &p_at);
	// When the deep arm is taken the caller still owns the answer.
	Outcome resume(Thread &p_thread, const Slot *p_value, bool *r_received = nullptr);
	Outcome stop(Thread &p_thread, Slot p_reason);
	bool asleep() const { return park != nullptr; }
	// The type of the value that resumes it.
	k::TyId resume_type() const { return park[7]; }
	const Image &image() const { return *held; }

private:
	Task() = default;
	Outcome run(Thread &p_thread, const uint32_t *p_pc);

	std::shared_ptr<const Image> held;
	std::unique_ptr<Slot[]> memory;
	Frame *frame = nullptr;
	uint32_t entry = 0;
	const uint32_t *park = nullptr;
	std::vector<Raised> raised; // Of all its runs, as a Fault may be there after a park.
};

} // namespace petrichor::exec
