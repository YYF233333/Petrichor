#pragma once

#include "exec/form.h"
#include "exec/kformat.gen.h"
#include "exec/value.h"

#include <cstddef>
#include <cstdint>
#include <memory>
#include <string>
#include <utility>
#include <vector>

// The executor of Core-K (spec §8.2.2): it loads an artifact into an image of
// executable code and runs its entries. It checks at load what the bytes must
// satisfy for it to run them without touching memory outside its frames, in
// time linear in their size, and nothing at run time that admission
// guarantees (principle A6.3). It knows nothing of Godot: the storage families
// (Σ③) and requests (Σ⑤) that a program uses are bound at load by a Host.

namespace petrichor::exec {

class Thread;

// A storage family as a host gives it. `load` writes the slot's content as
// Empty+A to `r_out`; `swap` writes the old content there and stores `p_new`
// (A's slots) or Empty when it is null. `read` is a check's read: what `load`
// writes, but no load statement ran, which a host that records the loads of a
// run as Lean's trace does (CoreK.execStmt) must not record.
struct StorageFns {
	void (*load)(Thread &p_thread, void *p_context, const Slot *p_locators, Slot *r_out);
	void (*read)(Thread &p_thread, void *p_context, const Slot *p_locators, Slot *r_out);
	void (*swap)(Thread &p_thread, void *p_context, const Slot *p_locators, const Slot *p_new, Slot *r_out);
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

class Image;

// Binds what a program declares to what runs it, once for each row that it
// uses. Each method reports why it cannot in `r_error`. `p_types` are the
// records of the row's type arguments: {Item} for array.at[Item]. What a row
// needs of them its function finds in the context, which stays as long as
// the image does.
class Host {
public:
	using Types = std::vector<const TypeRecord *>;

	virtual ~Host() = default;
	// Whether the program's Σ is the one the host runs, before any row is
	// bound. A host that runs whatever Σ a program declares need not check.
	virtual bool check_sigma(const Image &, std::string &) { return true; }
	virtual bool bind_storage(const Image &p_image, uint32_t p_storage, const Types &p_types, StorageFns &r_fns, std::string &r_error) = 0;
	virtual bool bind_request(const Image &p_image, uint32_t p_request, const Types &p_types, RequestFn &r_fn, std::string &r_error) = 0;
	virtual bool bind_prim(const Image &p_image, uint32_t p_prim, const Types &p_types, PrimFn &r_fn, std::string &r_error);
	// The value in one slot of a String, StringName or NodePath that a program
	// spells out. Its uses borrow it from the image (spec §8.1), which keeps
	// `r_kept` as long as it lives. False: the host has no such values.
	virtual bool make_text(k::Lit::Kind p_kind, const std::string &p_text, std::shared_ptr<const void> &r_kept, Slot &r_value) { return false; }
	// The records of the types that its programs name (exec/type_record.h). By
	// default those that all hosts without `copy` and `drop` share.
	virtual TypeRecords &records();
};

// The low half of a Fault is the number of its place (Image::site). A request
// whose host does not know the place leaves this there, and the executor puts
// that of the request.
constexpr uint32_t NO_SITE = 0xFFFFFFFF;

struct LoadError {
	enum Kind {
		CORRUPT, // The bytes are no artifact of this format, or do not match their hash.
		NOT_ADMITTED, // No checker of this build admitted the program.
		MALFORMED, // An index, count or width that the program's own tables contradict.
		UNSUPPORTED, // A construct this executor does not run yet.
		UNBOUND, // The host has no storage family, request or call key of the program's as it declares them.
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
	const k::Contract *contract;
	bool counts; // Entering counts a layer of call depth (δ = 1).
	bool final; // A task body or an independent sync(i).
};

// Held by shared_ptr from load: a host's request that starts a task on it
// (task.start) keeps it with shared_from_this.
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

class Image : public std::enable_shared_from_this<Image> {
public:
	const k::Artifact &artifact() const { return source; }
	const k::Program &program() const { return source.program; }
	const std::string &str(k::Str p_index) const { return source.str(p_index); }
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
	// The kind of the type; the A of Ticket[A] and Empty+A in `r_inner`.
	ValueKind kind(k::TyId p_type, k::TyId &r_inner) const;
	// The entry of the name, or -1.
	int32_t find_entry(const std::string &p_name) const;
	const EntryInfo &entry(uint32_t p_entry) const { return entries[p_entry]; }
	const std::string &site(uint64_t p_site) const { return sites[p_site]; }
	// The line of the source where the site stands, from 1 on; 0 where the
	// program came without its table of lines (exec/lines.h), or no source
	// writes it.
	uint32_t line(uint64_t p_site) const { return site_lines[p_site]; }
	// Whether the call key's preconditions hold on the store now, where a
	// read of an Empty slot fails one.
	bool call_pres_hold(Thread &p_thread) const;

	// Internal to the executor.
	k::Artifact source;
	std::vector<Form> forms;
	std::vector<uint32_t> code;
	std::vector<EntryInfo> entries;
	std::vector<StorageFns> storages;
	std::vector<RequestFn> asks; // By request, where the program asks it.
	std::vector<PrimFn> prims; // By primitive, where the host supplies it.
	std::vector<std::unique_ptr<const FunctionSite>> functions; // What func.new, func.static and func.method make (exec/function.h).
	std::vector<std::string> sites;
	std::vector<uint32_t> site_lines;
	std::vector<CallPre> call_pres;
	// Lives as long as the image: what keeps its text literals, and what a host
	// makes for it while it loads.
	mutable std::vector<std::shared_ptr<const void>> kept;
	void keep(std::shared_ptr<const void> p_held) const { kept.push_back(std::move(p_held)); }
};

// Loads an artifact. Without `p_require_admission`, a program that no checker
// admitted loads too; only tests and benchmarks of programs outside the
// checker's subset ask for that. `p_lines` is the artifact's table of lines,
// if there is one.
std::shared_ptr<const Image> load(const uint8_t *p_data, size_t p_size, Host &p_host, bool p_require_admission, LoadError &r_error, const std::vector<uint8_t> &p_lines = {});

// How a run of an entry ended, or that it stopped short.
struct Outcome {
	enum Status {
		DONE,
		PARKED, // A task body parked on `ticket`.
		WAITING, // A request gave NO_ANSWER; the run is dropped.
		// The run did what admission rules out (spec §8.2.3 第 5 点), which
		// only a program that no checker admitted does: a stop reached a call
		// without a stop arm, or a sync run parked. The run is dropped.
		STUCK,
	};
	Status status = DONE;
	k::ExitKind exit = k::ExitKind::OK;
	std::vector<Slot> values; // The exit's payload: the results, or the Fault or Reason.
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
// body waits.
Outcome run_sync(Thread &p_thread, const Image &p_image, uint32_t p_entry, const Slot *p_args);

// A task body (spec §5.3): its frame lives on the heap, and it runs on the
// thread that starts it until it parks or ends. It keeps its image. Only its
// own frame parks: a park is in a final entry, which no call enters.
class Task {
public:
	static std::unique_ptr<Task> make(std::shared_ptr<const Image> p_image, uint32_t p_entry, const Slot *p_args);
	~Task();

	Outcome start(Thread &p_thread);
	// The two arms of the park it sleeps in.
	Outcome resume(Thread &p_thread, const Slot *p_value);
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
};

} // namespace petrichor::exec
