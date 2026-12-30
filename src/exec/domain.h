#pragma once

#include "exec/exec.h"

#include <cstdint>
#include <deque>
#include <functional>
#include <map>
#include <memory>
#include <mutex>
#include <set>
#include <string>
#include <unordered_map>
#include <vector>

// The scripts of a project, each in a file of its own, linked as they load.
//
// The compiler has admitted them as one program and written each script's part
// (lean/CoreK/Parts.lean). A part says what it takes from which other script, and is run
// only once all of that is there and is what the part says (spec §8.2.2). Nothing runs
// while files are linked, so no code can meet one that is not.

namespace petrichor::exec {

class Domain;

// An instance or static field uses the same Empty+A as a swap result.
// The slot address is also the address of the single payload of Full.
struct CellLayout {
	const TypeRecord *state;

	const TypeRecord &content() const { return *state->cases[1].parts[0].type; }
	bool present(const Slot *p_cell) const { return !state->case_of(p_cell).parts.empty(); }
	void store(Slot *r_cell, const Slot *p_value) const;
	bool read(const Slot *p_cell, Slot *r_out) const;
	bool swap(Slot *r_cell, const Slot *p_value, Slot *r_old) const;
	void release(Slot *r_cell) const;
};

struct Member {
	std::string name;
	CellLayout layout;
	uint32_t offset;
	const k::Loc *loc = nullptr; // Where it is declared, of one that has to have a value.
};

// A script's class whose code a program has.
struct Class {
	std::string name; // As Σ has it: script.Enemy, script.Enemy.Weapon.
	const Image *image = nullptr;
	const Class *base = nullptr; // The script's class that it extends, of this file or another, or none.
	std::string engine; // The engine's class that it extends, over all its bases.
	const TypeRecord *type = nullptr; // Two scripts can have classes of one name; no two classes have one record.
	std::vector<Member> members; // Its own, in the instance behind those of the base.
	uint32_t slots = 0; // Of all members of an instance.
	// Those whose cells must be Full when an instance is handed over (spec §5.1.2 第 2 点), each
	// once, what the bases require first. A class can require a member of a base that the base
	// does not, where its own code for an accessor reads the cell (§2.2.4).
	std::vector<const Member *> required;
	EntryRef attach; // What the host runs on a new instance (spec §5.1.2), or nowhere.
	EntryRef ready; // What it runs once as the node gets ready (spec §5.1.1 第 2 点), or nowhere: that of the nearest class with one.
	// What the host enters by a name, of the class itself: `m` for a method and `x.get` and
	// `x.set` for a property, in the order of the program.
	std::vector<std::pair<std::string, EntryRef>> host;
	std::unordered_map<std::string, EntryRef> defaults; // m._i of a method published or overridden here.
	std::vector<const k::HostProperty *> properties; // How the host shows those, of the class itself.
	std::vector<const k::HostSignal *> signals;
	std::vector<const k::HostRpc *> rpcs;
	bool can_instantiate = false; // It is not abstract, and has something in each slot.

	// Whether it is the class or has the interface of the record, itself or by a base.
	bool derives(const TypeRecord &p_type) const;
	void init_members(Slot *r_members) const;
	// The same of a class alone, in constant time.
	bool extends(const Class &p_class) const { return p_class.lineage.size() <= lineage.size() && lineage[p_class.lineage.size() - 1] == &p_class; }

	// Internal to the executor.
	std::vector<const Class *> lineage; // From the last base down to the class itself.
	std::vector<const TypeRecord *> above; // The class, its bases, and the interfaces of each.
	std::vector<const std::string *> open; // The slots that it is seen through, by their names.
	std::unordered_map<const std::string *, EntryRef> dispatch; // What it has in each.
	// What says which function it has there, if it is another entry: that in a slot can be for the slot alone (lean/Front/Naming.lean, Of.impl).
	std::unordered_map<const std::string *, EntryRef> functions;
};

// What a call through the slot enters for the receiver, or nowhere once its binding has ended.
// `r_held` gets the group of that entry, unless the program is of the same one, and `r_function`
// the one that says which function it is.
EntryRef dispatched(const Image &p_image, const std::string *p_slot, const BindingRef &p_receiver, std::shared_ptr<const Group> &r_held, EntryRef *r_function = nullptr);

// Programs that call each other in a circle, or one alone. They live and go together, so what
// one of them has of another needs no hold. What they need of other groups they hold, and
// none of those needs them.
struct Group {
	std::shared_ptr<Domain> domain;
	std::vector<std::shared_ptr<const Group>> needs;
	std::deque<Class> classes;
	std::vector<std::unique_ptr<Image>> images;
	bool binds_functions = false;
};

// The bytes of a script's artifact, and of its table of lines if there is one.
struct UnitFile {
	std::vector<uint8_t> artifact;
	std::vector<uint8_t> lines;
};

// The classes of one project. Another project, or an artifact that is loaded by itself, has a
// domain of its own, where the same names are other classes.
class Domain : public std::enable_shared_from_this<Domain> {
public:
	// The file of the script at a path, or false with why there is none. It loads no resource.
	using Read = std::function<bool(const std::string &p_path, UnitFile &r_file, std::string &r_why)>;

	// The host outlives it.
	static std::shared_ptr<Domain> make(Host &p_host, Read p_read);

	void on_fault(EntryRef p_entry, Slot p_fault, Raised &r_at) const { host.on_fault(p_entry.info(), p_fault, r_at); }

	// The program of the script, after it and all that it needs is linked. A script that
	// cannot be takes along those that need it, and leaves the others as they are. The files
	// are read each time: a program that is there already is given out only while its file and
	// those of all that it needs are the ones that it was linked from.
	std::shared_ptr<const Image> open(const std::string &p_path, LoadError &r_error);

	// An artifact by itself, which can take nothing from other scripts.
	std::shared_ptr<const Image> open_alone(const uint8_t *p_data, size_t p_size, const std::vector<uint8_t> &p_lines, const std::string &p_path, bool p_require_admission, LoadError &r_error);

private:
	friend class Linker;

	// Which bytes a file had: how many, and their hash.
	using Bytes = std::pair<size_t, size_t>;
	struct Unit {
		std::weak_ptr<const Group> group;
		const Image *image;
		Bytes bytes; // Of the artifact that it was read from.
	};

	Domain(Host &p_host, Read p_read, uint32_t p_number) :
			host(p_host), read(std::move(p_read)), number(p_number) {}

	Host &host;
	const Read read;
	const uint32_t number; // Of its classes' records (make_forms).
	std::mutex mutex; // Over what follows, and for as long as files are linked.
	std::map<std::string, Unit> units; // Of the linked scripts, by their paths.
	std::set<std::string> slot_names; // They keep their addresses.
};

// The class that the record is the type of, for as long as this is there; null for another type,
// for an interface, and once the class's program is gone.
std::shared_ptr<const Class> class_of(TypeRecords &p_records, const TypeRecord &p_type);

} // namespace petrichor::exec
