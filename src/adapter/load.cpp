#include "adapter/load.h"

#include "adapter/pet_script.h"
#include "adapter/runtime.h"
#include "adapter/statics.h"
#include "adapter/text.h"
#include "exec/function.h"
#include "library/hold.h"
#include "library/item.h"
#include "library/rows.gen.h"
#include "library/walk.h"

#include <godot_cpp/classes/project_settings.hpp>
#include <godot_cpp/classes/resource_uid.hpp>

#include <algorithm>
#include <map>
#include <mutex>
#include <optional>
#include <set>
#include <tuple>

using namespace godot;

namespace petrichor {

namespace {

using exec::Slot;
namespace k = exec::k;

// In-progress loads precede the cache, even if the file already has a resource
// (Godot 6b1d992, core/io/resource_loader.cpp:689-698,769-810,1046-1057).
bool load_now(const String &p_path, Variant &r_value) {
	thread_local std::vector<String> loading;
	const String path = p_path.is_relative_path() ? ("res://" + p_path).simplify_path() : ProjectSettings::get_singleton()->localize_path(ResourceUID::ensure_path(p_path));
	if (std::find(loading.begin(), loading.end(), path) != loading.end()) {
		return false;
	}
	loading.push_back(path);
	r_value = load_resource(p_path);
	loading.pop_back();
	return true;
}

// A scene can refer by type back to this file, and so keep its image, which owns none of it.
struct Preload {
	struct Entry {
		std::weak_ptr<const PreloadedValue> published;
	};

	const exec::TypeRecord *type;
	std::mutex mutex;
	std::map<String, Entry> entries;
	std::vector<std::pair<String, Entry *>> ordered;
	std::unordered_map<uint32_t, std::vector<Entry *>> by_entry;

	std::shared_ptr<const PreloadedValue> current(const Entry &p_entry) {
		std::lock_guard<std::mutex> lock(mutex);
		return p_entry.published.lock();
	}

	bool prepare(Preloads &r_held, std::string &r_error) {
		for (const auto &[path, entry] : ordered) {
			std::shared_ptr<const PreloadedValue> value = current(*entry);
			if (!value) {
				const auto loaded = std::make_shared<PreloadedValue>();
				if (!load_now(path, loaded->held)) {
					r_error = "LoadCycle: " + utf8_of(path);
					return false;
				}
				const Ref<PetScript> script = loaded->held;
				if ((script.is_valid() && !script->image) || !library::lend_item(*type, loaded->held, loaded->reference)) {
					r_error = "could not preload " + utf8_of(path) + " as " + type->text;
					return false;
				}
				value = loaded;
			}
			// One that was published meanwhile stands, and `value` then goes after the lock.
			std::lock_guard<std::mutex> lock(mutex);
			std::shared_ptr<const PreloadedValue> published = entry->published.lock();
			if (!published) {
				published = value;
				entry->published = published;
			}
			r_held.push_back(std::move(published));
		}
		return true;
	}
};

uint32_t preloaded(exec::Thread &, void *p_context, const Slot *p_args, Slot *r_payload) {
	Preload &row = *static_cast<Preload *>(p_context);
	const auto value = row.current(row.entries.at(library::lent<String>(p_args)));
	if (value && library::copy_value(*row.type, value->reference, r_payload)) {
		return 0;
	}
	r_payload[0] = Runtime::fault(value ? "HoldRefused" : "ObjectFreed");
	return 1;
}

bool has_preload(const exec::Image &p_image) {
	return std::any_of(p_image.asks.begin(), p_image.asks.end(), [](const exec::RequestFn &p_ask) { return p_ask.call == &preloaded; });
}

struct PreloadTarget {
	Preload *row;
	const Preload::Entry *entry;

	bool operator==(const PreloadTarget &p_other) const {
		return row == p_other.row && entry == p_other.entry;
	}
};

using Targets = std::vector<PreloadTarget>;
using Statics = std::vector<std::pair<const void *, exec::EntryRef>>;

// What the host, or a call through a slot, can enter for an object of the class.
std::vector<exec::EntryRef> class_entries(const exec::Class &p_class) {
	std::vector<exec::EntryRef> entries{ p_class.ready };
	for (const exec::Class *at : p_class.lineage) {
		for (const auto &[name, entry] : at->host) {
			entries.push_back(entry);
		}
	}
	for (const std::string *slot : p_class.open) {
		if (const auto found = p_class.dispatch.find(slot); found != p_class.dispatch.end()) {
			entries.push_back(found->second);
		}
	}
	return entries;
}

// What code that starts at these entries reads itself, or an object that it makes. One that it gets
// from elsewhere has a script of its own, which keeps what that reads.
Targets collect_targets(std::vector<exec::EntryRef> p_pending, Statics &r_statics) {
	Targets targets;
	std::set<std::pair<const exec::Image *, uint32_t>> seen;
	const auto add = [&](const std::vector<exec::EntryRef> &p_entries) { p_pending.insert(p_pending.end(), p_entries.begin(), p_entries.end()); };
	while (!p_pending.empty()) {
		const exec::EntryRef cur = p_pending.back();
		p_pending.pop_back();
		if (!cur || !seen.emplace(cur.image, cur.entry).second) {
			continue;
		}
		const exec::EntryInfo &info = cur.info();
		add(info.calls);
		for (uint32_t req : info.asks) {
			const exec::RequestFn &ask = cur.image->asks[req];
			if (ask.call == &preloaded) {
				Preload *row = static_cast<Preload *>(ask.context);
				if (const auto found = row->by_entry.find(cur.entry); found != row->by_entry.end()) {
					for (const Preload::Entry *entry : found->second) {
						if (const PreloadTarget target{ row, entry }; std::find(targets.begin(), targets.end(), target) == targets.end()) {
							targets.push_back(target);
						}
					}
				}
				continue;
			}
			add(Runtime::request_entries(ask));
			static_initializers(ask, r_statics);
			if (const exec::Class *made = Runtime::made_class(ask)) {
				add(class_entries(*made));
			}
		}
	}
	return targets;
}

struct Reachable {
	Targets always;
	std::vector<std::pair<const void *, Targets>> statics; // By the class that the code can be the first to set up.

	explicit Reachable(std::vector<exec::EntryRef> p_entries) {
		Statics found;
		always = collect_targets(std::move(p_entries), found);
		std::unordered_set<const void *> seen;
		for (size_t i = 0; i < found.size(); i++) {
			const auto [side, entry] = found[i];
			if (seen.insert(side).second) {
				statics.emplace_back(side, collect_targets({ entry }, found));
			}
		}
	}

	Preloads loaded() const {
		Preloads values;
		const auto take = [&](const Targets &p_targets) {
			for (const PreloadTarget &target : p_targets) {
				if (auto value = target.row->current(*target.entry)) {
					values.push_back(std::move(value));
				}
			}
		};
		take(always);
		for (const auto &[side, targets] : statics) {
			if (static_pending(side)) {
				take(targets);
			}
		}
		return values;
	}
};

// The object can also have a function of its files, which holds nothing of a file that was not
// loaded yet as the function was made.
Preloads class_preloads(const exec::Class &p_class) {
	std::vector<exec::EntryRef> entries = class_entries(p_class);
	for (const exec::Class *at : p_class.lineage) {
		for (const auto &site : at->image->functions) {
			entries.push_back(site->target);
		}
	}
	return Reachable(std::move(entries)).loaded();
}

// Worked out for the first function that the site makes, as a large project has many that make none.
struct SitePreloads {
	const exec::EntryRef target;
	std::once_flag once;
	std::optional<Reachable> reachable;

	explicit SitePreloads(const exec::EntryRef &p_target) :
			target(p_target) {}
};

void retain_function_preloads(void *p_context, std::vector<std::shared_ptr<const void>> &r_held) {
	SitePreloads &site = *static_cast<SitePreloads *>(p_context);
	std::call_once(site.once, [&] { site.reachable.emplace(std::vector<exec::EntryRef>{ site.target }); });
	const Preloads values = site.reachable->loaded();
	r_held.insert(r_held.end(), values.begin(), values.end());
}

// Only a RefCounted object is kept by a reference to it (spec §4.2.2 point 1).
void add_held(const exec::TypeRecord &p_type, const Slot *p_at, std::vector<uint64_t> &r_open) {
	library::each_part(library::node_of(p_type, p_at), [&](const library::Node &p_part) {
		if (!p_part.type && p_part.held == Variant::OBJECT && library::is_counted(p_part.slot())) {
			r_open.push_back(p_part.slot());
		} else if (p_part.type && p_part.type->kind == exec::ValueKind::FUNC) {
			for (const auto &value : exec::function_of(p_part.slot()).retained) {
				r_open.push_back(static_cast<const PreloadedValue *>(value.get())->object());
			}
		}
	});
}

} // namespace

library::FaultKind library::rows::resource_load(const Type &, const String &p_path, OptionOut out) {
	Variant value;
	if (!load_now(p_path, value)) {
		return FaultKind::LoadCycle;
	}
	return take_item(out.type, value, out.slots) ? FaultKind::NONE : FaultKind::ResourceType;
}

bool bind_preload(const exec::Image &p_image, uint32_t p_request, const exec::Host::Types &p_types, exec::RequestFn &r_fn, std::string &r_error) {
	if (p_types.size() != 1 || !p_types[0]->holds || (p_types[0]->kind != exec::ValueKind::OBJECT && p_types[0]->kind != exec::ValueKind::BINDING) ||
			p_image.request_text(p_request) != "request resource.preloaded[" + p_types[0]->text + "](String) borrow [0] { done(" + p_types[0]->text + ") failed(Fault) fault }") {
		r_error = "resource.preloaded expects a resource class and a path";
		return false;
	}
	auto row = std::make_shared<Preload>();
	row->type = p_types[0];
	const auto &entries = p_image.program().entries;
	for (uint32_t i = 0; i < entries.size(); i++) {
		for (const k::Block &block : entries[i].blocks) {
			const auto *ask = block.edge.if_is<k::Edge::Ask>();
			if (!ask || ask->op.ref != p_request) {
				continue;
			}
			const auto *literal = ask->args.front().if_is<k::Atom::Lit>();
			const auto *text = literal ? literal->l.if_is<k::Lit::Str>() : nullptr;
			if (!text) {
				r_error = "resource.preloaded needs the path literal supplied by the compiler";
				return false;
			}
			const String path = godot_string(p_image.str(text->text));
			auto [it, added] = row->entries.try_emplace(path);
			if (added) {
				row->ordered.emplace_back(path, &it->second);
			}
			auto &used = row->by_entry[i];
			if (std::find(used.begin(), used.end(), &it->second) == used.end()) {
				used.push_back(&it->second);
			}
		}
	}
	r_fn = { &preloaded, row.get() };
	p_image.keep(std::move(row));
	return true;
}

bool Runtime::needs_function_binding(const exec::Image &p_image) const {
	return has_preload(p_image);
}

void Runtime::bind_function(const exec::Image &p_image, exec::FunctionSite &r_site) {
	if (r_site.kind == exec::FunctionSite::METHOD || !r_site.target) {
		return;
	}
	auto preloads = std::make_shared<SitePreloads>(r_site.target);
	r_site.retain = &retain_function_preloads;
	r_site.retain_context = preloads.get();
	p_image.keep(std::move(preloads));
}

namespace {

// Only executable links lead to code here. References to a type do not.
std::vector<const exec::Image *> owners(std::vector<const exec::Image *> p_pending) {
	std::vector<const exec::Image *> found;
	std::unordered_set<const exec::Image *> seen;
	while (!p_pending.empty()) {
		const exec::Image *image = p_pending.back();
		p_pending.pop_back();
		if (!image || !seen.insert(image).second) {
			continue;
		}
		if (has_preload(*image)) {
			found.push_back(image);
		}
		for (const exec::EntryRef &entry : image->externs) {
			p_pending.push_back(entry.image);
		}
		for (const auto &site : image->functions) {
			p_pending.push_back(site->target.image);
		}
		for (const exec::RequestFn &ask : image->asks) {
			for (const auto &entry : Runtime::request_entries(ask)) {
				p_pending.push_back(entry.image);
			}
		}
	}
	return found;
}

} // namespace

// Struct methods and field defaults need their script without starting its enclosing class (§5.2.1).
bool prepare_entries(const exec::Image &p_image, std::string &r_error) {
	for (const exec::Image *image : owners({ &p_image })) {
		const exec::Class *file = image->file_class(r_error);
		if (!file) {
			return false;
		}
		if (PetScript::of_class(*file).is_null()) {
			r_error = "could not load " + image->path();
			return false;
		}
	}
	return true;
}

Preloads retain_preloads(const std::vector<std::pair<uint64_t, std::shared_ptr<const exec::Class>>> &p_live) {
	std::set<std::tuple<String, uint64_t, std::shared_ptr<const PreloadedValue>>> ordered;
	std::unordered_map<const exec::Class *, Preloads> by_class;
	for (const auto &[object, cls] : p_live) {
		const auto [found, added] = by_class.try_emplace(cls.get());
		if (added) {
			found->second = class_preloads(*cls);
		}
		for (const auto &value : found->second) {
			// An object that is a preloaded resource itself is no reason to keep that one.
			if (value->object() != object) {
				ordered.emplace(Ref<Resource>(value->held)->get_path(), value->object(), value);
			}
		}
	}
	Preloads held;
	for (const auto &[path, object, value] : ordered) {
		held.push_back(value);
	}
	return held;
}

void PreloadLinks::add_next(uint64_t p_object, std::vector<uint64_t> &r_open) {
	const auto instance = PetInstance::of(p_object);
	if (!instance) {
		return;
	}
	const exec::Class &cls = *instance->script->cls;
	const auto [found, added] = readable.try_emplace(&cls);
	for (const auto &value : added ? class_preloads(cls) : Preloads()) {
		found->second.push_back(value->object());
	}
	r_open.insert(r_open.end(), found->second.begin(), found->second.end());
	instance->each_held([&](const exec::TypeRecord &p_type, const Slot *p_at) { add_held(p_type, p_at, r_open); });
}

std::unordered_set<uint64_t> PreloadLinks::follow(std::vector<uint64_t> p_open, uint64_t p_to) {
	std::unordered_set<uint64_t> reached;
	while (!p_open.empty() && !reached.count(p_to)) {
		const uint64_t object = p_open.back();
		p_open.pop_back();
		if (reached.insert(object).second && object != p_to) {
			add_next(object, p_open);
		}
	}
	return reached;
}

std::unordered_set<uint64_t> PreloadLinks::from(uint64_t p_object) {
	std::vector<uint64_t> open;
	add_next(p_object, open);
	return follow(std::move(open));
}

bool PreloadLinks::leads(const exec::TypeRecord &p_type, const Slot *p_at, uint64_t p_to) {
	std::vector<uint64_t> open;
	add_held(p_type, p_at, open);
	return follow(std::move(open), p_to).count(p_to);
}

// The project's scripts stay until the game ends. An artifact by itself can lose its last script
// while its code runs or sleeps, and that code still needs what it preloads (§6.6.3).
Preloads retain_running(const exec::Image &p_image) {
	Preloads held;
	const exec::Group &group = *p_image.group;
	if (!group.binds_functions || group.domain.get() == &Runtime::get().project()) {
		return held;
	}
	for (const auto &ask : p_image.asks) {
		Preload *row = ask.call == &preloaded ? static_cast<Preload *>(ask.context) : nullptr;
		for (size_t i = 0; row && i < row->ordered.size(); i++) {
			if (auto value = row->current(*row->ordered[i].second)) {
				held.push_back(std::move(value));
			}
		}
	}
	return held;
}

// A call to another file does not load that file with this script (§6.6.3).
bool prepare_preloads(const exec::Image &p_image, Preloads &r_held, std::string &r_error) {
	return std::all_of(p_image.asks.begin(), p_image.asks.end(), [&](const exec::RequestFn &p_ask) {
		return p_ask.call != &preloaded || static_cast<Preload *>(p_ask.context)->prepare(r_held, r_error);
	}) && prepare_constants(p_image, r_error);
}

} // namespace petrichor
