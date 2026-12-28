#include "adapter/load.h"

#include "adapter/pet_script.h"
#include "adapter/runtime.h"
#include "adapter/statics.h"
#include "adapter/text.h"
#include "exec/function.h"
#include "library/hold.h"
#include "library/item.h"
#include "library/rows.gen.h"

#include <godot_cpp/classes/project_settings.hpp>
#include <godot_cpp/classes/resource_uid.hpp>

#include <algorithm>
#include <map>
#include <mutex>
#include <set>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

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

} // namespace

// What the scripts of a program preload by one row, which they share with its code while that runs.
// So the code also gets what a script loads meanwhile, and keeps it when the script goes.
struct PreloadBatch {
	std::vector<std::shared_ptr<const PreloadedValue>> values; // In the order of the row.
};

namespace {

// A scene can refer by type back to this file, and so keep its image.
// Only scripts, running code and closures that need a preloaded resource own it.
struct Preload {
	struct Entry {
		std::weak_ptr<const PreloadedValue> published;
	};

	const exec::TypeRecord *type;
	std::mutex mutex;
	std::map<String, Entry> entries;
	std::vector<std::pair<String, Entry *>> ordered;
	std::unordered_map<uint32_t, std::vector<Entry *>> by_entry;
	std::weak_ptr<PreloadBatch> batch; // The one that somebody holds now.

	std::shared_ptr<const PreloadedValue> current(const Entry &p_entry) {
		std::lock_guard<std::mutex> lock(mutex);
		return p_entry.published.lock();
	}

	std::shared_ptr<PreloadBatch> share() {
		std::lock_guard<std::mutex> lock(mutex);
		std::shared_ptr<PreloadBatch> shared = batch.lock();
		if (!shared) {
			shared = std::make_shared<PreloadBatch>();
			shared->values.resize(ordered.size());
			batch = shared;
		}
		return shared;
	}

	bool prepare(PreloadBatch &r_batch, std::string &r_error) {
		for (size_t i = 0; i < ordered.size(); i++) {
			const auto &[path, entry] = ordered[i];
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
			// One that was published meanwhile stands, and `value` then goes after the lock. What the
			// batch has already is that one, so nothing goes under the lock.
			std::lock_guard<std::mutex> lock(mutex);
			std::shared_ptr<const PreloadedValue> published = entry->published.lock();
			if (!published) {
				published = value;
				entry->published = published;
			}
			r_batch.values[i] = std::move(published);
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

struct StaticPreloads {
	const void *side;
	std::vector<PreloadTarget> targets;
};

struct FunctionPreloads {
	std::vector<PreloadTarget> always;
	std::vector<StaticPreloads> statics;
};

void add_target(std::vector<PreloadTarget> &r_out, PreloadTarget p_target) {
	if (std::find(r_out.begin(), r_out.end(), p_target) == r_out.end()) {
		r_out.push_back(p_target);
	}
}

void collect_entry_preloads(std::vector<exec::EntryRef> p_pending, std::vector<PreloadTarget> &r_targets, std::vector<std::pair<const void *, exec::EntryRef>> &r_statics, std::vector<const exec::Class *> *r_made = nullptr) {
	std::set<std::pair<const exec::Image *, uint32_t>> seen;
	while (!p_pending.empty()) {
		const exec::EntryRef cur = p_pending.back();
		p_pending.pop_back();
		if (!cur || !seen.emplace(cur.image, cur.entry).second) {
			continue;
		}
		const exec::EntryInfo &info = cur.info();
		for (const exec::EntryRef &next : info.calls) {
			p_pending.push_back(next);
		}
		for (uint32_t req : info.asks) {
			const exec::RequestFn &ask = cur.image->asks[req];
			if (ask.call == &preloaded) {
				Preload *row = static_cast<Preload *>(ask.context);
				if (const auto found = row->by_entry.find(cur.entry); found != row->by_entry.end()) {
					for (const Preload::Entry *entry : found->second) {
						add_target(r_targets, { row, entry });
					}
				}
			} else {
				p_pending.push_back(Runtime::task_body(ask));
				static_initializers(ask, r_statics);
				if (const exec::Class *made = r_made ? Runtime::made_class(ask) : nullptr) {
					r_made->push_back(made);
				}
			}
		}
	}
}

// What the code for an object of the class, and of each class that this makes objects of, can read:
// what the host enters, that of the bases too, what is in the slots, and the functions of its files.
// Code that is not among these can have given it one, which holds nothing that it reads through a slot.
std::vector<PreloadTarget> class_preloads(const exec::Class &p_class) {
	std::vector<PreloadTarget> targets;
	std::vector<const exec::Class *> classes{ &p_class };
	std::vector<std::pair<const void *, exec::EntryRef>> statics;
	std::unordered_set<const void *> seen;
	for (size_t next_class = 0, next_static = 0;;) {
		std::vector<exec::EntryRef> entries;
		for (; next_class < classes.size(); next_class++) {
			const exec::Class &cls = *classes[next_class];
			if (!seen.insert(&cls).second) {
				continue;
			}
			for (const exec::Class *at : cls.lineage) {
				for (const auto &[name, entry] : at->host) {
					entries.push_back(entry);
				}
				for (const auto &site : at->image->functions) {
					entries.push_back(site->target);
				}
			}
			for (const auto &[slot, entry] : cls.dispatch) {
				entries.push_back(entry);
			}
		}
		for (; next_static < statics.size(); next_static++) {
			const auto [side, entry] = statics[next_static];
			if (seen.insert(side).second && static_pending(side)) {
				entries.push_back(entry);
			}
		}
		if (entries.empty()) {
			return targets;
		}
		collect_entry_preloads(std::move(entries), targets, statics, &classes);
	}
}

void retain_function_preloads(void *p_context, std::vector<std::shared_ptr<const void>> &r_held) {
	const auto &plan = *static_cast<const FunctionPreloads *>(p_context);
	const auto take = [&](const std::vector<PreloadTarget> &p_targets) {
		for (const PreloadTarget &target : p_targets) {
			if (auto value = target.row->current(*target.entry)) {
				r_held.push_back(std::move(value));
			}
		}
	};
	take(plan.always);
	for (const StaticPreloads &item : plan.statics) {
		if (static_pending(item.side)) {
			take(item.targets);
		}
	}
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
	auto plan = std::make_shared<FunctionPreloads>();
	std::vector<std::pair<const void *, exec::EntryRef>> statics;
	collect_entry_preloads({ r_site.target }, plan->always, statics);
	std::unordered_set<const void *> seen_sides;
	for (size_t i = 0; i < statics.size(); i++) {
		const auto [side, entry] = statics[i];
		if (!seen_sides.insert(side).second) {
			continue;
		}
		std::vector<PreloadTarget> targets;
		collect_entry_preloads({ entry }, targets, statics);
		targets.erase(std::remove_if(targets.begin(), targets.end(), [&](const PreloadTarget &p_target) {
			return std::find(plan->always.begin(), plan->always.end(), p_target) != plan->always.end();
		}),
				targets.end());
		if (!targets.empty()) {
			plan->statics.push_back({ side, std::move(targets) });
		}
	}
	if (plan->always.empty() && plan->statics.empty()) {
		return;
	}
	r_site.retain = &retain_function_preloads;
	r_site.retain_context = plan.get();
	p_image.keep(std::move(plan));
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
			p_pending.push_back(Runtime::task_body(ask).image);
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

std::unordered_set<std::shared_ptr<const PreloadedValue>> retain_preloads(const std::vector<std::pair<uint64_t, std::shared_ptr<const exec::Class>>> &p_live) {
	std::unordered_set<std::shared_ptr<const PreloadedValue>> held;
	std::unordered_map<const exec::Class *, std::vector<PreloadTarget>> by_class;
	for (const auto &[object, cls] : p_live) {
		const auto [found, added] = by_class.try_emplace(cls.get());
		if (added) {
			found->second = class_preloads(*cls);
		}
		for (const PreloadTarget &target : found->second) {
			auto value = target.row->current(*target.entry);
			// An object that is a preloaded resource itself is no reason to keep that one.
			if (value && value->reference[0] != object) {
				held.insert(std::move(value));
			}
		}
	}
	return held;
}

// The project's scripts stay until the game ends. An artifact by itself can lose its last script
// while its code runs, and that code still needs what it preloads (§6.6.3).
std::vector<std::shared_ptr<const PreloadBatch>> retain_running(const exec::Image &p_image) {
	std::vector<std::shared_ptr<const PreloadBatch>> held;
	const exec::Group &group = *p_image.group;
	if (group.binds_functions && group.domain.get() != &Runtime::get().project()) {
		for (const auto &ask : p_image.asks) {
			if (ask.call == &preloaded) {
				held.push_back(static_cast<Preload *>(ask.context)->share());
			}
		}
	}
	return held;
}

// A call to another file does not load that file with this script (§6.6.3).
bool prepare_preloads(const exec::Image &p_image, std::vector<std::shared_ptr<const PreloadBatch>> &r_held, std::string &r_error) {
	for (const auto &ask : p_image.asks) {
		if (ask.call != &preloaded) {
			continue;
		}
		Preload &row = *static_cast<Preload *>(ask.context);
		const auto batch = row.share();
		if (!row.prepare(*batch, r_error)) {
			return false;
		}
		r_held.push_back(batch);
	}
	return true;
}

} // namespace petrichor
