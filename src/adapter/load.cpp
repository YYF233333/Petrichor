#include "adapter/load.h"

#include "adapter/pet_script.h"
#include "adapter/text.h"
#include "library/hold.h"
#include "library/item.h"
#include "library/rows.gen.h"

#include <godot_cpp/classes/project_settings.hpp>
#include <godot_cpp/classes/resource_uid.hpp>

#include <algorithm>
#include <map>
#include <mutex>
#include <unordered_set>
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

struct PreloadedValues {
	struct Value {
		Variant held;
		exec::Slot reference[2];
	};
	std::map<String, Value> by_path;
};

namespace {

// A scene can refer by type back to this file, and so keep its image.
// Only the scripts own the resources, including those of inner classes.
struct Preload {
	const exec::TypeRecord *type;
	std::vector<String> paths;
	std::mutex mutex;
	std::weak_ptr<const PreloadedValues> published;

	std::shared_ptr<const PreloadedValues> current() {
		std::lock_guard<std::mutex> lock(mutex);
		return published.lock();
	}

	std::shared_ptr<const PreloadedValues> prepare(std::string &r_error) {
		if (auto earlier = current()) {
			return earlier;
		}
		auto loaded = std::make_shared<PreloadedValues>();
		for (const String &path : paths) {
			auto [it, added] = loaded->by_path.try_emplace(path);
			if (!added) {
				continue;
			}
			auto &value = it->second;
			if (!load_now(path, value.held)) {
				r_error = "LoadCycle: " + utf8_of(path);
				return nullptr;
			}
			const Ref<PetScript> script = value.held;
			if ((script.is_valid() && !script->image) || !library::lend_item(*type, value.held, value.reference)) {
				r_error = "could not preload " + utf8_of(path) + " as " + type->text;
				return nullptr;
			}
		}
		std::lock_guard<std::mutex> lock(mutex);
		if (auto earlier = published.lock()) {
			return earlier;
		}
		published = loaded;
		return loaded;
	}
};

uint32_t preloaded(exec::Thread &, void *p_context, const Slot *p_args, Slot *r_payload) {
	Preload &row = *static_cast<Preload *>(p_context);
	const auto values = row.current();
	const auto &value = values->by_path.at(library::lent<String>(p_args));
	library::copy_value(*row.type, value.reference, r_payload);
	return 0;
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
			p_image.request_text(p_request) != "request resource.preloaded[" + p_types[0]->text + "](String) borrow [0] { done(" + p_types[0]->text + ") }") {
		r_error = "resource.preloaded expects a resource class and a path";
		return false;
	}
	auto row = std::make_shared<Preload>();
	row->type = p_types[0];
	for (const k::Entry &entry : p_image.program().entries) {
		for (const k::Block &block : entry.blocks) {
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
			row->paths.push_back(godot_string(p_image.str(text->text)));
		}
	}
	r_fn = { &preloaded, row.get() };
	p_image.keep(std::move(row));
	return true;
}

namespace {

// Only executable links lead to code here. References to a type do not.
std::vector<const exec::Image *> owners(std::vector<const exec::Image *> p_pending) {
	std::vector<const exec::Image *> found;
	std::unordered_set<const exec::Image *> seen;
	while (!p_pending.empty()) {
		const exec::Image *image = p_pending.back();
		p_pending.pop_back();
		if (!seen.insert(image).second) {
			continue;
		}
		if (std::any_of(image->asks.begin(), image->asks.end(), [](const exec::RequestFn &p_ask) { return p_ask.call == &preloaded; })) {
			found.push_back(image);
		}
		for (const exec::EntryRef &entry : image->externs) {
			p_pending.push_back(entry.image);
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

std::vector<std::shared_ptr<const PreloadedValues>> retain_preloads(const std::vector<std::shared_ptr<const exec::Image>> &p_active) {
	std::vector<std::shared_ptr<const PreloadedValues>> held;
	std::vector<const exec::Image *> roots;
	for (const auto &image : p_active) {
		roots.push_back(image.get());
	}
	for (const exec::Image *image : owners(std::move(roots))) {
		for (const auto &ask : image->asks) {
			if (ask.call == &preloaded) {
				held.push_back(static_cast<Preload *>(ask.context)->current());
			}
		}
	}
	return held;
}

// A call to another file does not load that file with this script (§6.6.3).
bool prepare_preloads(const exec::Image &p_image, std::vector<std::shared_ptr<const PreloadedValues>> &r_held, std::string &r_error) {
	for (const auto &ask : p_image.asks) {
		if (ask.call == &preloaded) {
			auto held = static_cast<Preload *>(ask.context)->prepare(r_error);
			if (!held) {
				return false;
			}
			r_held.push_back(std::move(held));
		}
	}
	return true;
}

} // namespace petrichor
