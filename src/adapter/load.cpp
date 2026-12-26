#include "adapter/load.h"

#include "adapter/pet_script.h"
#include "adapter/text.h"
#include "library/hold.h"
#include "library/item.h"
#include "library/rows.gen.h"

#include <godot_cpp/classes/project_settings.hpp>
#include <godot_cpp/classes/resource_uid.hpp>

#include <algorithm>
#include <atomic>
#include <map>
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

struct ResourceValue {
	Variant held;
	Slot reference[2];
};

using Values = std::map<String, ResourceValue>;

struct Preload {
	const exec::TypeRecord *type;
	std::vector<String> paths;
	std::shared_ptr<const Values> values;

	bool prepare(std::string &r_error) {
		if (std::atomic_load(&values)) {
			return true;
		}
		auto loaded = std::make_shared<Values>();
		for (const String &path : paths) {
			auto [it, added] = loaded->try_emplace(path);
			if (!added) {
				continue;
			}
			ResourceValue &value = it->second;
			if (!load_now(path, value.held)) {
				r_error = "LoadCycle: " + utf8_of(path);
				return false;
			}
			if (!library::lend_item(*type, value.held, value.reference)) {
				r_error = "could not preload " + utf8_of(path) + " as " + type->text;
				return false;
			}
		}
		std::shared_ptr<const Values> empty;
		std::atomic_compare_exchange_strong(&values, &empty, std::shared_ptr<const Values>(std::move(loaded)));
		return true;
	}
};

uint32_t preloaded(exec::Thread &, void *p_context, const Slot *p_args, Slot *r_payload) {
	const Preload &row = *static_cast<const Preload *>(p_context);
	const ResourceValue &value = row.values->at(library::lent<String>(p_args));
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

// Loading a scene can ask for another script. Run outside the domain lock, before
// any entry of the file or its linked code can run.
bool prepare_preloads(const exec::Image &p_image, std::string &r_error) {
	std::vector<const exec::Image *> todo{ &p_image };
	std::unordered_set<const exec::Image *> seen;
	while (!todo.empty()) {
		const exec::Image *image = todo.back();
		todo.pop_back();
		if (!seen.insert(image).second) {
			continue;
		}
		for (const auto &ask : image->asks) {
			if (ask.call == &preloaded && !static_cast<Preload *>(ask.context)->prepare(r_error)) {
				return false;
			}
		}
		for (const auto &entry : image->externs) {
			todo.push_back(entry.image);
		}
	}
	return true;
}

} // namespace petrichor
