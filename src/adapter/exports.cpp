#include "adapter/exports.h"

#include "adapter/crossing.h"
#include "adapter/load.h"
#include "adapter/pet_script.h"
#include "adapter/runtime.h"
#include "library/item.h"

#include <algorithm>
#include <utility>

using namespace godot;

namespace petrichor {

using exec::EntryRef;
using exec::Outcome;
using exec::Slot;
using exec::TypeRecord;
using exec::ValueKind;
using library::Owned;

namespace {

bool field_default(const exec::Image &p_image, const TypeRecord &p_owner, const exec::Part &p_field, EntryRef &r_entry) {
	const auto &of = p_image.owner(p_owner.name);
	for (const auto &row : of.program().impls) {
		if (of.str(row.owner) != p_owner.name || of.str(row.key) != "default." + p_field.name) {
			continue;
		}
		r_entry = of.find(of.str(row.entry));
		if (!r_entry) {
			return false;
		}
		const auto &info = r_entry.info();
		return !info.final && info.counts && info.params.size() == 2 && info.params[0]->is_context() && info.params[1]->kind == ValueKind::BOOL &&
				info.outputs.size() == 1 && info.outputs[0] == p_field.type;
	}
	return true;
}

Variant empty_value(const TypeRecord &p_type) {
	if (p_type.kind == ValueKind::ARRAY) {
		return library::new_array(*p_type.args[0]);
	}
	if (p_type.kind == ValueKind::DICTIONARY) {
		return library::new_dictionary(*p_type.args[0], *p_type.args[1]);
	}
	if (p_type.kind == ValueKind::ENGINE && p_type.engine == Variant::ARRAY) {
		return Array();
	}
	if (p_type.kind == ValueKind::ENGINE && p_type.engine == Variant::DICTIONARY) {
		return Dictionary();
	}
	return Variant();
}

} // namespace

// Resolve the compiler's paths against the actual slot layout. A default on a whole
// field supplies a contiguous range of leaves, in place of any defaults below it.
bool Export::add(const exec::Image &p_image, const std::string &p_path, std::string &r_error) {
	const TypeRecord *type = &member->layout.content();
	uint32_t offset = 0;
	EntryRef init;
	uint32_t start = 0;
	for (size_t slash = p_path.find('/'); slash != std::string::npos;) {
		const size_t from = slash + 1;
		slash = p_path.find('/', from);
		const std::string name = p_path.substr(from, slash - from);
		if (type->kind != ValueKind::TUPLE) {
			r_error = p_path + " goes through " + type->text;
			return false;
		}
		const auto &fields = type->cases.front().parts;
		const auto field = std::find_if(fields.begin(), fields.end(), [&](const auto &f) { return f.name == name; });
		if (field == fields.end()) {
			r_error = type->text + " has no field " + name;
			return false;
		}
		offset += field->offset;
		if (!init) {
			if (!field_default(p_image, *type, *field, init)) {
				r_error = "invalid default of " + type->text + "." + name;
				return false;
			}
			start = offset;
		}
		type = field->type;
	}
	const uint32_t next = leaves.empty() ? 0 : leaves.back().offset + leaves.back().type->width;
	if (!find_crossing(*type) || offset != next) {
		r_error = "invalid exported leaf " + p_path + " of type " + type->text;
		return false;
	}
	if (init) {
		if (defaults.empty() || defaults.back().offset != start) {
			defaults.push_back({ init, start, leaves.size(), leaves.size() });
		}
		++defaults.back().end;
	}
	leaves.push_back({ type, offset });
	return true;
}

bool Export::stored(const PetInstance &p_instance) const {
	return member->layout.present(p_instance.members.get() + member->offset);
}

const TypeRecord &Property::type() const {
	return layout ? *layout->leaves[index].type : *get.info().outputs[0];
}

bool Property::give(const Slot *p_whole, Variant &r_value) const {
	const auto *value = p_whole + offset();
	if (Runtime::to_variant(type(), value, r_value)) {
		return true;
	}
	if (*value && !ObjectDB::get_instance(*value)) {
		r_value = library::gone_item(*value);
		return true;
	}
	return false;
}

bool Property::pending(const PetInstance &p_instance) const {
	return layout && !computed && !layout->stored(p_instance);
}

const Batch *Property::batch_with_leaf(const PetInstance &p_instance) const {
	const auto found = p_instance.batches.find(layout->member);
	return found != p_instance.batches.end() && found->second->filled[index] ? found->second.get() : nullptr;
}

bool Property::empty(const PetInstance &p_instance) const {
	return pending(p_instance) && !batch_with_leaf(p_instance);
}

bool Property::read_pending(const PetInstance &p_instance, Variant &r_value) const {
	if (!pending(p_instance)) {
		return false;
	}
	const Batch *batch = batch_with_leaf(p_instance);
	if (!batch) {
		r_value = empty_value(type());
	} else if (!give(batch->slots.data(), r_value)) {
		Runtime::get().refuse(Runtime::gone(type()), declaration(), get.info().name);
	}
	return true;
}

Batch::Batch(std::shared_ptr<const Export> p_layout) :
		layout(std::move(p_layout)), slots(layout->member->layout.content().width), filled(layout->leaves.size()) {}

bool Batch::missing(size_t p_first, size_t p_end) const {
	const auto end = filled.begin() + p_end;
	return std::find(filled.begin() + p_first, end, false) != end;
}

bool Batch::any_held(const std::function<bool(const TypeRecord &, const Slot *)> &p_test) const {
	for (size_t i = 0; i < filled.size(); ++i) {
		const auto &leaf = layout->leaves[i];
		if (filled[i] && leaf.type->drop && p_test(*leaf.type, slots.data() + leaf.offset)) {
			return true;
		}
	}
	return false;
}

Batch::~Batch() {
	for (size_t i = filled.size(); i-- > 0;) {
		if (filled[i]) {
			const auto &leaf = layout->leaves[i];
			Owned::release(*leaf.type, slots.data() + leaf.offset);
		}
	}
}

namespace {

Outcome failed(const char *p_kind) {
	Outcome out;
	out.exit = k::ExitKind::FAULT;
	out.values.push_back(Runtime::fault(p_kind));
	return out;
}

// Only the instance holds the batch while a default runs. A nested write can
// advance the cursor, release all the leaves or begin a different batch.
Outcome assemble(exec::Thread &p_thread, PetInstance &p_instance, const std::shared_ptr<Export> &p_layout, size_t p_index = 0, Slot *p_value = nullptr) {
	const auto *member = p_layout->member;
	auto &batches = p_instance.batches;
	auto &current = batches[member];
	if (!current) {
		current = std::make_shared<Batch>(p_layout);
	}
	const std::weak_ptr<Batch> original = current;
	if (p_value) {
		const auto &leaf = p_layout->leaves[p_index];
		std::swap_ranges(p_value, p_value + leaf.type->width, current->slots.data() + leaf.offset);
		const bool old = current->filled[p_index];
		current->filled[p_index] = true;
		if (old) {
			Owned::release(*leaf.type, p_value);
			// The write has taken effect. Its old value can take the script off the object.
			if (!PetInstance::live(p_instance.binding)) {
				return {};
			}
		}
	}
	const auto &required = p_instance.script->cls->required;
	const bool early = p_instance.initialized <= member->offset && std::find(required.begin(), required.end(), member) != required.end();
	while (!early) {
		auto batch = original.lock();
		if (!batch || batch->next == p_layout->defaults.size()) {
			break;
		}
		const auto &d = p_layout->defaults[batch->next++];
		if (!batch->missing(d.first, d.end)) {
			continue;
		}
		batch.reset();
		if (p_thread.depth >= MAX_DEPTH) {
			return failed("CallDepth");
		}
		std::string why;
		if (d.entry.image != p_instance.script->image.get() && !prepare_entries(*d.entry.image, why)) {
			Outcome out = failed("StaticFailed");
			out.at.message = std::move(why);
			return out;
		}
		std::vector<Slot> value(d.entry.info().outputs[0]->width);
		Outcome made = Runtime::get().run_initializer(p_thread, d.entry, Ctx::Evaluation::NORMAL, value.data());
		if (made.status != Outcome::DONE || made.exit != k::ExitKind::OK) {
			return made;
		}
		for (size_t i = d.first; i < d.end; ++i) {
			const auto &leaf = p_layout->leaves[i];
			Slot *from = value.data() + (leaf.offset - d.offset);
			if (const auto left = original.lock(); left && !left->filled[i] && PetInstance::live(p_instance.binding)) {
				std::copy_n(from, leaf.type->width, left->slots.data() + leaf.offset);
				left->filled[i] = true;
			} else {
				Owned::release(*leaf.type, from);
			}
		}
		if (!PetInstance::live(p_instance.binding)) {
			return failed("BindingTerminated");
		}
	}
	Outcome out;
	if (const auto batch = original.lock(); batch && !batch->missing(0, batch->filled.size())) {
		batches.erase(member);
		batch->filled.clear();
		out.values = std::move(batch->slots);
	}
	return out;
}

struct Begin {
	const exec::Member *member;
	const TypeRecord *result;
};

uint32_t begin(exec::Thread &p_thread, void *p_site, const Slot *p_args, Slot *r_payload) {
	const auto &site = *static_cast<const Begin *>(p_site);
	auto instance = PetInstance::bound(p_args[1]);
	if (!instance) {
		r_payload[0] = Runtime::fault("BindingTerminated");
		return 1;
	}
	const auto &exports = instance->script->exports;
	instance->initialized = site.member->offset + 1;
	const auto found = exports.find(site.member);
	const library::OptionOut result{ *site.result, r_payload };
	const auto &required = instance->script->cls->required;
	if (found == exports.end() || found->second->stored(*instance) || std::find(required.begin(), required.end(), site.member) == required.end()) {
		result.set(false);
		return 0;
	}
	Outcome out = assemble(p_thread, *instance, found->second);
	if (out.exit == k::ExitKind::FAULT) {
		r_payload[0] = p_thread.raise(out.values[0], std::move(out.at));
		return 1;
	}
	if (out.status != Outcome::DONE || out.exit != k::ExitKind::OK) {
		r_payload[0] = Runtime::fault("CallFailed");
		return 1;
	}
	std::copy(out.values.begin(), out.values.end(), r_payload);
	result.set(!out.values.empty() || found->second->leaves.empty());
	return 0;
}

} // namespace

bool bind_export(const exec::Image &p_image, uint32_t p_request, const exec::Host::Types &p_types, exec::RequestFn &r_fn, std::string &r_error) {
	const auto &row = p_image.program().requests[p_request];
	const auto &name = p_image.str(row.name);
	const auto dot = name.rfind('.');
	const size_t prefix = std::string("export.begin.member.").size();
	const auto *cls = dot >= prefix ? p_image.find_class(name.substr(prefix, dot - prefix)) : nullptr;
	if (!cls || p_types.size() != 1) {
		r_error = "no exported struct for " + name;
		return false;
	}
	const auto &type = *p_types[0];
	const std::string receiver = cls->type->holds ? "Unowned[" + cls->name + "]" : cls->name;
	const auto expected = "request " + name + "[" + type.text + "](" + receiver + ") yields { done(" + type.text + "?) failed(Fault) fault }";
	const auto m = std::find_if(cls->members.begin(), cls->members.end(), [&](const auto &x) { return x.name == name.substr(dot + 1); });
	if (m == cls->members.end() || &m->layout.content() != &type || type.kind != ValueKind::TUPLE || p_image.request_text(p_request) != expected) {
		r_error = "expected " + expected;
		return false;
	}
	auto site = std::make_shared<Begin>(Begin{ &*m, &p_image.record(row.replies[0].payload[0]) });
	p_image.keep(site);
	r_fn = { begin, site.get() };
	return true;
}

Outcome Property::write(exec::Thread &p_thread, PetInstance &p_instance, std::vector<Slot> &p_args, std::vector<Slot> &p_value) const {
	Outcome whole;
	if (pending(p_instance)) {
		whole = assemble(p_thread, p_instance, layout, index, p_value.data());
		if (whole.values.empty() || whole.exit != k::ExitKind::OK) {
			return whole;
		}
	} else {
		whole = exec::run_sync(p_thread, *get.image, get.entry, p_args.data());
		if (whole.status != Outcome::DONE || whole.exit != k::ExitKind::OK) {
			Owned::release(type(), p_value.data());
			return whole;
		}
		std::swap_ranges(p_value.begin(), p_value.end(), whole.values.data() + offset());
		Owned::release(type(), p_value.data());
	}
	p_args.insert(p_args.end(), whole.values.begin(), whole.values.end());
	auto out = exec::run_sync(p_thread, *set.image, set.entry, p_args.data());
	out.hand.insert(out.hand.begin(), whole.hand.begin(), whole.hand.end());
	return out;
}

} // namespace petrichor
