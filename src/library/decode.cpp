#include "library/bind.h"
#include "library/hold.h"
#include "library/item.h"

#include <godot_cpp/core/object.hpp>

#include <algorithm>
#include <unordered_map>
#include <unordered_set>

using namespace godot;

namespace petrichor::library {

namespace {

using exec::ValueKind;

// Entries belong to a particular linked program, even when two programs share a type record.
struct Site {
	const Type &result;
	std::unordered_map<const exec::Part *, exec::EntryRef> defaults;

	bool link(const exec::Image &p_image, const Type &p_type, std::string &r_error) {
		std::unordered_set<const Type *> seen;
		std::vector<const Type *> pending{ &p_type };
		while (!pending.empty()) {
			const Type &type = *pending.back();
			pending.pop_back();
			if (!seen.insert(&type).second || crosses(type, Place::ITEM)) {
				continue;
			}
			if (type.kind == ValueKind::ARRAY || type.kind == ValueKind::DICTIONARY) {
				pending.insert(pending.end(), type.args.begin(), type.args.end());
				continue;
			}
			if (type.cases.empty()) {
				r_error = type.text + " has no data representation";
				return false;
			}
			for (const auto &form : type.cases) {
				for (const auto &part : form.parts) {
					pending.push_back(part.type);
				}
			}
			if (type.kind != ValueKind::TUPLE) {
				continue;
			}
			const auto &owner = p_image.owner(type.name);
			const auto &fields = type.cases.front().parts;
			for (const auto &impl : owner.program().impls) {
				if (owner.str(impl.owner) != type.name) {
					continue;
				}
				const auto &key = owner.str(impl.key);
				const auto part = std::find_if(fields.begin(), fields.end(), [&](const exec::Part &p) { return key == "default." + p.name; });
				const auto entry = owner.find(owner.str(impl.entry));
				if (part == fields.end() || !entry || !entry.info().counts || entry.info().params.size() != 2 || !entry.info().params[0]->is_context() ||
						entry.info().params[1]->kind != ValueKind::BOOL || entry.info().outputs.size() != 1 || entry.info().outputs[0] != part->type) {
					r_error = type.name + " has no matching field initializer for " + key;
					return false;
				}
				defaults.emplace(&*part, entry);
			}
		}
		return true;
	}
};

bool read_field(const Dictionary &p_table, const String &p_name, Variant &r_value) {
	const auto tag = p_table.get_typed_key_builtin();
	if ((tag != Variant::NIL && tag != Variant::STRING && tag != Variant::STRING_NAME) || !p_table.has(p_name)) {
		return false;
	}
	r_value = p_table.get(p_name, Variant());
	return true;
}

struct Decoder {
	const Site &site;
	exec::Thread &thread;
	std::unordered_set<Slot> active;
	std::string message;
	Slot fault = 0;

	bool miss(const std::string &p_reason, const std::string &p_path = {}) {
		message = p_path + ": " + p_reason;
		return false;
	}

	// Runs no code of a script: a class is the engine's, and only a number or a bool shows its value.
	bool mismatch(const std::string &p_wanted, const Variant &p_found) {
		const Variant::Type held = type_of(p_found);
		std::string found(Variant::get_type_name(held).utf8().get_data());
		if (held == Variant::NIL) {
			found = "null";
		} else if (held < Variant::STRING) {
			found += " " + std::string(p_found.stringify().utf8().get_data());
		} else if (const Object *object = held == Variant::OBJECT ? ObjectDB::get_instance(*payload(p_found)) : nullptr) {
			found = object->get_class().utf8().get_data();
		} else if (is_gone(p_found)) {
			found = "an object that is freed";
		}
		return miss("expected " + p_wanted + ", found " + found);
	}

	bool at(const std::string &p_path) {
		message.insert(0, p_path);
		return false;
	}

	// Hands the decoded value to `p_keep`, which puts it where the container has it.
	template <class Keep>
	bool item(const Type &p_type, const Variant &p_data, bool p_frozen, Keep p_keep) {
		std::vector<Slot> slots(std::max(1u, p_type.width));
		if (!decode(p_type, p_data, slots.data(), p_frozen)) {
			return false;
		}
		p_keep(Owned(p_type, slots.data()));
		return true;
	}

	bool array(const Type &p_type, const Array &p_items, Slot *r_value) {
		const Type &type = *p_type.args[0];
		Array result = new_array(type);
		const Array items = p_items.duplicate(false);
		for (int64_t i = 0; i < items.size(); i++) {
			if (!item(type, items[i], p_items.is_read_only(), [&](Owned &&v) { result.push_back(into_element(std::move(v))); })) {
				return at("[" + std::to_string(i) + "]");
			}
		}
		give(r_value, std::move(result));
		return true;
	}

	bool dictionary(const Type &p_type, const Dictionary &p_table, Slot *r_value) {
		const Type &key = *p_type.args[0], &value = *p_type.args[1];
		const bool shared = is_native_table(key, value);
		Dictionary result = new_dictionary(key, value);
		const Entries entries(p_table);
		for (int64_t i = 0; i < entries.size; i++) {
			const Variant &source = entries.key(i);
			const std::string index = "[" + std::to_string(i) + "]";
			// Frozen before the value is decoded, whose defaults can change what the key was read from (§4.4.4).
			std::optional<Variant> name;
			if (!item(key, source, true, [&](Owned &&v) { name = shared ? std::optional(into_element(std::move(v))) : freeze_key(v.lend()); })) {
				return at(".keys" + index);
			}
			if (!name) {
				fault = fault_slot(FaultKind::HoldRefused);
				return false;
			}
			if (result.has(*name)) {
				return miss("duplicate key", ".keys" + index);
			}
			const auto put = [&](Owned &&v) {
				Variant kept = shared ? into_element(std::move(v)) : mapped_value(*name, std::move(v));
				swap_stored(result, *name, kept);
			};
			if (!item(value, entries.value(i), p_table.is_read_only(), put)) {
				const Variant::Type held = type_of(source);
				const bool text = held == Variant::STRING || held == Variant::STRING_NAME || held == Variant::NODE_PATH;
				return at(text ? "[\"" + std::string(String(source).c_escape().utf8().get_data()) + "\"]" : ".values" + index);
			}
		}
		give(r_value, std::move(result));
		return true;
	}

	bool field(const exec::Part &p_part, const std::string &p_name, const Dictionary &p_table, Slot *r_value) {
		Variant value;
		if (read_field(p_table, utf8(p_name), value)) {
			return decode(*p_part.type, std::move(value), r_value, p_table.is_read_only());
		}
		const auto entry = site.defaults.find(&p_part);
		if (entry == site.defaults.end()) {
			return miss("missing field");
		}
		fault = field_default(thread, entry->second, r_value);
		return !fault;
	}

	bool fields(const Type &p_type, const Dictionary &p_table, Slot *r_value) {
		const exec::Case *form = &p_type.cases.front();
		if (p_type.kind == ValueKind::SUM) {
			Variant tag;
			if (!read_field(p_table, "$variant", tag) || !receive({ Variant::STRING, {}, {} }, tag)) {
				return miss("missing or invalid tag", ".$variant");
			}
			const CharString name = String(tag).utf8();
			form = p_type.find(std::string(name.get_data(), name.length()));
			if (!form || (is_option(p_type) && form->parts.empty())) {
				return miss("unknown case", ".$variant");
			}
		}
		Slot *data = p_type.init(r_value);
		p_type.mark(*form, data);
		for (size_t i = 0; i < form->parts.size(); i++) {
			const auto &part = form->parts[i];
			const std::string name = data_field(*form, part);
			if (!field(part, name, p_table, data + part.offset)) {
				while (i-- > 0) {
					const auto &held = form->parts[i];
					Owned::release(*held.type, data + held.offset);
				}
				p_type.discard(r_value);
				return at("." + name);
			}
		}
		return true;
	}

	bool decode(const Type &p_type, Variant p_data, Slot *r_value, bool p_frozen = false) {
		const bool list = p_type.kind == ValueKind::ARRAY, table = p_type.kind == ValueKind::DICTIONARY;
		if (!list && !table && crosses(p_type, Place::ITEM)) {
			const bool object = p_type.kind == ValueKind::BINDING || p_type.kind == ValueKind::OBJECT || maybe_object(p_type);
			if (object ? !is_gone(p_data) : receive(tag_of(p_type), p_data)) {
				if (p_frozen && !hand_out(p_data)) {
					fault = fault_slot(FaultKind::HoldRefused);
					return false;
				}
				if (take_item(p_type, p_data, r_value, ItemUse::DECODE)) {
					return true;
				}
			}
			return mismatch(display_type(p_type), p_data);
		}
		if (is_option(p_type)) {
			if (type_of(p_data) == Variant::NIL) {
				OptionOut{ p_type, r_value }.set(false);
				return true;
			}
			const Type &inner = *p_type.args.front();
			if (!can_be_nil(inner)) {
				OptionOut{ p_type, r_value }.set(true);
				return decode(inner, std::move(p_data), r_value, p_frozen);
			}
		}
		if (type_of(p_data) != (list ? Variant::ARRAY : Variant::DICTIONARY)) {
			return mismatch(list ? "Array" : "Dictionary", p_data);
		}
		Slot handle;
		if ((list || table) && crosses(p_type, Place::ITEM) && lend_item(p_type, p_data, &handle, ItemUse::DECODE) && is_sound(p_type, &handle, ItemUse::DECODE)) {
			return copy_value(p_type, &handle, r_value);
		}
		const Slot id = *payload(p_data);
		if (!active.insert(id).second) {
			return miss("cycle");
		}
		const bool ok = list ? array(p_type, p_data, r_value) : (table ? dictionary(p_type, p_data, r_value) : fields(p_type, p_data, r_value));
		active.erase(id);
		return ok;
	}
};

uint32_t decode(exec::Thread &p_thread, void *p_context, const Slot *p_args, Slot *r_result) {
	const auto &site = *static_cast<const Site *>(p_context);
	Decoder decoder{ site, p_thread, {}, {} };
	const Type &result = site.result;
	std::fill_n(r_result, result.width, Slot(0));
	if (decoder.decode(*result.args[0], lent<Variant>(p_args + exec::width::TYPE), r_result)) {
		result.mark(result.cases[0], r_result);
	} else if (decoder.fault) {
		*r_result = decoder.fault;
		return 1;
	} else {
		result.mark(result.cases[1], r_result);
		give(r_result, utf8("$" + decoder.message));
	}
	return 0;
}

} // namespace

std::vector<exec::EntryRef> decode_defaults(const exec::RequestFn &p_ask) {
	std::vector<exec::EntryRef> entries;
	if (p_ask.call == decode) {
		for (const auto &[part, entry] : static_cast<const Site *>(p_ask.context)->defaults) {
			entries.push_back(entry);
		}
	}
	return entries;
}

bool bind_decode(const exec::Image &p_image, uint32_t p_request, const exec::Host::Types &p_types, exec::RequestFn &r_fn, std::string &r_error) {
	if (p_types.size() != 1) {
		r_error = "value.decode needs one target type";
		return false;
	}
	const Type &target = *p_types.front();
	const std::string &t = target.text;
	if (p_image.request_text(p_request) != "request value.decode[" + t + "](Type[" + t + "], Variant) borrow [1] yields { done(Result[" + t + ", ConversionError]) failed(Fault) fault }") {
		r_error = "the run time's line for value.decode is another";
		return false;
	}
	const Type &result = p_image.record(p_image.program().requests[p_request].replies[0].payload[0]);
	if (result.cases.size() != 2 || result.cases[0].tag != "Ok" || result.cases[1].tag != "Err" ||
			result.cases[0].parts.size() != 1 || result.cases[0].parts[0].type != &target ||
			result.cases[1].parts.size() != 1 || result.cases[1].parts[0].width != sizeof(String) / sizeof(Slot)) {
		r_error = "the result does not carry the decoded value and the conversion error";
		return false;
	}
	auto site = std::make_shared<Site>(Site{ result, {} });
	if (!is_ready(target, r_error) || !site->link(p_image, target, r_error)) {
		r_error = "cannot decode " + t + ": " + r_error;
		return false;
	}
	r_fn = { decode, site.get() };
	p_image.keep(site);
	return true;
}

} // namespace petrichor::library
