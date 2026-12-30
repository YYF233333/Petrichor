#include "exec/script.h"

#include "exec/domain.h"

#include <algorithm>
#include <charconv>
#include <cinttypes>
#include <cstdio>
#include <deque>
#include <iterator>
#include <map>
#include <memory>
#include <sstream>
#include <utility>

namespace petrichor::exec {

namespace {

using namespace k;

// What the engine sets in the id of a RefCounted object (CoreK.isCounted).
constexpr uint64_t COUNTED = uint64_t(1) << 63;

std::string show_object(uint64_t p_id) {
	return (p_id & COUNTED ? "ref" : "obj") + std::to_string(p_id & ~COUNTED);
}

// The classes that the values of the run say its references to be of, each by its object and
// binding: obj1@1:script.C.
struct SaidClasses {
	const Image *image = nullptr;
	std::map<std::pair<Slot, Slot>, std::string> names;

	const std::string *find(Slot p_object, Slot p_binding) const {
		const auto found = names.find({ p_object, p_binding });
		return found == names.end() ? nullptr : &found->second;
	}
};
thread_local SaidClasses said;

std::shared_ptr<const Class> said_class(const BindingRef &p_reference) {
	const std::string *name = said.find(p_reference.object_id, p_reference.binding);
	return name ? std::shared_ptr<const Class>(said.image->hold(), said.image->find_class(*name)) : nullptr;
}

// The bits of a float, as CoreK.hexBits writes them.
std::string show_float(uint64_t p_bits) {
	char text[19];
	std::snprintf(text, sizeof(text), "0x%016" PRIx64, p_bits);
	return text;
}

// As CoreK.Value.show writes the value.
std::string show(const TypeRecord &p_type, const Slot *p_slots) {
	switch (p_type.kind) {
		case ValueKind::INT:
			return std::to_string(int64_t(p_slots[0]));
		case ValueKind::FLOAT:
			return show_float(p_slots[0]);
		case ValueKind::TASK:
			return "#" + std::to_string(p_slots[0]);
		case ValueKind::FAULT:
			return "fault" + std::to_string(p_slots[0]);
		case ValueKind::REASON:
			return "reason" + std::to_string(p_slots[0]);
		case ValueKind::SITE:
			return "site";
		case ValueKind::TICKET:
			return "ticket" + std::to_string(p_slots[0]);
		default:
			break;
	}
	if (p_type.cases.empty()) {
		switch (p_type.kind) {
			// An engine object's second slot is not read.
			case ValueKind::OBJECT:
				return show_object(p_slots[0]);
			// An object and the binding the reference carries: obj1@1, and its class
			// where the run says it.
			case ValueKind::BINDING: {
				const std::string *cls = said.find(p_slots[0], p_slots[1]);
				return show_object(p_slots[0]) + "@" + std::to_string(p_slots[1]) + (cls ? ":" + *cls : "");
			}
			default:
				return "?";
		}
	}
	const Case &c = p_type.case_of(p_slots);
	std::string text = p_type.kind == ValueKind::TUPLE ? "" : c.tag;
	if (!c.parts.empty() || p_type.kind == ValueKind::TUPLE) {
		text += "(";
		for (const Part &part : c.parts) {
			text += (&part == &c.parts[0] ? "" : ", ") + show(*part.type, p_type.data(p_slots) + part.offset);
		}
		text += ")";
	}
	return text;
}

// A structural storage key, without unused slots or node addresses.
void clean(const TypeRecord &p_type, const Slot *p_slots, std::vector<Slot> &r_out) {
	if (p_type.cases.empty()) {
		r_out.insert(r_out.end(), p_slots, p_slots + p_type.width);
		if (p_type.kind == ValueKind::OBJECT) {
			r_out.back() = 0;
		}
		return;
	}
	const Case &of = p_type.case_of(p_slots);
	r_out.push_back(&of - p_type.cases.data());
	for (const Part &part : of.parts) {
		clean(*part.type, p_type.data(p_slots) + part.offset, r_out);
	}
}

void release(const TypeRecord &p_type, const Slot *p_slots) {
	if (p_type.body) {
		Slot node = *p_slots;
		drop_node(p_type, &node);
	} else if (p_type.holds && !p_type.cases.empty()) {
		for (const Part &part : p_type.case_of(p_slots).parts) {
			release(*part.type, p_slots + part.offset);
		}
	}
}

// What a value of the type has to release: CoreK.Value.tokens.
void tokens(const TypeRecord &p_type, const Slot *p_slots, std::vector<std::string> &r_out) {
	if (p_type.body) {
		r_out.push_back(show(p_type, p_slots));
	}
	if (p_type.kind == ValueKind::TASK) {
		r_out.push_back(show(p_type, p_slots));
	} else if (p_type.cases.empty() && (p_type.kind == ValueKind::OBJECT || p_type.kind == ValueKind::BINDING)) {
		if (p_slots[0] & COUNTED) {
			r_out.push_back(show_object(p_slots[0]));
		}
	} else if (!p_type.cases.empty() && !p_type.is_context()) {
		for (const Part &part : p_type.case_of(p_slots).parts) {
			tokens(*part.type, p_type.data(p_slots) + part.offset, r_out);
		}
	}
}

bool number(const std::string &p_text, size_t p_from, int64_t &r_value) {
	const char *end = p_text.data() + p_text.size();
	auto [at, ec] = std::from_chars(p_text.data() + p_from, end, r_value);
	return ec == std::errc() && at == end;
}

// The id of an object, written as show_object does.
bool parse_object(const std::string &p_text, uint64_t &r_id) {
	const bool counted = p_text.compare(0, 3, "ref") == 0;
	int64_t n = 0;
	if ((!counted && p_text.compare(0, 3, "obj") != 0) || !number(p_text, 3, n) || n < 0) {
		return false;
	}
	r_id = uint64_t(n) | (counted ? COUNTED : 0);
	return true;
}

// The items between the commas that no bracket encloses.
std::vector<std::string> items(const std::string &p_text) {
	std::vector<std::string> out;
	int depth = 0;
	size_t start = 0;
	for (size_t i = 0; i < p_text.size(); i++) {
		depth += p_text[i] == '(' ? 1 : (p_text[i] == ')' ? -1 : 0);
		if (p_text[i] == ',' && depth == 0) {
			out.push_back(p_text.substr(start, i - start));
			start = i + 1;
		}
	}
	if (!p_text.empty()) {
		out.push_back(p_text.substr(start));
	}
	return out;
}

// A value of the type, written as Lean shows it but without blanks, appended
// to `r_out`.
bool parse_value(const TypeRecord &p_type, const std::string &p_text, std::vector<Slot> &r_out) {
	int64_t n = 0;
	const auto one = [&](const char *p_prefix) {
		const size_t len = std::char_traits<char>::length(p_prefix);
		if (p_text.compare(0, len, p_prefix) != 0 || !number(p_text, len, n)) {
			return false;
		}
		r_out.push_back(Slot(n));
		return true;
	};
	switch (p_type.kind) {
		case ValueKind::INT:
			return one("");
		case ValueKind::FLOAT: {
			uint64_t bits = 0;
			const char *end = p_text.data() + p_text.size();
			if (p_text.size() != 18 || p_text.compare(0, 2, "0x") != 0 || std::from_chars(p_text.data() + 2, end, bits, 16).ptr != end) {
				return false;
			}
			r_out.push_back(bits);
			return true;
		}
		case ValueKind::TASK:
			return one("#");
		case ValueKind::FAULT:
			return one("fault");
		case ValueKind::REASON:
			return one("reason");
		case ValueKind::TICKET:
			return one("ticket");
		case ValueKind::SITE:
			r_out.push_back(0);
			return p_text == "site";
		default:
			break;
	}
	if (p_type.cases.empty()) {
		const size_t colon = p_type.kind == ValueKind::BINDING ? std::min(p_text.find(':'), p_text.size()) : p_text.size();
		const std::string text = p_text.substr(0, colon);
		const size_t at = p_type.kind == ValueKind::BINDING ? text.find('@') : text.size();
		uint64_t id = 0;
		if ((p_type.kind != ValueKind::OBJECT && p_type.kind != ValueKind::BINDING) || at == std::string::npos || !parse_object(text.substr(0, at), id) || (at < text.size() && !number(text, at + 1, n))) {
			return false;
		}
		if (colon < p_text.size()) {
			said.names[{ Slot(id), Slot(n) }] = p_text.substr(colon + 1);
		}
		r_out.push_back(Slot(id));
		r_out.push_back(Slot(n));
		return true;
	}
	const size_t open = std::min(p_text.find('('), p_text.size());
	const Case *c = p_type.find(p_type.kind == ValueKind::TUPLE ? "fields" : p_text.substr(0, open));
	std::vector<std::string> parts;
	if (open < p_text.size()) {
		if (p_text.back() != ')') {
			return false;
		}
		parts = items(p_text.substr(open + 1, p_text.size() - open - 2));
	}
	if (!c || (p_type.kind == ValueKind::TUPLE && open != 0) || parts.size() != c->parts.size()) {
		return false;
	}
	std::vector<Slot> value;
	for (size_t i = 0; i < parts.size(); i++) {
		if (!parse_value(*c->parts[i].type, parts[i], value)) {
			return false;
		}
	}
	const size_t at = r_out.size();
	r_out.resize(at + p_type.width);
	Slot *dst = p_type.init(r_out.data() + at);
	std::copy(value.begin(), value.end(), dst);
	p_type.mark(*c, dst);
	return true;
}

std::string join(const std::vector<std::string> &p_items, const char *p_sep) {
	std::string out;
	for (size_t i = 0; i < p_items.size(); i++) {
		out += (i ? p_sep : "") + p_items[i];
	}
	return out;
}

// A value of the type at random, as parse_value reads it. Each object is
// another one, so that a value in the wrong place shows.
std::string any_value(const TypeRecord &p_type, std::mt19937_64 &r_random, int &r_objects) {
	if (p_type.cases.empty()) {
		switch (p_type.kind) {
			case ValueKind::INT:
				return r_random() % 8 ? std::to_string(int(r_random() % 16) - 5) : std::to_string(int64_t(r_random()));
			case ValueKind::FLOAT: {
				// 0, -0, 1.5, the infinities, a NaN of each sign, one with a payload,
				// the least number above 0, or any bits.
				static const uint64_t BITS[] = { 0, 0x8000000000000000, 0x3ff8000000000000, 0x7ff0000000000000, 0xfff0000000000000, 0x7ff8000000000000, 0xfff8000000000000, 0x7ff8000000000123, 1 };
				const size_t i = size_t(r_random() % 12);
				return show_float(i < std::size(BITS) ? BITS[i] : r_random());
			}
			case ValueKind::OBJECT:
				return "ref" + std::to_string(++r_objects);
			case ValueKind::BINDING:
				return "ref" + std::to_string(++r_objects) + "@1";
			case ValueKind::TASK:
				return "#" + std::to_string(1 + r_random() % 8);
			case ValueKind::FAULT:
				return "fault" + std::to_string(r_random() % 9);
			default:
				return "";
		}
	}
	const Case &c = p_type.cases[r_random() % p_type.cases.size()];
	std::string text = p_type.kind == ValueKind::TUPLE ? "" : c.tag;
	if (!c.parts.empty() || p_type.kind == ValueKind::TUPLE) {
		std::vector<std::string> parts;
		for (const Part &part : c.parts) {
			// The serial of a synchronous execution is a natural number.
			if (p_type.is_context() && part.type->kind == ValueKind::INT) {
				parts.push_back(std::to_string(r_random() % 9));
			} else {
				parts.push_back(any_value(*part.type, r_random, r_objects));
			}
		}
		text += "(" + join(parts, ",") + ")";
	}
	return text;
}

std::vector<std::string> words(const std::string &p_text) {
	std::istringstream in(p_text);
	std::vector<std::string> out;
	for (std::string w; in >> w;) {
		out.push_back(w);
	}
	return out;
}

std::string list(const std::vector<std::string> &p_items) {
	return "[" + join(p_items, ", ") + "]";
}

// A random run that asks more is left waiting, as Lean's then is.
constexpr size_t MAX_RANDOM_ANSWERS = 300;

class ScriptHost : public Host {
public:
	struct Binding {
		ScriptHost *host;
		uint32_t index;
	};
	using Key = std::pair<uint32_t, std::vector<Slot>>;

	const Image *image = nullptr;
	std::deque<Binding> bindings;
	std::vector<std::string> events;
	std::map<Key, std::vector<Slot>> store;
	std::deque<std::string> answers;
	std::string error;
	// Where it answers at random: its answers so far, as lines of a script.
	std::mt19937_64 *random = nullptr;
	int objects = 0;
	std::vector<std::string> given;

	bool bind_storage(const Image &p_image, uint32_t p_storage, const Types &, StorageFns &r_fns, std::string &) override {
		image = &p_image;
		bindings.push_back({ this, p_storage });
		r_fns = { &ScriptHost::load, &ScriptHost::read_slot, &ScriptHost::swap, &bindings.back() };
		return true;
	}

	bool bind_request(const Image &p_image, uint32_t p_request, const Types &, RequestFn &r_fn, std::string &) override {
		image = &p_image;
		bindings.push_back({ this, p_request });
		r_fn = { &ScriptHost::ask, &bindings.back() };
		return true;
	}

	ClassOf class_of() const override { return said_class; }

	const Storage &storage(uint32_t p_index) const { return image->program().storages[p_index]; }

	std::string show_key(const Storage &p_storage, const Slot *p_key) const {
		std::vector<std::string> parts;
		for (TyId t : p_storage.locators) {
			parts.push_back(show(image->record(t), p_key));
			p_key += image->width(t);
		}
		return join(parts, ", ");
	}

	Key key(uint32_t p_storage, const Slot *p_key) const {
		Key k{ p_storage, {} };
		for (TyId t : storage(p_storage).locators) {
			clean(image->record(t), p_key, k.second);
			p_key += image->width(t);
		}
		return k;
	}

	bool read(const Key &p_key, Slot *r_out) const {
		auto it = store.find(p_key);
		if (it == store.end()) {
			return false;
		}
		std::copy(it->second.begin(), it->second.end(), r_out);
		return true;
	}

	std::string show_old(const Storage &p_storage, bool p_present, const Slot *p_old) const {
		return p_present ? "Full(" + show(image->record(p_storage.content), p_old) + ")" : "Empty";
	}

	static bool load(Thread &p_thread, void *p_context, const Slot *p_key, Slot *r_out) {
		const bool present = read_slot(p_thread, p_context, p_key, r_out);
		const Binding &b = *static_cast<Binding *>(p_context);
		ScriptHost &h = *b.host;
		const Storage &st = h.storage(b.index);
		h.events.push_back("load " + h.image->row_text(st.name, st.targs) + "[" + h.show_key(st, p_key) + "]=" + h.show_old(st, present, r_out));
		return present;
	}

	// A check's read, which Lean's trace does not record.
	static bool read_slot(Thread &, void *p_context, const Slot *p_key, Slot *r_out) {
		const Binding &b = *static_cast<Binding *>(p_context);
		ScriptHost &h = *b.host;
		return h.read(h.key(b.index, p_key), r_out);
	}

	static bool swap(Thread &, void *p_context, const Slot *p_key, const Slot *p_new, Slot *r_out) {
		const Binding &b = *static_cast<Binding *>(p_context);
		ScriptHost &h = *b.host;
		const Storage &st = h.storage(b.index);
		const uint32_t w = h.image->width(st.content);
		const Key k = h.key(b.index, p_key);
		const bool present = h.read(k, r_out);
		h.events.push_back("swap " + h.image->row_text(st.name, st.targs) + "[" + h.show_key(st, p_key) + "]:" + (p_new ? show(h.image->record(st.content), p_new) : "Empty") + "<-" + h.show_old(st, present, r_out));
		if (p_new) {
			h.store[k] = std::vector<Slot>(p_new, p_new + w);
		} else {
			h.store.erase(k);
		}
		return present;
	}

	// `S[K,...]=V`, into a store.
	bool parse_slot(const std::string &p_text, std::map<Key, std::vector<Slot>> &r_store) {
		// The family's type arguments can have brackets, its locators cannot.
		const size_t close = p_text.find("]="), open = p_text.rfind('[', close);
		if (open == std::string::npos || close == std::string::npos || close < open) {
			return fail("not S[K]=V: " + p_text);
		}
		const std::string name = p_text.substr(0, open);
		const Program &p = image->program();
		for (uint32_t i = 0; i < p.storages.size(); i++) {
			if (image->row_text(p.storages[i].name, p.storages[i].targs) != name) {
				continue;
			}
			const std::vector<std::string> keys = items(p_text.substr(open + 1, close - open - 1));
			const Storage &st = p.storages[i];
			Key k{ i, {} };
			std::vector<Slot> value;
			if (keys.size() != st.locators.size()) {
				return fail("wrong number of locators: " + p_text);
			}
			for (size_t j = 0; j < keys.size(); j++) {
				const TypeRecord &type = image->record(st.locators[j]);
				std::vector<Slot> key;
				if (!parse_value(type, keys[j], key)) {
					return fail("a locator outside its type: " + p_text);
				}
				clean(type, key.data(), k.second);
				release(type, key.data());
			}
			if (!parse_value(image->record(st.content), p_text.substr(close + 2), value)) {
				return fail("a value outside its type: " + p_text);
			}
			r_store[k] = value;
			return true;
		}
		return fail("no storage family " + name);
	}

	bool fail(const std::string &p_why) {
		if (error.empty()) {
			error = p_why;
		}
		return false;
	}

	// Takes the next answer, which must be of `p_kind`: its words before `;`,
	// and the store it leaves. False when the script has run out.
	bool next(const char *p_kind, std::vector<std::string> &r_words) {
		if (answers.empty()) {
			return false;
		}
		const std::string answer = answers.front();
		answers.pop_front();
		const size_t semi = answer.find(" ;");
		r_words = words(answer.substr(0, semi));
		if (r_words.empty() || r_words[0] != p_kind) {
			fail("answered " + answer + " where " + p_kind + " is due");
			return false;
		}
		std::map<Key, std::vector<Slot>> after;
		if (semi != std::string::npos) {
			for (const std::string &slot : words(answer.substr(semi + 2))) {
				if (!parse_slot(slot, after)) {
					return false;
				}
			}
		}
		clear_store();
		store = std::move(after);
		return true;
	}

	void clear_store() {
		for (const auto &[key, value] : store) {
			release(image->record(storage(key.first).content), value.data());
		}
		store.clear();
	}

	static uint32_t ask(Thread &, void *p_context, const Slot *p_args, Slot *r_payload) {
		const Binding &b = *static_cast<Binding *>(p_context);
		ScriptHost &h = *b.host;
		const Request &r = h.image->program().requests[b.index];
		std::vector<std::string> args;
		for (TyId t : r.params) {
			args.push_back(show(h.image->record(t), p_args));
			if (std::find(r.take.begin(), r.take.end(), args.size() - 1) != r.take.end()) {
				release(h.image->record(t), p_args);
			}
			p_args += h.image->width(t);
		}
		std::vector<std::string> w;
		if (h.random && h.given.size() < MAX_RANDOM_ANSWERS) {
			const size_t i = size_t((*h.random)() % r.replies.size());
			std::string answer = "reply " + std::to_string(i);
			for (TyId t : r.replies[i].payload) {
				answer += " " + any_value(h.image->record(t), *h.random, h.objects);
			}
			h.given.push_back(answer);
			h.answers.push_back(answer);
		}
		if (!h.next("reply", w)) {
			return NO_ANSWER;
		}
		int64_t index = -1;
		if (w.size() < 2 || !number(w[1], 0, index) || index < 0 || uint64_t(index) >= r.replies.size()) {
			h.fail("no reply " + (w.size() < 2 ? std::string() : w[1]) + " of " + h.image->str(r.name));
			return NO_ANSWER;
		}
		const Reply &y = r.replies[size_t(index)];
		std::vector<Slot> payload;
		if (w.size() - 2 != y.payload.size()) {
			h.fail("reply " + h.image->str(y.tag) + " carries " + std::to_string(y.payload.size()) + " values");
			return NO_ANSWER;
		}
		for (size_t i = 0; i < y.payload.size(); i++) {
			if (!parse_value(h.image->record(y.payload[i]), w[2 + i], payload)) {
				h.fail("an answer outside Σ: " + w[2 + i]);
				return NO_ANSWER;
			}
		}
		std::copy(payload.begin(), payload.end(), r_payload);
		h.events.push_back(h.image->row_text(r.name, r.targs) + "(" + join(args, ", ") + ")");
		return uint32_t(index);
	}
};

} // namespace

bool parse_cases(const std::string &p_text, std::vector<ScriptCase> &r_cases, std::string &r_error) {
	std::istringstream in(p_text);
	ScriptCase *open = nullptr;
	int number = 0;
	for (std::string line; std::getline(in, line);) {
		number++;
		const std::vector<std::string> w = words(line);
		if (w.empty() || w[0][0] == '#') {
			continue;
		}
		const std::string rest = line.substr(line.find(w[0]) + w[0].size());
		if (w[0] == "case") {
			if (open || w.size() < 3) {
				r_error = "line " + std::to_string(number) + ": a case starts before the last one has its expect";
				return false;
			}
			r_cases.push_back({ w[1], w[2], std::vector<std::string>(w.begin() + 3, w.end()), {}, {}, {}, false, number });
			open = &r_cases.back();
			continue;
		}
		if (!open) {
			r_error = "line " + std::to_string(number) + ": outside a case";
			return false;
		}
		if (w[0] == "store") {
			open->store.push_back(w.size() == 2 ? w[1] : std::string());
		} else if (w[0] == "reply" || w[0] == "resume" || w[0] == "stop") {
			open->answers.push_back(line.substr(line.find(w[0])));
		} else if (w[0] == "expect" || w[0] == "exit") {
			open->events = w[0] == "expect";
			const size_t start = rest.find_first_not_of(' ');
			open->expect = start == std::string::npos ? std::string() : rest.substr(start);
			open = nullptr;
		} else {
			r_error = "line " + std::to_string(number) + ": unknown " + w[0];
			return false;
		}
	}
	if (open) {
		r_error = "the last case has no expect";
		return false;
	}
	return true;
}

namespace {

// Runs a case on the image whose rows `host` has bound.
std::string run_on(const ScriptCase &p_case, const std::shared_ptr<const Image> &image, ScriptHost &host) {
	host.image = image.get();
	said = { image.get(), {} };
	const int32_t entry = image->find_entry(p_case.entry);
	if (entry < 0) {
		return "no entry " + p_case.entry;
	}
	const EntryInfo &info = image->entry(uint32_t(entry));
	const Entry &e = image->program().entries[uint32_t(entry)];
	std::vector<Slot> args;
	if (p_case.args.size() != e.blocks[0].params.size()) {
		return "the entry takes " + std::to_string(e.blocks[0].params.size()) + " arguments";
	}
	for (size_t i = 0; i < p_case.args.size(); i++) {
		if (!parse_value(image->record(e.blocks[0].params[i].second), p_case.args[i], args)) {
			return "an argument outside its type: " + p_case.args[i];
		}
	}
	for (const std::string &slot : p_case.store) {
		if (!host.parse_slot(slot, host.store)) {
			return host.error;
		}
	}
	host.answers.assign(p_case.answers.begin(), p_case.answers.end());

	Thread &thread = this_thread();
	Outcome out;
	std::unique_ptr<Task> task;
	// An entry that may run in run(t) runs as a task, which may park.
	bool may_run = false;
	for (ExecCtx x : info.contract->ctxs) {
		may_run = may_run || x == ExecCtx::RUN;
	}
	if (may_run) {
		task = Task::make(image, uint32_t(entry), args.data());
		out = task->start(thread);
		while (out.status == Outcome::PARKED) {
			std::vector<std::string> w;
			if (host.answers.empty()) {
				break;
			}
			const std::string kind = words(host.answers.front())[0];
			if (!host.next(kind.c_str(), w)) {
				break;
			}
			host.events.push_back("await ticket" + std::to_string(out.ticket));
			std::vector<Slot> value;
			if (kind == "resume") {
				if (w.size() != 2 || !parse_value(image->record(task->resume_type()), w[1], value)) {
					return "a resume value outside the ticket's type";
				}
				out = task->resume(thread, value.data());
			} else if (kind == "stop") {
				int64_t reason = 0;
				if (w.size() != 2 || w[1].compare(0, 6, "reason") != 0 || !number(w[1], 6, reason)) {
					return "a stop without a reason";
				}
				out = task->stop(thread, Slot(reason));
			} else {
				return "answered " + kind + " a park";
			}
		}
	} else {
		out = run_sync(thread, *image, uint32_t(entry), args.data());
	}
	const Slot *input = args.data();
	for (const auto &[x, t] : e.blocks[0].params) {
		if (image->program().types[t].kind() == TyNode::BORROW) {
			release(image->record(t), input);
		}
		input += image->width(t);
	}
	host.clear_store();
	if (!host.error.empty()) {
		return "script: " + host.error;
	}
	std::string status;
	if (out.status == Outcome::STUCK) {
		status = "stuck";
	} else if (out.status != Outcome::DONE) {
		status = "running";
	} else {
		const Contract &c = *info.contract;
		std::vector<std::string> shown, given, handed;
		const Slot *v = out.values.data();
		if (out.exit == ExitKind::OK) {
			for (TyId t : c.outputs) {
				shown.push_back(show(image->record(t), v));
				tokens(image->record(t), v, given);
				release(image->record(t), v);
				v += image->width(t);
			}
		} else {
			shown.push_back((out.exit == ExitKind::FAULT ? "fault" : "reason") + std::to_string(v[0]));
		}
		for (const auto &[type, slots] : out.hand) {
			tokens(image->record(type), slots.data(), handed);
			release(image->record(type), slots.data());
		}
		const char *tag = out.exit == ExitKind::OK ? "ok" : (out.exit == ExitKind::FAULT ? "fault" : "stop");
		status = std::string(tag) + "(" + join(shown, ", ") + ") gives " + list(given) + (handed.empty() ? "" : " hands " + list(handed));
	}
	if (!p_case.events) {
		return status;
	}
	return join(host.events, "; ") + " => " + status;
}

} // namespace

std::string run_case(const ScriptCase &p_case, const uint8_t *p_artifact, size_t p_size) {
	ScriptHost host;
	LoadError error;
	const std::shared_ptr<const Image> image = load(p_artifact, p_size, host, false, error);
	return image ? run_on(p_case, image, host) : "does not load: " + error.detail;
}

std::string random_cases(const std::string &p_program, const uint8_t *p_artifact, size_t p_size, std::mt19937_64 &r_random, std::string &r_error) {
	ScriptHost host;
	LoadError error;
	const std::shared_ptr<const Image> image = load(p_artifact, p_size, host, true, error);
	if (!image) {
		r_error = p_program + " does not load: " + error.detail;
		return "";
	}
	host.random = &r_random;
	std::string out;
	for (const Entry &e : image->program().entries) {
		host.objects = 0;
		host.events.clear();
		host.given.clear();
		ScriptCase c{ p_program, image->str(e.name), {}, {}, {}, {}, true, 0 };
		for (const auto &[x, type] : e.blocks[0].params) {
			c.args.push_back(any_value(image->record(type), r_random, host.objects));
		}
		const std::string result = run_on(c, image, host);
		std::vector<std::string> lines{ "case " + p_program + " " + c.entry + " " + join(c.args, " ") };
		lines.insert(lines.end(), host.given.begin(), host.given.end());
		out += join(lines, "\n") + "\nexpect " + result + "\n\n";
	}
	return out;
}

} // namespace petrichor::exec
