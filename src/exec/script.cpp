#include "exec/script.h"

#include <charconv>
#include <deque>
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

std::string show(const Image &p_image, TyId p_type, const Slot *p_slots) {
	TyId inner = NO_TYPE;
	switch (p_image.kind(p_type, inner)) {
		case ValueKind::INT:
			return std::to_string(int64_t(p_slots[0]));
		case ValueKind::BOOL:
			return p_slots[0] ? "true" : "false";
		// An engine object's second slot is not read.
		case ValueKind::OBJECT:
			return show_object(p_slots[0]);
		case ValueKind::TASK:
			return "#" + std::to_string(p_slots[0]);
		// An object and the binding the reference carries: obj1@1.
		case ValueKind::BINDING:
			return show_object(p_slots[0]) + "@" + std::to_string(p_slots[1]);
		case ValueKind::CTX:
			return (p_slots[1] ? "run" : "sync") + std::to_string(p_slots[0]);
		case ValueKind::TUPLE:
			return p_image.width(p_type) == 0 ? "()" : "?";
		case ValueKind::FAULT:
			return "fault" + std::to_string(p_slots[0]);
		case ValueKind::REASON:
			return "reason" + std::to_string(p_slots[0]);
		case ValueKind::SITE:
			return "site";
		case ValueKind::TICKET:
			return "ticket" + std::to_string(p_slots[0]);
		case ValueKind::EMPTY_PLUS:
			return p_slots[p_image.width(inner)] ? "Full(" + show(p_image, inner, p_slots) + ")" : "Empty";
		default:
			break;
	}
	return "?";
}

// What a value of the type has to release: CoreK.Value.tokens.
void tokens(const Image &p_image, TyId p_type, const Slot *p_slots, std::vector<std::string> &r_out) {
	TyId inner = NO_TYPE;
	const ValueKind kind = p_image.kind(p_type, inner);
	if (kind == ValueKind::TASK || ((kind == ValueKind::OBJECT || kind == ValueKind::BINDING) && p_slots[0] & COUNTED)) {
		r_out.push_back(kind == ValueKind::TASK ? show(p_image, p_type, p_slots) : show_object(p_slots[0]));
	} else if (kind == ValueKind::EMPTY_PLUS && p_slots[p_image.width(inner)]) {
		tokens(p_image, inner, p_slots, r_out);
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

// A value of the type, written as Lean shows it, appended to `r_out`.
bool parse_value(const Image &p_image, TyId p_type, const std::string &p_text, std::vector<Slot> &r_out) {
	TyId inner = NO_TYPE;
	int64_t n = 0;
	const auto prefixed = [&](const char *p_prefix) {
		const size_t len = std::char_traits<char>::length(p_prefix);
		return p_text.compare(0, len, p_prefix) == 0 && number(p_text, len, n);
	};
	switch (p_image.kind(p_type, inner)) {
		case ValueKind::INT:
			if (!number(p_text, 0, n)) {
				return false;
			}
			break;
		case ValueKind::BOOL:
			if (p_text != "true" && p_text != "false") {
				return false;
			}
			n = p_text == "true";
			break;
		case ValueKind::TASK:
			if (!prefixed("#")) {
				return false;
			}
			break;
		case ValueKind::OBJECT: {
			uint64_t id = 0;
			if (!parse_object(p_text, id)) {
				return false;
			}
			r_out.push_back(Slot(id));
			r_out.resize(r_out.size() + p_image.width(p_type) - 1);
			return true;
		}
		case ValueKind::BINDING: {
			const size_t at = p_text.find('@');
			uint64_t id = 0;
			int64_t b = 0;
			if (at == std::string::npos || !parse_object(p_text.substr(0, at), id) || !number(p_text, at + 1, b)) {
				return false;
			}
			r_out.push_back(Slot(id));
			r_out.push_back(Slot(b));
			return true;
		}
		case ValueKind::CTX:
			if (prefixed("sync") || prefixed("run")) {
				r_out.push_back(Slot(n));
				r_out.push_back(p_text[0] == 'r');
				return true;
			}
			return false;
		case ValueKind::TUPLE:
			return p_image.width(p_type) == 0 && p_text == "()";
		case ValueKind::FAULT:
			if (!prefixed("fault")) {
				return false;
			}
			break;
		case ValueKind::REASON:
			if (!prefixed("reason")) {
				return false;
			}
			break;
		case ValueKind::SITE:
			if (p_text != "site") {
				return false;
			}
			break;
		case ValueKind::TICKET:
			if (!prefixed("ticket")) {
				return false;
			}
			break;
		case ValueKind::EMPTY_PLUS: {
			const uint32_t w = p_image.width(inner);
			if (p_text == "Empty") {
				r_out.insert(r_out.end(), w, 0);
				r_out.push_back(0);
				return true;
			}
			if (p_text.size() < 6 || p_text.compare(0, 5, "Full(") != 0 || p_text.back() != ')') {
				return false;
			}
			if (!parse_value(p_image, inner, p_text.substr(5, p_text.size() - 6), r_out)) {
				return false;
			}
			r_out.push_back(1);
			return true;
		}
		default:
			return false;
	}
	r_out.push_back(Slot(n));
	return true;
}

std::vector<std::string> words(const std::string &p_text) {
	std::istringstream in(p_text);
	std::vector<std::string> out;
	for (std::string w; in >> w;) {
		out.push_back(w);
	}
	return out;
}

std::string join(const std::vector<std::string> &p_items, const char *p_sep) {
	std::string out;
	for (size_t i = 0; i < p_items.size(); i++) {
		out += (i ? p_sep : "") + p_items[i];
	}
	return out;
}

std::string list(const std::vector<std::string> &p_items) {
	return "[" + join(p_items, ", ") + "]";
}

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

	bool bind_storage(const Image &p_image, uint32_t p_storage, StorageFns &r_fns, std::string &) override {
		image = &p_image;
		bindings.push_back({ this, p_storage });
		r_fns = { &ScriptHost::load, &ScriptHost::read_slot, &ScriptHost::swap, &bindings.back() };
		return true;
	}

	bool bind_request(const Image &p_image, uint32_t p_request, const std::vector<TyId> &, RequestFn &r_fn, std::string &) override {
		image = &p_image;
		bindings.push_back({ this, p_request });
		r_fn = { &ScriptHost::ask, &bindings.back() };
		return true;
	}

	const Storage &storage(uint32_t p_index) const { return image->program().storages[p_index]; }

	std::string show_key(const Storage &p_storage, const Slot *p_key) const {
		std::vector<std::string> parts;
		for (TyId t : p_storage.locators) {
			parts.push_back(show(*image, t, p_key));
			p_key += image->width(t);
		}
		return join(parts, ", ");
	}

	Key key(uint32_t p_storage, const Slot *p_key) const {
		Key k{ p_storage, {} };
		for (TyId t : storage(p_storage).locators) {
			const uint32_t w = image->width(t);
			k.second.insert(k.second.end(), p_key, p_key + w);
			p_key += w;
			// What a view left there is no part of an engine object.
			TyId inner = NO_TYPE;
			if (image->kind(t, inner) == ValueKind::OBJECT) {
				k.second.back() = 0;
			}
		}
		return k;
	}

	// The content of a slot as Empty+A.
	void read(const Key &p_key, uint32_t p_width, Slot *r_out) const {
		auto it = store.find(p_key);
		if (it == store.end()) {
			std::fill(r_out, r_out + p_width + 1, Slot(0));
		} else {
			std::copy(it->second.begin(), it->second.end(), r_out);
			r_out[p_width] = 1;
		}
	}

	std::string show_old(const Storage &p_storage, const Slot *p_old) const {
		const uint32_t w = image->width(p_storage.content);
		return p_old[w] ? "Full(" + show(*image, p_storage.content, p_old) + ")" : "Empty";
	}

	static void load(Thread &p_thread, void *p_context, const Slot *p_key, Slot *r_out) {
		read_slot(p_thread, p_context, p_key, r_out);
		const Binding &b = *static_cast<Binding *>(p_context);
		ScriptHost &h = *b.host;
		const Storage &st = h.storage(b.index);
		h.events.push_back("load " + h.image->str(st.name) + "[" + h.show_key(st, p_key) + "]=" + h.show_old(st, r_out));
	}

	// A check's read, which Lean's trace does not record.
	static void read_slot(Thread &, void *p_context, const Slot *p_key, Slot *r_out) {
		const Binding &b = *static_cast<Binding *>(p_context);
		ScriptHost &h = *b.host;
		h.read(h.key(b.index, p_key), h.image->width(h.storage(b.index).content), r_out);
	}

	static void swap(Thread &, void *p_context, const Slot *p_key, const Slot *p_new, Slot *r_out) {
		const Binding &b = *static_cast<Binding *>(p_context);
		ScriptHost &h = *b.host;
		const Storage &st = h.storage(b.index);
		const uint32_t w = h.image->width(st.content);
		const Key k = h.key(b.index, p_key);
		h.read(k, w, r_out);
		h.events.push_back("swap " + h.image->str(st.name) + "[" + h.show_key(st, p_key) + "]:" + (p_new ? show(*h.image, st.content, p_new) : "Empty") + "<-" + h.show_old(st, r_out));
		if (p_new) {
			h.store[k] = std::vector<Slot>(p_new, p_new + w);
		} else {
			h.store.erase(k);
		}
	}

	// `S[K,...]=V`, into a store.
	bool parse_slot(const std::string &p_text, std::map<Key, std::vector<Slot>> &r_store) {
		const size_t open = p_text.find('['), close = p_text.find("]=");
		if (open == std::string::npos || close == std::string::npos || close < open) {
			return fail("not S[K]=V: " + p_text);
		}
		const std::string name = p_text.substr(0, open);
		const Program &p = image->program();
		for (uint32_t i = 0; i < p.storages.size(); i++) {
			if (image->str(p.storages[i].name) != name) {
				continue;
			}
			std::vector<std::string> keys;
			std::string inner = p_text.substr(open + 1, close - open - 1);
			for (size_t at = 0; !inner.empty();) {
				const size_t comma = inner.find(',', at);
				keys.push_back(inner.substr(at, comma - at));
				if (comma == std::string::npos) {
					break;
				}
				at = comma + 1;
			}
			const Storage &st = p.storages[i];
			Key k{ i, {} };
			std::vector<Slot> value;
			if (keys.size() != st.locators.size()) {
				return fail("wrong number of locators: " + p_text);
			}
			for (size_t j = 0; j < keys.size(); j++) {
				if (!parse_value(*image, st.locators[j], keys[j], k.second)) {
					return fail("a locator outside its type: " + p_text);
				}
			}
			if (!parse_value(*image, st.content, p_text.substr(close + 2), value)) {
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
		store = std::move(after);
		return true;
	}

	static uint32_t ask(Thread &, void *p_context, const Slot *p_args, Slot *r_payload) {
		const Binding &b = *static_cast<Binding *>(p_context);
		ScriptHost &h = *b.host;
		const Request &r = h.image->program().requests[b.index];
		std::vector<std::string> args;
		for (TyId t : r.params) {
			args.push_back(show(*h.image, t, p_args));
			p_args += h.image->width(t);
		}
		std::vector<std::string> w;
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
			if (!parse_value(*h.image, y.payload[i], w[2 + i], payload)) {
				h.fail("an answer outside Σ: " + w[2 + i]);
				return NO_ANSWER;
			}
		}
		std::copy(payload.begin(), payload.end(), r_payload);
		h.events.push_back(h.image->str(r.name) + "(" + join(args, ", ") + ")");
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

std::string run_case(const ScriptCase &p_case, const uint8_t *p_artifact, size_t p_size) {
	ScriptHost host;
	LoadError error;
	std::shared_ptr<const Image> image = load(p_artifact, p_size, host, false, error);
	if (!image) {
		return "does not load: " + error.detail;
	}
	host.image = image.get();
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
		if (!parse_value(*image, e.blocks[0].params[i].second, p_case.args[i], args)) {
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
				if (w.size() != 2 || !parse_value(*image, task->resume_type(), w[1], value)) {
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
				shown.push_back(show(*image, t, v));
				tokens(*image, t, v, given);
				v += image->width(t);
			}
		} else {
			shown.push_back((out.exit == ExitKind::FAULT ? "fault" : "reason") + std::to_string(v[0]));
		}
		for (const auto &[type, slots] : out.hand) {
			tokens(*image, type, slots.data(), handed);
		}
		const char *tag = out.exit == ExitKind::OK ? "ok" : (out.exit == ExitKind::FAULT ? "fault" : "stop");
		status = std::string(tag) + "(" + join(shown, ", ") + ") gives " + list(given) + (handed.empty() ? "" : " hands " + list(handed));
	}
	if (!p_case.events) {
		return status;
	}
	return join(host.events, "; ") + " => " + status;
}

} // namespace petrichor::exec
