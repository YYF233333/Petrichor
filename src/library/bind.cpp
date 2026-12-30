#include "library/bind.h"

#include "exec/print.h"
#include "library/builtin.h"
#include "library/item.h"

#include <algorithm>
#include <cstring>
#include <map>
#include <memory>
#include <mutex>
#include <set>
#include <string_view>
#include <tuple>
#include <utility>

namespace petrichor::library {

namespace {

using exec::Image;
using exec::TypeRecord;
using Types = exec::Host::Types;

const Entry *find(const std::string &p_name) {
	static const std::map<std::string_view, const Entry *> BY_NAME = [] {
		std::map<std::string_view, const Entry *> all;
		for (size_t i = 0; i < ENTRIES_COUNT; i++) {
			all[ENTRIES[i].name] = &ENTRIES[i];
		}
		return all;
	}();
	const auto found = BY_NAME.find(p_name);
	return found == BY_NAME.end() ? nullptr : found->second;
}

bool is_word(char c) {
	return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c == '_' || c == '.';
}

// What a packed array has as its items, as the language names them.
std::string item_of(const std::string &p_packed) {
	static const std::map<std::string, std::string> ITEMS = {
		{ "PackedByteArray", "int" }, { "PackedInt32Array", "int" }, { "PackedInt64Array", "int" }, { "PackedFloat32Array", "float" }, { "PackedFloat64Array", "float" },
		{ "PackedStringArray", "String" }, { "PackedVector2Array", "Vector2" }, { "PackedVector3Array", "Vector3" }, { "PackedVector4Array", "Vector4" }, { "PackedColorArray", "Color" }
	};
	const auto found = ITEMS.find(p_packed);
	return found == ITEMS.end() ? "?" : found->second;
}

// The row's line with the program's types for its letters, as the program
// prints it: an operand without a holding is neither taken nor lent.
std::string line_of(const Entry &p_entry, const Types &p_types, const std::vector<const TypeRecord *> &p_operands) {
	std::map<std::string, std::string> letters;
	std::set<std::string> functions;
	size_t i = 0;
	for (const char *letter : p_entry.types) {
		const TypeRecord &type = *p_types[i++];
		letters[letter] = type.text;
		if (type.kind == exec::ValueKind::FUNC) {
			functions.insert(letter);
		}
	}
	if (const auto packed = letters.find("P"); packed != letters.end() && std::strncmp(p_entry.name, "packed.", 7) == 0) {
		letters["T"] = item_of(packed->second);
	}
	if (std::strcmp(p_entry.name, "container.bare") == 0) {
		letters["B"] = p_types[0]->name;
	}
	const std::string_view line = p_entry.line;
	std::string out;
	for (size_t at = 0; at < line.size();) {
		bool mark = false;
		for (const std::string_view word : { std::string_view(" take ["), std::string_view(" borrow [") }) {
			if (line.substr(at, word.size()) != word) {
				continue;
			}
			std::string kept;
			for (at += word.size(); line[at] != ']'; at++) {
				if (line[at] >= '0' && line[at] <= '9' && p_operands[size_t(line[at] - '0')]->holds) {
					kept += (kept.empty() ? "" : ", ") + std::string(1, line[at]);
				}
			}
			at++;
			out += kept.empty() ? "" : std::string(word) + kept + "]";
			mark = true;
			break;
		}
		if (mark) {
			continue;
		}
		if (!is_word(line[at])) {
			out += line[at++];
			continue;
		}
		const size_t start = at;
		while (at < line.size() && is_word(line[at])) {
			at++;
		}
		const std::string word(line.substr(start, at - start));
		const auto letter = letters.find(word);
		const std::string &text = letter == letters.end() ? word : letter->second;
		// The `?` binds closer than the result of a function (print_types in src/exec/print.cpp).
		out += at < line.size() && line[at] == '?' && functions.count(word) ? "(" + text + ")" : text;
	}
	return out;
}

// Whether a copy of the value can fail: it can find an object that takes no
// more holds. A container and a Variant are held as they are.
bool can_refuse(const TypeRecord &p_type) {
	if (p_type.body) {
		return false;
	}
	if (p_type.kind == exec::ValueKind::OBJECT || p_type.kind == exec::ValueKind::BINDING) {
		return p_type.holds;
	}
	if (p_type.kind == exec::ValueKind::SEG) {
		return !p_type.args.empty() && p_type.args[0] && can_refuse(*p_type.args[0]);
	}
	for (const exec::Case &now : p_type.cases) {
		for (const exec::Part &part : now.parts) {
			if (can_refuse(*part.type)) {
				return true;
			}
		}
	}
	return false;
}

// The contexts of all rows bound so far, one for each row and its types. The
// records of the types live as long as the process, and so do these.
const Bound *bound(const Entry &p_entry, const Types &p_types, const std::vector<const TypeRecord *> &p_operands, const std::vector<const TypeRecord *> &p_results) {
	static std::mutex mutex;
	static std::map<std::tuple<const Entry *, Types, Types>, std::unique_ptr<Bound>> all;
	std::lock_guard<std::mutex> lock(mutex);
	std::unique_ptr<Bound> &made = all[{ &p_entry, p_types, p_results }];
	if (!made) {
		made = std::make_unique<Bound>();
		made->types = p_types;
		made->operands = p_operands;
		if (!p_operands.empty() && p_operands[0]->kind == exec::ValueKind::DICTIONARY) {
			made->native_table = crosses(*p_operands[0]);
		}
		made->result = p_results.size() == 1 ? p_results.front() : nullptr;
		uint32_t at = 0;
		for (const TypeRecord *t : p_operands) {
			made->offsets.push_back(at);
			at += t->width;
		}
		at = 0;
		made->results.push_back(at);
		for (const TypeRecord *t : p_results) {
			made->results.push_back(at += t->width);
		}
	}
	return made.get();
}

// Whether this program's row is the library's, and its context.
std::vector<const TypeRecord *> records(const Image &p_image, const std::vector<exec::k::TyId> &p_ids) {
	std::vector<const TypeRecord *> all;
	for (exec::k::TyId t : p_ids) {
		all.push_back(&p_image.record(t));
	}
	return all;
}

const Bound *bind_row(const Image &p_image, const std::string &p_name, const std::string &p_text, const Types &p_types, const std::vector<exec::k::TyId> &p_params, const std::vector<exec::k::TyId> &p_results, const Entry *&r_entry, std::string &r_error) {
	r_entry = find(p_name);
	if (!r_entry || std::strcmp(r_entry->state, "elsewhere") == 0) {
		r_error = "the run time has no " + p_name;
		return nullptr;
	}
	if (*r_entry->state) {
		r_error = p_name + " is not implemented yet";
		return nullptr;
	}
	if (p_types.size() != r_entry->types.size()) {
		r_error = p_text + ": the run time's row is " + r_entry->line;
		return nullptr;
	}
	const std::vector<const TypeRecord *> operands = records(p_image, p_params), results = records(p_image, p_results);
	for (const std::vector<const TypeRecord *> &some : { operands, results, p_types }) {
		for (const TypeRecord *t : some) {
			if (std::string why; !is_ready(*t, why)) {
				r_error = p_text + ": " + why + " is not implemented yet";
				return nullptr;
			}
		}
	}
	const bool native = p_name == "variant.of" || p_name == "variant.inspect" || p_name == "variant.item" || p_name == "container.bare" ||
			(p_name == "variant.as" && p_types[0]->kind != exec::ValueKind::FUNC);
	if (native && !crosses(*p_types[0])) {
		r_error = p_text + ": " + p_types[0]->text + " has no native representation";
		return nullptr;
	}
	if (p_name == "value.default" && !has_default(*p_types[0])) {
		r_error = p_text + ": the default value of a struct is not implemented yet";
		return nullptr;
	}
	std::string line = line_of(*r_entry, p_types, operands);
	if (p_name == "value.copy" && !can_refuse(*p_types[0])) {
		line = line.substr(0, line.rfind(" failed(")) + " }";
	}
	if (line != p_text) {
		r_error = p_text + ": the run time's line is " + line;
		return nullptr;
	}
	return bound(*r_entry, p_types, operands, results);
}

} // namespace

bool has_row(const std::string &p_name) {
	const Entry *entry = find(p_name);
	return entry ? std::strcmp(entry->state, "elsewhere") != 0 : has_builtin(p_name);
}

bool bind_storage(const Image &p_image, uint32_t p_storage, const Types &p_types, exec::StorageFns &r_fns, std::string &r_error) {
	const exec::k::Storage &s = p_image.program().storages[p_storage];
	const Entry *entry;
	const Bound *context = bind_row(p_image, p_image.str(s.name), p_image.storage_text(p_storage), p_types, s.locators, { s.content }, entry, r_error);
	if (!context) {
		return false;
	}
	r_fns = { entry->load, entry->load, entry->swap, const_cast<Bound *>(context) };
	return true;
}

bool bind_request(const Image &p_image, uint32_t p_request, const Types &p_types, exec::RequestFn &r_fn, std::string &r_error) {
	const exec::k::Request &r = p_image.program().requests[p_request];
	std::vector<exec::k::TyId> results;
	for (const exec::k::Reply &y : r.replies) {
		if (y.kind == exec::k::ReplyKind::NORMAL) {
			results = y.payload;
		}
	}
	if (const std::string &name = p_image.str(r.name); has_builtin(name)) {
		const std::vector<const TypeRecord *> given = records(p_image, results);
		const void *function = bind_builtin(name, p_image.request_text(p_request), records(p_image, r.params), given.empty() ? nullptr : given[0], r_error);
		r_fn = { BUILTIN_ASK, const_cast<void *>(function) };
		return function;
	}
	const Entry *entry;
	const Bound *context = bind_row(p_image, p_image.str(r.name), p_image.request_text(p_request), p_types, r.params, results, entry, r_error);
	if (!context) {
		return false;
	}
	r_fn = { entry->ask, const_cast<Bound *>(context) };
	return true;
}

bool bind_prim(const Image &p_image, uint32_t p_prim, const Types &p_types, exec::PrimFn &r_fn, std::string &r_error) {
	const exec::k::PrimDecl &q = p_image.program().prims[p_prim];
	if (const std::string &name = p_image.str(q.name); has_builtin(name)) {
		const void *function = bind_builtin(name, exec::print_prim(p_image.artifact(), p_prim), records(p_image, q.params), &p_image.record(q.result), r_error);
		r_fn = { BUILTIN_PRIM, const_cast<void *>(function) };
		return function;
	}
	const Entry *entry;
	const Bound *context = bind_row(p_image, p_image.str(q.name), exec::print_prim(p_image.artifact(), p_prim), p_types, q.params, { q.result }, entry, r_error);
	if (!context) {
		return false;
	}
	r_fn = { entry->prim, const_cast<Bound *>(context) };
	return true;
}

} // namespace petrichor::library
