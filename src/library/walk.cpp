#include "library/walk.h"

#include "exec/function.h"
#include "ops/prims.gen.h"

#include <godot_cpp/core/object.hpp>
#include <godot_cpp/templates/hashfuncs.hpp>

#include <algorithm>
#include <cmath>
#include <functional>
#include <map>
#include <memory>
#include <set>
#include <unordered_map>
#include <utility>

using namespace godot;

namespace petrichor::library {

using exec::ValueKind;

bool same_handle(const Type &p_type, const Slot *p_a, const Slot *p_b) {
	return p_type.kind == ValueKind::FUNC ? exec::same_function(p_a[0], p_b[0]) : std::equal(p_a, p_a + p_type.width, p_b);
}

Node node_of(const Variant &p_value) {
	return { nullptr, type_of(p_value), inside(p_value), true };
}

Node node_of(const Type &p_type, const Slot *p_at) {
	if (is_option(p_type)) {
		return { &p_type, Variant::NIL, p_at };
	}
	switch (p_type.kind) {
		case ValueKind::INT:
		case ValueKind::ENUM:
			return { nullptr, Variant::INT, p_at };
		case ValueKind::BOOL:
			return { nullptr, Variant::BOOL, p_at };
		case ValueKind::FLOAT:
			return { nullptr, Variant::FLOAT, p_at };
		case ValueKind::ENGINE:
			if (p_type.engine == Variant::NIL) {
				return node_of(lent<Variant>(p_at));
			}
			return { nullptr, Variant::Type(p_type.engine), is_packed(Variant::Type(p_type.engine)) ? packed_at(Variant::Type(p_type.engine), p_at) : p_at };
		case ValueKind::OBJECT:
		case ValueKind::BINDING:
			return { nullptr, Variant::OBJECT, p_at };
		default:
			return { &p_type, Variant::NIL, p_at };
	}
}

namespace {

bool is_text(Variant::Type p_type) {
	return p_type == Variant::STRING || p_type == Variant::STRING_NAME;
}

String text(const Node &a) {
	return a.held == Variant::STRING ? *static_cast<const String *>(a.at) : String(*static_cast<const StringName *>(a.at));
}

bool truth(const Node &a) {
	return *static_cast<const uint8_t *>(a.at) != 0;
}

bool by_engine(GDExtensionPtrOperatorEvaluator p_operator, const Node &a, const Node &b) {
	GDExtensionBool result = false;
	p_operator(a.at, b.at, &result);
	return result;
}

// How many Some a value of the node's type is in.
int depth(const Node &a) {
	int n = a.levels;
	for (const Type *t = a.type; t && library::is_option(*t); t = t->args[0]) {
		n++;
	}
	return n;
}

// Takes the node out of its outermost Some; false for None. A T? in slots has
// a tag. In a container of the engine None is the empty value.
bool unwrap(Node &r_node) {
	if (r_node.levels) {
		r_node.levels--;
		return !r_node.is_empty();
	}
	const auto &now = r_node.type->case_of(r_node.slots());
	if (now.parts.empty()) {
		return false;
	}
	r_node = node_of(*now.parts[0].type, r_node.slots() + now.parts[0].offset);
	return true;
}

// An item of a container of the engine that holds values of the type.
Node item_node(const Type &p_type, const Variant &p_value) {
	if (const auto item = boxed_item(p_value)) {
		return node_of(item->type, item->at);
	}
	if (library::is_option(p_type)) {
		Node inner = item_node(*p_type.args[0], p_value);
		inner.levels++;
		return inner;
	}
	Node a = node_of(p_value);
	if (p_type.kind == ValueKind::ARRAY || p_type.kind == ValueKind::DICTIONARY) {
		// The handle in the Variant is what a slot has. Others can have put
		// something else there, which is then what it is.
		a.type = a.held == Variant::ARRAY || a.held == Variant::DICTIONARY ? &p_type : nullptr;
	}
	a.dynamic = p_type.kind == ValueKind::ENGINE && p_type.engine == Variant::NIL;
	return a;
}

bool is_array(const Node &a) {
	return a.type ? a.type->kind == ValueKind::ARRAY : a.held == Variant::ARRAY;
}

bool is_table(const Node &a) {
	return a.type ? a.type->kind == ValueKind::DICTIONARY : a.held == Variant::DICTIONARY;
}

// The items of an array and the entries of a dictionary. The items stay where they
// are, so text_of, which can run a script that writes to the array, walks a copy
// (spec §4.1.2 第 3 点).
class Items {
	const Node &array;

public:
	const int64_t size;

	explicit Items(const Node &p_array) :
			array(p_array), size(static_cast<const Array *>(p_array.at)->size()) {}

	Node operator[](int64_t p_index) const {
		const Variant &value = *static_cast<const Variant *>(gdextension_interface::array_operator_index_const(array.at, p_index));
		return array.type ? item_node(*array.type->args[0], value) : node_of(value);
	}
};

class Entries {
	const Node &table;

public:
	// What the nodes of the keys and values stand in.
	const std::shared_ptr<const library::Entries> entries;
	const int64_t size;

	explicit Entries(const Node &p_table) :
			table(p_table), entries(std::make_shared<library::Entries>(*static_cast<const Dictionary *>(p_table.at))), size(entries->size) {}

	Node key(int64_t p_index) const {
		return table.type ? item_node(*table.type->args[0], entries->key(p_index)) : node_of(entries->key(p_index));
	}
	Node value(int64_t p_index) const {
		return table.type ? item_node(*table.type->args[1], entries->value(p_index)) : node_of(entries->value(p_index));
	}
};

// Pairs of containers that are taken to be equal, by their identity: those on
// the way to the values at hand, and those whose items have been compared. Two
// containers are equal unless something in them is not (spec §4.4.3 point 1).
using Pairs = std::set<std::pair<Slot, Slot>>;

enum class By {
	VALUE, // ==
	KEY, // One key of a dictionary.
};

struct Work {
	Node a, b;
	std::shared_ptr<const library::Entries> of_a = nullptr, of_b = nullptr; // Where they stand, if in a dictionary.
};

bool equal(const Node &a, const Node &b, By p_by, Pairs &r_pairs);

bool equal_floats(double a, double b, By p_by) {
	return a == b || (p_by == By::KEY && std::isnan(a) && std::isnan(b));
}

bool equal_engine(const Node &a, const Node &b, By p_by) {
	if (a.held != b.held) {
		if (is_text(a.held) && is_text(b.held)) {
			return text(a) == text(b);
		}
		if (p_by == By::VALUE) {
			// An int and a float by their exact values, if the program has them as such.
			if (!a.dynamic && !b.dynamic && a.held == Variant::INT && b.held == Variant::FLOAT) {
				return pet_eq_int_float(a.slot(), float_of(b.slot()));
			}
			if (!a.dynamic && !b.dynamic && a.held == Variant::FLOAT && b.held == Variant::INT) {
				return pet_eq_int_float(b.slot(), float_of(a.slot()));
			}
			return a.is_empty() && b.is_empty();
		}
		return false;
	}
	switch (a.held) {
		case Variant::NIL:
			return true;
		case Variant::BOOL:
			return truth(a) == truth(b);
		case Variant::INT:
		case Variant::OBJECT: // By its ObjectID, also of one that is gone.
			return a.slot() == b.slot();
		case Variant::FLOAT:
			return equal_floats(float_of(a.slot()), float_of(b.slot()), p_by);
		default:
			break;
	}
	if (by_engine(native(a.held).equal, a, b)) {
		return true;
	}
	// A vector or an array of floats with a NaN is one key with its like, as
	// the engine's own tables have it.
	if (p_by == By::KEY) {
		Variant x, y;
		native(a.held).to_variant(x._native_ptr(), const_cast<void *>(a.at));
		native(b.held).to_variant(y._native_ptr(), const_cast<void *>(b.at));
		return gdextension_interface::variant_hash_compare(x._native_ptr(), y._native_ptr());
	}
	return false;
}

// Gives each of the entries `p_left` one of those with the same key whose
// value is equal, and each to one only. Few tables have two entries with one
// key: the engine tells some apart that the language does not.
bool match(const Entries &x, const Entries &y, const std::vector<std::vector<int64_t>> &p_same, By p_by, const Pairs &p_pairs) {
	std::map<int64_t, int64_t> taken; // An entry of y, and whose it is.
	std::map<std::pair<int64_t, int64_t>, bool> known;
	const auto fits = [&](int64_t i, int64_t j) {
		const auto found = known.find({ i, j });
		if (found != known.end()) {
			return found->second;
		}
		Pairs pairs = p_pairs;
		return known[{ i, j }] = equal(x.value(i), y.value(j), p_by, pairs);
	};
	std::set<int64_t> tried;
	const std::function<bool(int64_t)> place = [&](int64_t i) {
		for (const int64_t j : p_same[size_t(i)]) {
			if (tried.count(j) || !fits(i, j)) {
				continue;
			}
			tried.insert(j);
			const auto other = taken.find(j);
			if (other == taken.end() || place(other->second)) {
				taken[j] = i;
				return true;
			}
		}
		return false;
	};
	for (int64_t i = 0; i < x.size; i++) {
		tried.clear();
		if (!place(i)) {
			return false;
		}
	}
	return true;
}

// The entries of two dictionaries in pairs with the same key. What is left to
// compare goes to `r_work`.
bool equal_tables(const Node &a, const Node &b, By p_by, const Pairs &p_pairs, std::vector<Work> &r_work) {
	const Entries x(a), y(b);
	if (x.size != y.size) {
		return false;
	}
	std::unordered_multimap<uint32_t, int64_t> by_hash;
	for (int64_t j = 0; j < y.size; j++) {
		by_hash.emplace(library::hash_of(y.key(j)), j);
	}
	std::vector<std::vector<int64_t>> same{ size_t(x.size) };
	std::set<int64_t> found;
	bool single = true;
	for (int64_t i = 0; i < x.size; i++) {
		const Node key = x.key(i);
		const auto range = by_hash.equal_range(library::hash_of(key));
		for (auto at = range.first; at != range.second; ++at) {
			if (same_key(key, y.key(at->second))) {
				same[size_t(i)].push_back(at->second);
				single = found.insert(at->second).second && single;
			}
		}
		if (same[size_t(i)].empty()) {
			return false;
		}
		single = single && same[size_t(i)].size() == 1;
	}
	if (!single) {
		return match(x, y, same, p_by, p_pairs);
	}
	for (int64_t i = 0; i < x.size; i++) {
		r_work.push_back({ x.value(i), y.value(same[size_t(i)][0]), x.entries, y.entries });
	}
	return true;
}

// Compares pair after pair, so that a deep value takes no deep stack.
bool equal(const Node &p_a, const Node &p_b, By p_by, Pairs &r_pairs) {
	std::vector<Work> work{ { p_a, p_b } };
	while (!work.empty()) {
		auto [a, b, of_a, of_b] = work.back();
		work.pop_back();
		// The one with fewer levels is in as many Some as the other (spec
		// §4.4.2). A Variant has none, so that its null is not a None beside it
		// (§3.5.1 point 5).
		bool done = false;
		while (!done && depth(a) + depth(b) > 0) {
			const int x = depth(a), y = depth(b);
			if (x == y) {
				const bool some = unwrap(a);
				if (some != unwrap(b)) {
					return false;
				}
				done = !some;
			} else if (!unwrap(x > y ? a : b)) {
				return false;
			}
		}
		if (done) {
			continue;
		}
		if ((is_array(a) && is_array(b)) || (is_table(a) && is_table(b))) {
			if ((a.slot() == b.slot() && p_by == By::KEY) || !r_pairs.insert({ a.slot(), b.slot() }).second) {
				continue;
			}
			// Beside a bare one a typed container shows what the engine has in it.
			if (!a.type != !b.type) {
				Node &typed = a.type ? a : b;
				typed.held = is_table(typed) ? Variant::DICTIONARY : Variant::ARRAY;
				typed.type = nullptr;
			}
			if (is_table(a)) {
				if (!equal_tables(a, b, p_by, r_pairs, work)) {
					return false;
				}
				continue;
			}
			const Items x(a), y(b);
			if (x.size != y.size) {
				return false;
			}
			for (int64_t i = x.size; i-- > 0;) {
				work.push_back({ x[i], y[i] });
			}
			continue;
		}
		if (!a.type && !b.type) {
			if (!equal_engine(a, b, p_by)) {
				return false;
			}
			continue;
		}
		if (!a.type || !b.type) {
			return false;
		}
		if (a.type->cases.empty() || b.type->cases.empty()) {
			// A handle: a task, a function, a signal.
			if (a.type->kind != b.type->kind || !same_handle(*a.type, a.slots(), b.slots())) {
				return false;
			}
			continue;
		}
		const auto &x = a.type->case_of(a.slots());
		const auto &y = b.type->case_of(b.slots());
		if (x.tag != y.tag || x.parts.size() != y.parts.size()) {
			return false;
		}
		for (size_t i = x.parts.size(); i-- > 0;) {
			work.push_back({ node_of(*x.parts[i].type, a.slots() + x.parts[i].offset), node_of(*y.parts[i].type, b.slots() + y.parts[i].offset) });
		}
	}
	return true;
}

} // namespace

bool equal(const Node &a, const Node &b) {
	Pairs pairs;
	return equal(a, b, By::VALUE, pairs);
}

bool same_key(const Node &a, const Node &b) {
	Pairs pairs;
	return equal(a, b, By::KEY, pairs);
}

namespace {

// How far the hash looks into containers. A value that holds itself has no
// end, and two that are one key can differ in how they are built (spec
// §4.4.3 point 3), but not in what lies this far down.
constexpr int HASH_DEPTH = 4;

uint32_t hash_of(const Node &p_node, int p_depth) {
	Node a = p_node;
	while (depth(a)) {
		if (!unwrap(a)) {
			return 0;
		}
	}
	if (is_table(a)) {
		const Entries entries(a);
		uint32_t sum = uint32_t(entries.size);
		for (int64_t i = 0; p_depth && i < entries.size; i++) {
			// Whatever the order of the entries.
			sum += hash_murmur3_one_32(hash_of(entries.key(i), p_depth - 1), hash_of(entries.value(i), p_depth - 1));
		}
		return hash_murmur3_one_32(sum, Variant::DICTIONARY);
	}
	if (is_array(a)) {
		if (p_depth == 0) {
			return Variant::ARRAY;
		}
		const Items items(a);
		uint32_t hash = hash_murmur3_one_32(uint32_t(items.size), Variant::ARRAY);
		for (int64_t i = 0; i < items.size; i++) {
			hash = hash_murmur3_one_32(hash_of(items[i], p_depth - 1), hash);
		}
		return hash_fmix32(hash);
	}
	if (!a.type) {
		switch (a.held) {
			case Variant::NIL:
				return 0;
			case Variant::BOOL:
				return hash_murmur3_one_32(truth(a), Variant::BOOL);
			case Variant::INT:
				return hash_one_uint64(a.slot());
			case Variant::FLOAT:
				return hash_murmur3_one_double(float_of(a.slot()));
			case Variant::STRING:
			case Variant::STRING_NAME:
				return uint32_t(text(a).hash());
			case Variant::OBJECT:
				return hash_one_uint64(a.slot());
			default: {
				Variant value;
				native(a.held).to_variant(value._native_ptr(), const_cast<void *>(a.at));
				return uint32_t(value.hash());
			}
		}
	}
	switch (a.type->kind) {
		case ValueKind::TUPLE:
		case ValueKind::SUM: {
			const auto &now = a.type->case_of(a.slots());
			uint32_t hash = hash_murmur3_one_32(uint32_t(&now - a.type->cases.data()));
			for (const auto &part : now.parts) {
				hash = hash_murmur3_one_32(hash_of(node_of(*part.type, a.slots() + part.offset), p_depth), hash);
			}
			return hash_fmix32(hash);
		}
		case ValueKind::FUNC:
			return hash_one_uint64(exec::hash_function(a.slot()));
		default:
			return hash_one_uint64(a.slot());
	}
}

bool less_engine(const Node &a, const Node &b) {
	if (is_text(a.held) && is_text(b.held)) {
		return text(a) < text(b);
	}
	if (a.held == Variant::INT && b.held == Variant::FLOAT) {
		return pet_lt_int_float(a.slot(), float_of(b.slot()));
	}
	if (a.held == Variant::FLOAT && b.held == Variant::INT) {
		return pet_lt_float_int(float_of(a.slot()), b.slot());
	}
	if (a.held != b.held) {
		return false;
	}
	switch (a.held) {
		case Variant::BOOL:
			return !truth(a) && truth(b);
		case Variant::INT:
			return int64_t(a.slot()) < int64_t(b.slot());
		case Variant::FLOAT:
			return float_of(a.slot()) < float_of(b.slot());
		default:
			return native(a.held).less && by_engine(native(a.held).less, a, b);
	}
}

// Of two that are not equal. The first of their parts that are not equal
// decide, so the walk goes on into one pair alone.
Order less_unequal(Node a, Node b) {
	Pairs open;
	const auto order = [](bool p_less) { return p_less ? Order::LESS : Order::NOT_LESS; };
	for (;;) {
		while (depth(a)) {
			// Two of one depth: None before Some.
			const bool x = unwrap(a), y = unwrap(b);
			if (!x || !y) {
				return order(!x && y);
			}
		}
		if (is_array(a) && is_array(b)) {
			if (!open.insert({ a.slot(), b.slot() }).second) {
				return Order::ENDLESS;
			}
			const Items x(a), y(b);
			int64_t i = 0;
			while (i < x.size && i < y.size && library::equal(x[i], y[i])) {
				i++;
			}
			if (i == x.size || i == y.size) {
				return order(x.size < y.size); // The shorter one.
			}
			const Node u = x[i], v = y[i];
			a = u;
			b = v;
			continue;
		}
		if (!a.type && !b.type) {
			return order(less_engine(a, b));
		}
		if (!a.type || !b.type || a.type->cases.empty() || b.type->cases.empty()) {
			return Order::NOT_LESS;
		}
		const auto &x = a.type->case_of(a.slots());
		const auto &y = b.type->case_of(b.slots());
		if (x.tag != y.tag) {
			// In the order of the declaration: Ok before Err.
			return order(&x - a.type->cases.data() < &y - b.type->cases.data());
		}
		size_t i = 0;
		Node u, v;
		for (; i < x.parts.size(); i++) {
			u = node_of(*x.parts[i].type, a.slots() + x.parts[i].offset);
			v = node_of(*y.parts[i].type, b.slots() + y.parts[i].offset);
			if (!library::equal(u, v)) {
				break;
			}
		}
		if (i == x.parts.size()) {
			return Order::NOT_LESS;
		}
		a = u;
		b = v;
	}
}

} // namespace

uint32_t hash_of(const Node &a) {
	return hash_of(a, HASH_DEPTH);
}

Order less(const Node &a, const Node &b) {
	// Equal ones, also where they hold themselves (spec §4.4.3 point 2).
	return equal(a, b) ? Order::NOT_LESS : less_unequal(a, b);
}

namespace {

// The name that the source gives the type: the last one of Core-E's, `Hit` of
// `script.Player.Hit`. Empty of the first enum without a name, which is
// `script.Player.enum._0` (lean/Front/Naming.lean).
String shown_name(const Type &p_type) {
	const size_t dot = p_type.name.rfind('.');
	if (dot == std::string::npos) {
		return utf8(p_type.name);
	}
	const std::string before = p_type.name.substr(0, dot);
	const bool nameless = before.size() >= 5 && before.compare(before.size() - 5, 5, ".enum") == 0;
	return nameless ? String() : utf8(p_type.name.substr(dot + 1));
}

// The engine stops at the same depth (core/variant/variant.cpp:1689,1734; 6b1d992).
constexpr size_t MAX_TEXT_DEPTH = 100;

struct Writer {
	String text;
	Slot fault = 0;
	std::vector<Slot> path; // The containers whose text is being made, the outermost first.

	// False once a `_to_string` has failed. Nothing more of the value is shown then.
	bool add(const Node &a, bool p_inside) {
		if (a.levels) {
			Node inner = a;
			if (!unwrap(inner)) {
				text += "None";
				return true;
			}
			text += "Some(";
			return add(inner, true) && close(")");
		}
		if (is_array(a) || is_table(a)) {
			// A container that is in itself ends there.
			if (path.size() > MAX_TEXT_DEPTH || std::find(path.begin(), path.end(), a.slot()) != path.end()) {
				return close(is_array(a) ? "[...]" : "{ ... }");
			}
			path.push_back(a.slot());
			const bool whole = is_array(a) ? items(a) : entries(a);
			path.pop_back();
			return whole;
		}
		if (!a.type) {
			return a.held == Variant::OBJECT ? object(a.slot()) : engine(a, p_inside);
		}
		return a.type->cases.empty() ? close(shown_name(*a.type)) : parts(a);
	}

private:
	bool close(const String &p_end) {
		text += p_end;
		return true;
	}

	bool items(const Node &a) {
		const Array now = static_cast<const Array *>(a.at)->duplicate(false);
		Node copy = a;
		copy.at = &now;
		const Items items(copy);
		text += "[";
		for (int64_t i = 0; i < items.size; i++) {
			text += i ? ", " : "";
			if (!add(items[i], true)) {
				return false;
			}
		}
		return close("]");
	}

	bool entries(const Node &a) {
		const Entries entries(a);
		text += "{ ";
		for (int64_t i = 0; i < entries.size; i++) {
			text += i ? ", " : "";
			if (!add(entries.key(i), true) || !close(": ") || !add(entries.value(i), true)) {
				return false;
			}
		}
		return close(" }");
	}

	// Never in a Variant: an object that is being destroyed refuses its hold (spec §4.2.2 point 2).
	bool object(uint64_t p_id) {
		Object *held = p_id ? ObjectDB::get_instance(p_id) : nullptr;
		if (!held) {
			return close(p_id ? "<Freed Object>" : "<Object#null>");
		}
		const std::optional<Or<String>> own = script_text(p_id);
		fault = own ? own->fault : 0;
		return !fault && close(own ? own->value : held->to_string());
	}

	bool engine(const Node &a, bool p_inside) {
		if (a.held == Variant::NIL) {
			return close("<null>");
		}
		Variant value;
		if (a.held == Variant::BOOL) {
			value = truth(a);
		} else {
			native(a.held).to_variant(value._native_ptr(), const_cast<void *>(a.at));
		}
		if (p_inside && (is_text(a.held) || a.held == Variant::NODE_PATH)) {
			// As the engine shows a text in an array (core/variant/variant.cpp:1590-1609; 6b1d992).
			text += a.held == Variant::STRING ? "\"" : (a.held == Variant::STRING_NAME ? "&\"" : "^\"");
			return close(value.stringify().c_escape() + "\"");
		}
		return close(value.stringify());
	}

	bool parts(const Node &a) {
		const Type &type = *a.type;
		const auto &now = type.case_of(a.slots());
		// A record without a name has none to show, and the cases of the
		// language's own enums stand alone: Some(1), Ok(1).
		const bool own = library::is_option(type) || type.name == "Result" || type.name == "Settled";
		const String name = own ? String() : shown_name(type);
		text += name;
		if (type.kind == ValueKind::SUM) {
			text += (name.is_empty() ? "" : ".") + utf8(now.tag);
			if (now.parts.empty()) {
				return true;
			}
		}
		text += "(";
		const int64_t start = text.length();
		for (const auto &part : now.parts) {
			text += text.length() > start ? ", " : "";
			text += part.name.empty() ? String() : utf8(part.name) + String(" = ");
			if (!add(node_of(*part.type, a.slots() + part.offset), true)) {
				return false;
			}
		}
		return close(")");
	}
};

struct Part {
	Node node;
	std::shared_ptr<const library::Entries> of;
};

void each_part(std::vector<Part> p_open, const std::function<void(const Node &)> &p_visit) {
	std::set<Slot> seen;
	while (!p_open.empty()) {
		auto [now, of] = p_open.back();
		p_open.pop_back();
		bool some = true;
		while (some && depth(now)) {
			some = unwrap(now);
		}
		const bool function = now.type && now.type->kind == ValueKind::FUNC;
		if (!some || ((function || is_array(now) || is_table(now)) && !seen.insert(now.slot()).second)) {
			continue;
		}
		if (is_array(now)) {
			const Items items(now);
			for (int64_t i = 0; i < items.size; i++) {
				p_open.push_back({ items[i], of });
			}
		} else if (is_table(now)) {
			const Entries entries(now);
			for (int64_t i = 0; i < entries.size; i++) {
				p_open.push_back({ entries.key(i), entries.entries });
				p_open.push_back({ entries.value(i), entries.entries });
			}
		} else if (now.type && !now.type->cases.empty()) {
			for (const auto &part : now.type->case_of(now.slots()).parts) {
				p_open.push_back({ node_of(*part.type, now.slots() + part.offset), of });
			}
		} else if (const std::optional<Lent> own = !now.type && now.held == Variant::CALLABLE ? function_in(lent<Callable>(now.slots())) : std::nullopt) {
			p_open.push_back({ node_of(own->type, own->at), of });
		} else {
			p_visit(now);
			if (function && exec::function_of(now.slot()).site->kind == exec::FunctionSite::CLOSURE) {
				const exec::Function &closure = exec::function_of(now.slot());
				const Slot *at = closure.bound.data();
				for (const Type *type : closure.site->bound) {
					p_open.push_back({ node_of(*type, at), nullptr });
					at += type->width;
				}
			}
		}
	}
}

} // namespace

Or<String> text_of(const Node &a) {
	Writer all;
	return all.add(a, false) ? Or<String>(all.text) : Or<String>::raised(all.fault);
}

void each_part(const Node &a, const std::function<void(const Node &)> &p_visit) {
	each_part(std::vector<Part>{ { a, nullptr } }, p_visit);
}

} // namespace petrichor::library
