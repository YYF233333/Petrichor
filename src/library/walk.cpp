#include "library/walk.h"

#include "exec/function.h"
#include "ops/prims.gen.h"

#include <godot_cpp/core/object.hpp>
#include <godot_cpp/templates/hashfuncs.hpp>

#include <algorithm>
#include <cmath>
#include <deque>
#include <functional>
#include <map>
#include <memory>
#include <set>
#include <tuple>
#include <unordered_map>
#include <unordered_set>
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

int depth(const Node &a, bool p_count_variant = false) {
	int n = a.levels;
	const Type *t = a.type;
	while (t && library::is_option(*t)) {
		n++;
		t = t->args[0];
	}
	return n + (p_count_variant && (t ? t->kind == ValueKind::ENGINE && t->engine == Variant::NIL : a.dynamic));
}

// Takes the node out of its outermost Some; false for None. A T? in slots has
// a tag. In a container of the engine None is the empty value.
bool unwrap(Node &r_node) {
	if (r_node.levels) {
		r_node.levels--;
		return !r_node.is_empty();
	}
	if (!r_node.type) {
		return !r_node.is_empty();
	}
	const auto &now = r_node.type->case_of(r_node.slots());
	if (now.parts.empty()) {
		return false;
	}
	r_node = node_of(*now.parts[0].type, r_node.data() + now.parts[0].offset);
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
	if (p_type.kind == ValueKind::FUNC && a.held == Variant::CALLABLE) {
		// By its own identity: the engine takes two functions with one target for one (spec §6.3.3 point 1).
		if (const auto own = granted_in(*static_cast<const Callable *>(a.at), p_type)) {
			return node_of(own->type, own->at);
		}
	}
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
	Node table;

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

enum class By {
	VALUE, // ==
	KEY, // One key of a dictionary.
};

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

// A pair is possible until a child disagrees. In a dictionary several
// entries can have the same key, so losing an edge need not lose a match.
struct Comparison {
	bool possible = true;
	std::vector<Comparison *> parents;
	std::vector<std::vector<Comparison *>> edges;

	bool matches() const {
		const size_t n = edges.size();
		std::vector<size_t> left(n, n), right(n, n);
		for (size_t i = 0; i < n; i++) {
			std::vector<size_t> via(n, n), open{ i };
			size_t free = n;
			while (!open.empty() && free == n) {
				const size_t a = open.back();
				open.pop_back();
				for (size_t b = 0; b < n; b++) {
					if (via[b] != n || !edges[a][b]->possible) {
						continue;
					}
					via[b] = a;
					if (right[b] == n) {
						free = b;
						break;
					}
					open.push_back(right[b]);
				}
			}
			if (free == n) {
				return false;
			}
			while (free != n) {
				const size_t a = via[free];
				right[free] = a;
				std::swap(left[a], free);
			}
		}
		return true;
	}
};

struct Work {
	Node a, b;
	By by;
	Comparison *needs;
	std::shared_ptr<const library::Entries> of_a = nullptr, of_b = nullptr;
};

// A shared container can also appear bare in the same graph. An empty
// object reads as None in Array[Node?] and as an object in Array.
using View = std::pair<Slot, uintptr_t>;

View view_of(const Node &a) {
	return { a.slot(), uintptr_t(a.type) };
}

struct Equality {
	std::map<std::tuple<View, View, By>, Comparison> pairs;
	std::deque<Comparison> choices;
	std::vector<Work> work;
	std::vector<Comparison *> lost;

	bool tables(const Node &a, const Node &b, By p_by, Comparison &p_pair) {
		const Entries x(a), y(b);
		if (x.size != y.size) {
			return false;
		}
		using Indices = std::vector<int64_t>;
		std::unordered_map<uint32_t, std::pair<Indices, Indices>> buckets;
		for (int64_t i = 0; i < x.size; i++) {
			buckets[hash_of(x.key(i))].first.push_back(i);
			buckets[hash_of(y.key(i))].second.push_back(i);
		}
		for (const auto &bucket : buckets) {
			const auto &[left, right] = bucket.second;
			if (left.size() != right.size()) {
				return false;
			}
			Comparison *match = nullptr;
			if (left.size() > 1) {
				match = &choices.emplace_back();
				match->parents.push_back(&p_pair);
			}
			for (int64_t i : left) {
				if (match) {
					match->edges.emplace_back();
				}
				for (int64_t j : right) {
					Comparison *edge = &p_pair;
					if (match) {
						edge = &choices.emplace_back();
						edge->parents.push_back(match);
						match->edges.back().push_back(edge);
					}
					work.push_back({ x.value(i), y.value(j), p_by, edge, x.entries, y.entries });
					work.push_back({ x.key(i), y.key(j), By::KEY, edge, x.entries, y.entries });
				}
			}
		}
		return true;
	}

	bool compare(Node a, Node b, By p_by, Comparison *&r_needed) {
		const int left = depth(a, p_by == By::VALUE);
		const int right = depth(b, p_by == By::VALUE);
		for (int layer = std::max(left, right); layer > 0; --layer) {
			const bool some = layer > left || unwrap(a);
			if (some != (layer > right || unwrap(b))) {
				return false;
			}
			if (!some) {
				return true;
			}
		}
		if ((is_array(a) && is_array(b)) || (is_table(a) && is_table(b))) {
			if (a.slot() == b.slot() && p_by == By::KEY) {
				return true;
			}
			auto [at, fresh] = pairs.try_emplace(std::make_tuple(view_of(a), view_of(b), p_by));
			Comparison &pair = at->second;
			pair.parents.push_back(r_needed);
			if (!fresh) {
				return pair.possible;
			}
			r_needed = &pair;
			// Beside a bare one a typed container shows what the engine has in it.
			if (!a.type != !b.type) {
				Node &typed = a.type ? a : b;
				typed.held = is_table(typed) ? Variant::DICTIONARY : Variant::ARRAY;
				typed.type = nullptr;
			}
			if (is_table(a)) {
				return tables(a, b, p_by, pair);
			}
			const Items x(a), y(b);
			if (x.size != y.size) {
				return false;
			}
			for (int64_t i = x.size; i-- > 0;) {
				work.push_back({ x[i], y[i], p_by, &pair });
			}
			return true;
		}
		if (!a.type && !b.type) {
			return equal_engine(a, b, p_by);
		}
		if (!a.type || !b.type) {
			return false;
		}
		if (a.type->cases.empty() || b.type->cases.empty()) {
			return a.type->kind == b.type->kind && same_handle(*a.type, a.slots(), b.slots());
		}
		const auto &x = a.type->case_of(a.slots());
		const auto &y = b.type->case_of(b.slots());
		if (x.tag != y.tag || x.parts.size() != y.parts.size()) {
			return false;
		}
		for (size_t i = x.parts.size(); i-- > 0;) {
			work.push_back({ node_of(*x.parts[i].type, a.data() + x.parts[i].offset), node_of(*y.parts[i].type, b.data() + y.parts[i].offset), p_by, r_needed });
		}
		return true;
	}

	void reject(Comparison *p) {
		p->possible = false;
		lost.push_back(p);
	}

	bool run(const Node &a, const Node &b, By p_by) {
		Comparison root;
		std::set<Comparison *> changed;
		work.push_back({ a, b, p_by, &root });
		while (root.possible) {
			if (!lost.empty()) {
				const Comparison *child = lost.back();
				lost.pop_back();
				for (Comparison *parent : child->parents) {
					if (!parent->possible) {
						continue;
					}
					if (parent->edges.empty()) {
						reject(parent);
					} else {
						changed.insert(parent);
					}
				}
			} else if (!work.empty()) {
				Work next = std::move(work.back());
				work.pop_back();
				if (next.needs->possible && !compare(next.a, next.b, next.by, next.needs)) {
					reject(next.needs);
				}
			} else if (!changed.empty()) {
				Comparison *match = *changed.begin();
				changed.erase(changed.begin());
				if (!match->matches()) {
					reject(match);
				}
			} else {
				return true;
			}
		}
		return false;
	}
};

} // namespace

bool equal(const Node &a, const Node &b) {
	return Equality().run(a, b, By::VALUE);
}

bool same_key(const Node &a, const Node &b) {
	return Equality().run(a, b, By::KEY);
}

namespace {

uint32_t leaf_hash(const Node &a) {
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
	return a.type->kind == ValueKind::FUNC ? hash_one_uint64(exec::hash_function(a.slot())) : hash_one_uint64(a.slot());
}

struct HashFrame {
	Node node;
	std::optional<Entries> table;
	const exec::Case *fields = nullptr;
	size_t index = 0;
	size_t count;
	uint32_t hash;
	uint32_t key = 0;
	bool endless = false;

	explicit HashFrame(const Node &p_node) :
			node(p_node) {
		if (is_array(node)) {
			count = size_t(Items(node).size);
			hash = hash_murmur3_one_32(uint32_t(count), Variant::ARRAY);
		} else if (is_table(node)) {
			table.emplace(node);
			count = size_t(table->size) * 2;
			hash = uint32_t(table->size);
		} else {
			fields = &node.type->case_of(node.slots());
			count = fields->parts.size();
			hash = hash_murmur3_one_32(uint32_t(fields - node.type->cases.data()));
		}
	}

	Node child() const {
		if (table) {
			return index % 2 ? table->value(index / 2) : table->key(index / 2);
		}
		if (fields) {
			const auto &part = fields->parts[index];
			return node_of(*part.type, node.data() + part.offset);
		}
		return Items(node)[index];
	}

	void add(std::optional<uint32_t> p_child) {
		endless |= !p_child;
		const uint32_t value = p_child.value_or(0);
		if (!table) {
			hash = hash_murmur3_one_32(value, hash);
		} else if (index % 2) {
			hash += hash_murmur3_one_32(key, value);
		} else {
			key = value;
		}
		index++;
	}

	uint32_t finish() const {
		return table ? hash_murmur3_one_32(hash, Variant::DICTIONARY) : hash_fmix32(hash);
	}
};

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
			if (is_packed(a.held)) {
				return packed_less(a.held, a.at, b.at);
			}
			return native(a.held).less && by_engine(native(a.held).less, a, b);
	}
}

} // namespace

uint32_t hash_of(const Node &a) {
	// A finite subtree contributes its full hash. At every node that can
	// reach a cycle, label all infinite children alike. Bisimilar roots
	// have the same set of these labels, even with different unrollings
	// or sharing (§4.4.3). The table still checks the complete key.
	std::map<View, std::optional<uint32_t>> containers;
	std::unordered_set<uint32_t> labels;
	uint32_t sum = 0;
	std::vector<HashFrame> stack;
	Node node = a;
	for (;;) {
		bool some = true;
		while (some && depth(node)) {
			some = unwrap(node);
		}
		if (some && (is_array(node) || is_table(node))) {
			const auto [at, fresh] = containers.try_emplace(view_of(node));
			if (fresh) {
				stack.emplace_back(node);
			} else {
				stack.back().add(at->second);
			}
		} else if (some && node.type && !node.type->cases.empty()) {
			stack.emplace_back(node);
		} else {
			const uint32_t value = some ? leaf_hash(node) : 0;
			if (stack.empty()) {
				return value;
			}
			stack.back().add(value);
		}
		while (stack.back().index == stack.back().count) {
			const HashFrame &top = stack.back();
			const uint32_t result = top.finish();
			std::optional<uint32_t> finite;
			if (top.endless) {
				if (labels.insert(result).second) {
					sum += result;
				}
			} else {
				finite = result;
				if (!top.fields) {
					containers.at(view_of(top.node)) = result;
				}
			}
			if (stack.size() == 1) {
				return top.endless ? hash_murmur3_one_32(result, sum) : result;
			}
			stack.pop_back();
			stack.back().add(finite);
		}
		node = stack.back().child();
	}
}

// In declaration order, stopping at the first unequal leaf. A container
// can lead back to a pair on the path: equality decides that pair as a whole.
Order less(const Node &p_a, const Node &p_b) {
	Node a = p_a, b = p_b;
	std::set<std::pair<Slot, Slot>> open;
	std::vector<std::pair<Node, Node>> later;
	const auto order = [](bool p_less) { return p_less ? Order::LESS : Order::NOT_LESS; };
	for (;;) {
		bool some = true;
		while (some && depth(a)) {
			some = unwrap(a);
			if (some != unwrap(b)) {
				return order(!some);
			}
		}
		if (some && is_array(a) && is_array(b)) {
			if (!library::equal(a, b)) {
				if (!open.insert({ a.slot(), b.slot() }).second) {
					return Order::ENDLESS;
				}
				const Items x(a), y(b);
				int64_t i = 0;
				while (i < x.size && i < y.size && library::equal(x[i], y[i])) {
					i++;
				}
				if (i == x.size || i == y.size) {
					return order(x.size < y.size);
				}
				const Node u = x[i], v = y[i];
				a = u;
				b = v;
				continue;
			}
		} else if (some && !a.type && !b.type) {
			if (!equal_engine(a, b, By::VALUE)) {
				return order(less_engine(a, b));
			}
		} else if (some && a.type && b.type && !a.type->cases.empty() && !b.type->cases.empty()) {
			const auto &x = a.type->case_of(a.slots());
			const auto &y = b.type->case_of(b.slots());
			if (x.tag != y.tag) {
				return order(&x - a.type->cases.data() < &y - b.type->cases.data());
			}
			for (size_t i = x.parts.size(); i-- > 0;) {
				later.emplace_back(node_of(*x.parts[i].type, a.data() + x.parts[i].offset), node_of(*y.parts[i].type, b.data() + y.parts[i].offset));
			}
		} else if (some && !library::equal(a, b)) {
			return Order::NOT_LESS;
		}
		if (later.empty()) {
			return Order::NOT_LESS;
		}
		std::tie(a, b) = later.back();
		later.pop_back();
	}
}

namespace {

// The name that the source gives the type: the last one of Core-E's, `Hit` of
// `script.Player.Hit`. Empty of the first enum without a name, which is
// `script.Player.enum._0` (lean/Front/Naming.lean). A function shows its type.
String shown_name(const Type &p_type) {
	if (p_type.kind == ValueKind::FUNC) {
		return utf8(display_type(p_type));
	}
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
			if (std::find(path.begin(), path.end(), a.slot()) != path.end()) {
				return close("...");
			}
			if (path.size() > MAX_TEXT_DEPTH) {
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

	bool parts(Node a) {
		struct Pending {
			const exec::Case *form;
			const Slot *data;
			size_t index;
		};
		std::vector<Pending> stack;
		for (;;) {
			if (a.type && !a.type->cases.empty() && !a.levels) {
				const Type &type = *a.type;
				const auto &now = type.case_of(a.slots());
				const bool own = library::is_option(type) || type.name == "Result" || type.name == "Settled";
				if (!own && !type.name.empty()) {
					text += shown_name(type);
					if (type.kind == ValueKind::SUM) {
						text += ".";
					}
				}
				if (type.kind == ValueKind::SUM) {
					text += utf8(now.tag);
				}
				if (!now.parts.empty() || type.kind == ValueKind::TUPLE) {
					text += "(";
					stack.push_back({ &now, a.data(), 0 });
				}
			} else if (!add(a, true)) {
				return false;
			}
			while (!stack.empty() && stack.back().index == stack.back().form->parts.size()) {
				text += ")";
				stack.pop_back();
			}
			if (stack.empty()) {
				return true;
			}
			Pending &p = stack.back();
			if (p.index) {
				text += ", ";
			}
			const auto &part = p.form->parts[p.index++];
			if (!part.name.empty()) {
				text += utf8(part.name);
				text += " = ";
			}
			a = node_of(*part.type, p.data + part.offset);
		}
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
				p_open.push_back({ node_of(*part.type, now.data() + part.offset), of });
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
