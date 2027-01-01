#include "library/walk.h"

#include "exec/function.h"
#include "ops/prims.gen.h"

#include <godot_cpp/core/object.hpp>
#include <godot_cpp/templates/hashfuncs.hpp>

#include <algorithm>
#include <cmath>
#include <functional>
#include <memory>
#include <set>
#include <unordered_map>
#include <utility>
#include <vector>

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

constexpr size_t MAX_COMPARE_DEPTH = 128;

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
		if (const auto own = granted_in(*static_cast<const Callable *>(a.at), p_type)) {
			return node_of(own->type, own->at);
		}
	}
	if (p_type.kind == ValueKind::ARRAY || p_type.kind == ValueKind::DICTIONARY) {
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
	const std::shared_ptr<const library::Entries> entries;
	const int64_t size;

	explicit Entries(const Node &p_table) :
			table(p_table), entries(std::make_shared<const library::Entries>(*static_cast<const Dictionary *>(p_table.at))), size(entries->size) {}

	Node key(int64_t p_index) const {
		return table.type ? item_node(*table.type->args[0], entries->key(p_index)) : node_of(entries->key(p_index));
	}
	Node value(int64_t p_index) const {
		return table.type ? item_node(*table.type->args[1], entries->value(p_index)) : node_of(entries->value(p_index));
	}
};

enum class By {
	VALUE,
	KEY,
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
		case Variant::OBJECT:
			return a.slot() == b.slot();
		case Variant::FLOAT:
			return equal_floats(float_of(a.slot()), float_of(b.slot()), p_by);
		default:
			break;
	}
	if (by_engine(native(a.held).equal, a, b)) {
		return true;
	}
	if (p_by == By::KEY) {
		Variant x, y;
		native(a.held).to_variant(x._native_ptr(), const_cast<void *>(a.at));
		native(b.held).to_variant(y._native_ptr(), const_cast<void *>(b.at));
		return gdextension_interface::variant_hash_compare(x._native_ptr(), y._native_ptr());
	}
	return false;
}

Or<bool> compare_nodes(const Node &p_a, const Node &p_b, By p_by, size_t p_depth);

Or<bool> compare_tables(const Node &a, const Node &b, By p_by, size_t p_depth) {
	const Entries x(a), y(b);
	if (x.size != y.size) {
		return false;
	}
	std::unordered_map<uint32_t, std::vector<int64_t>> buckets;
	for (int64_t j = 0; j < y.size; j++) {
		buckets[hash_of(y.key(j))].push_back(j);
	}
	std::vector<bool> used(size_t(y.size), false);
	for (int64_t i = 0; i < x.size; i++) {
		const auto found = buckets.find(hash_of(x.key(i)));
		if (found == buckets.end()) {
			return false;
		}
		bool matched = false;
		for (int64_t j : found->second) {
			if (used[size_t(j)]) {
				continue;
			}
			const Or<bool> same = compare_nodes(x.key(i), y.key(j), By::KEY, p_depth);
			if (same.fault) {
				return same;
			}
			if (!same.value) {
				continue;
			}
			const Or<bool> eq = compare_nodes(x.value(i), y.value(j), p_by, p_depth);
			if (eq.fault) {
				return eq;
			}
			if (!eq.value) {
				continue;
			}
			used[size_t(j)] = true;
			matched = true;
			break;
		}
		if (!matched) {
			return false;
		}
	}
	return true;
}

Or<bool> compare_nodes(const Node &p_a, const Node &p_b, By p_by, size_t p_depth) {
	struct Work {
		Node a, b;
		By by;
		size_t depth;
	};
	std::vector<Work> work{ { p_a, p_b, p_by, p_depth } };
	while (!work.empty()) {
		Work now = work.back();
		work.pop_back();
		Node a = now.a, b = now.b;
		const By by = now.by;
		const size_t d = now.depth;
		const int left = depth(a, by == By::VALUE);
		const int right = depth(b, by == By::VALUE);
		bool stopped = false;
		for (int layer = std::max(left, right); layer > 0; --layer) {
			const bool some = layer > left || unwrap(a);
			if (some != (layer > right || unwrap(b))) {
				return false;
			}
			if (!some) {
				stopped = true;
				break;
			}
		}
		if (stopped) {
			continue;
		}
		if ((is_array(a) && is_array(b)) || (is_table(a) && is_table(b))) {
			if (a.slot() == b.slot() && a.type == b.type && by == By::KEY) {
				continue;
			}
			if (d >= MAX_COMPARE_DEPTH) {
				return FaultKind::CyclicOrder;
			}
			if (!a.type != !b.type) {
				Node &typed = a.type ? a : b;
				typed.held = is_table(typed) ? Variant::DICTIONARY : Variant::ARRAY;
				typed.type = nullptr;
			}
			if (is_table(a)) {
				const Or<bool> matched = compare_tables(a, b, by, d + 1);
				if (matched.fault || !matched.value) {
					return matched;
				}
				continue;
			}
			const Items x(a), y(b);
			if (x.size != y.size) {
				return false;
			}
			for (int64_t i = x.size; i-- > 0;) {
				work.push_back({ x[i], y[i], by, d + 1 });
			}
			continue;
		}
		if (!a.type && !b.type) {
			if (!equal_engine(a, b, by)) {
				return false;
			}
			continue;
		}
		if (!a.type || !b.type) {
			return false;
		}
		if (a.type->cases.empty() || b.type->cases.empty()) {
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
			work.push_back({ node_of(*x.parts[i].type, a.data() + x.parts[i].offset), node_of(*y.parts[i].type, b.data() + y.parts[i].offset), by, d });
		}
	}
	return true;
}

} // namespace

Or<bool> equal(const Node &a, const Node &b) {
	return compare_nodes(a, b, By::VALUE, 0);
}

Or<bool> same_key(const Node &a, const Node &b) {
	return compare_nodes(a, b, By::KEY, 0);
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
	bool container = false;

	explicit HashFrame(const Node &p_node) :
			node(p_node) {
		if (is_array(node)) {
			container = true;
			count = size_t(Items(node).size);
			hash = hash_murmur3_one_32(uint32_t(count), Variant::ARRAY);
		} else if (is_table(node)) {
			container = true;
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

	void add(uint32_t p_child) {
		if (!table) {
			hash = hash_murmur3_one_32(p_child, hash);
		} else if (index % 2) {
			hash += hash_murmur3_one_32(key, p_child);
		} else {
			key = p_child;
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
	std::vector<HashFrame> stack;
	size_t container_depth = 0;
	Node node = a;
	for (;;) {
		bool some = true;
		while (some && depth(node)) {
			some = unwrap(node);
		}
		if (some && (is_array(node) || is_table(node))) {
			if (container_depth >= MAX_COMPARE_DEPTH) {
				if (stack.empty()) {
					return 0;
				}
				stack.back().add(0);
			} else {
				container_depth++;
				stack.emplace_back(node);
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
			const uint32_t result = stack.back().finish();
			if (stack.back().container) {
				container_depth--;
			}
			if (stack.size() == 1) {
				return result;
			}
			stack.pop_back();
			stack.back().add(result);
		}
		node = stack.back().child();
	}
}

Order less(const Node &p_a, const Node &p_b) {
	struct Frame {
		Node a, b;
		size_t depth;
	};
	Node a = p_a, b = p_b;
	size_t d = 0;
	std::vector<Frame> later;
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
			if (d >= MAX_COMPARE_DEPTH) {
				return Order::ENDLESS;
			}
			const Items x(a), y(b);
			int64_t i = 0;
			while (i < x.size && i < y.size) {
				const Or<bool> eq = compare_nodes(x[i], y[i], By::VALUE, d + 1);
				if (eq.fault) {
					return Order::ENDLESS;
				}
				if (!eq.value) {
					break;
				}
				i++;
			}
			if (i < x.size && i < y.size) {
				const Node u = x[i], v = y[i];
				a = u;
				b = v;
				d++;
				continue;
			}
			if (x.size != y.size) {
				return order(x.size < y.size);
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
				later.push_back({ node_of(*x.parts[i].type, a.data() + x.parts[i].offset), node_of(*y.parts[i].type, b.data() + y.parts[i].offset), d });
			}
		} else if (some) {
			const Or<bool> eq = compare_nodes(a, b, By::VALUE, d);
			if (eq.fault) {
				return Order::ENDLESS;
			}
			if (!eq.value) {
				return Order::NOT_LESS;
			}
		}
		if (later.empty()) {
			return Order::NOT_LESS;
		}
		const Frame next = later.back();
		later.pop_back();
		a = next.a;
		b = next.b;
		d = next.depth;
	}
}

namespace {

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

constexpr size_t MAX_TEXT_DEPTH = 100;

struct Writer {
	String text;
	Slot fault = 0;
	std::vector<Slot> path;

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
