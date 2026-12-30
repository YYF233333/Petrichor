#include "exec/function.h"
#include "library/hold.h"
#include "library/item.h"
#include "library/rows.gen.h"

#include <algorithm>
#include <utility>

// The rows on arrays: array.* of src/ops/library.e. The functions that are
// made of them (array.map, array.sort...) are Core-E.

using namespace godot;

namespace petrichor::library {

namespace {

const Variant &item(const Array &p_array, int64_t p_index) {
	return *static_cast<const Variant *>(gdextension_interface::array_operator_index_const(&p_array, p_index));
}

Variant &item(Array &r_array, int64_t p_index) {
	return *static_cast<Variant *>(gdextension_interface::array_operator_index(&r_array, p_index));
}

// The items of an array may be read and changed through each reference to it.
Array &shared(const List &p_list) {
	return const_cast<Array &>(p_list.shared());
}

void insert(Array &r_array, int64_t p_index, Variant &&p_value) {
	if (is_gone(p_value) || (r_array.get_typed_builtin() == Variant::OBJECT && type_of(p_value) == Variant::OBJECT)) {
		// Bypass ContainerTypeValidate for freed or script-changed objects (spec §4.2.2, §6.1.2).
		r_array.insert(p_index, Variant());
		std::swap(item(r_array, p_index), p_value);
	} else if (p_index == r_array.size()) {
		r_array.push_back(p_value);
	} else {
		r_array.insert(p_index, p_value);
	}
}

} // namespace

Array new_array(const Type &p_item) {
	Array made;
	if (const Tag tag = tag_of(p_item); tag.type != Variant::NIL) {
		made.set_typed(uint32_t(tag.type), tag.class_name, tag.script);
	}
	return made;
}

int64_t rows::array_size(const Type &, List a0) {
	return a0.shared().size();
}

bool rows::array_writable(const Type &, List a0) {
	return !a0.shared().is_read_only();
}

// The program has checked the index just before.
bool rows::array_at(const Type &T, List a0, int64_t a1, Slot *r0) {
	return lend_element(T, item(a0.shared(), a1), r0);
}

Or<Variant> rows::array_variant(List a0, int64_t a1) {
	Variant value = item(a0.shared(), a1);
	if (a0.shared().is_read_only() && !hand_out(value)) {
		return FaultKind::HoldRefused;
	}
	return value;
}

bool rows::array_at_swap(const Type &T, List a0, int64_t a1, const Slot *p_new, Slot *r_old) {
	Variant made = p_new ? into_element(Owned(T, p_new)) : Variant();
	std::swap(made, item(shared(a0), a1));
	// Where others have put something else there, it goes here.
	return take_element(T, made, r_old);
}

// find_children keeps the Node label on its result (§6.2, Godot 6b1d992 scene/main/node.cpp:2036-2068).
Or<Container> rows::array_filtered(const Type &, const Type &C, Owned p_nodes) {
	const Array &nodes = lent<Array>(p_nodes.lend().at);
	for (int64_t i = 0; i < nodes.size(); i++) {
		Slot slots[MAX_NATIVE_WIDTH];
		const Variant &value = item(nodes, i);
		if (!lend_item(C, value, slots)) {
			return FaultKind::ElementType;
		}
	}
	Container result;
	p_nodes.into(&result.handle);
	return result;
}

Container rows::array_new(const Type &T) {
	return new_array(T);
}

Or<Container> rows::array_of(const Type &T, Owned a0) {
	Array out = new_array(T);
	Slot raw = 0;
	if (exec::Seg *seg = exec::seg_of(*a0.lend().at)) {
		const uint32_t w = T.width;
		for (size_t i = 0; i < seg->count; i++) {
			if (const FaultKind fault = check_item({ T, seg->slots.data() + i * w }); fault != FaultKind::NONE) {
				if (!seg->sites.empty() && seg->sites[i]) {
					const exec::Place *p = seg->sites[i].get();
					return Or<Container>::raised(exec::this_thread().raise(fault_slot(fault), { p->image->hold(), p, {} }));
				}
				return fault;
			}
		}
		a0.into(&raw);
		for (size_t i = 0; i < seg->count; i++) {
			insert(out, out.size(), into_element(Owned(T, seg->slots.data() + i * w)));
		}
		delete seg;
	}
	return Container(std::move(out));
}

void rows::array_rest(const Type &T, List a0, int64_t a1, Slot *r0) {
	const Array &array = a0.shared();
	const int64_t start = a1 < 0 ? 0 : a1;
	if (start >= array.size()) {
		*r0 = 0;
		return;
	}
	const size_t count = size_t(array.size() - start);
	const uint32_t w = T.width;
	auto *seg = new exec::Seg{ &T, count, std::vector<Slot>(count * w) };
	for (size_t i = 0; i < count; i++) {
		Variant copy = item(array, start + int64_t(i));
		take_element(T, copy, seg->slots.data() + i * w);
	}
	*r0 = Slot(uintptr_t(seg));
}

// An override can take a leading argument as a fixed parameter. Only the
// values left in the segment at array.of enter a shared array (§4.1.1).
void rows::seg_located(const Type &, Owned a0, Owned a1, Slot *r0) {
	a0.into(r0);
	exec::Seg *seg = exec::seg_of(*r0);
	const exec::Seg *places = exec::seg_of(*a1.lend().at);
	if (seg && places && seg->count == places->count) {
		seg->sites.resize(seg->count);
		for (size_t i = 0; i < seg->count; i++) {
			if (const exec::Place *p = exec::Place::from(places->slots[i])) {
				seg->sites[i] = std::shared_ptr<const exec::Place>(p->image->hold(), p);
			}
		}
	}
}

void rows::seg_join(const Type &, Owned a0, Owned a1, Slot *r0) {
	Slot s0 = 0, s1 = 0;
	a0.into(&s0);
	a1.into(&s1);
	exec::Seg *first = exec::seg_of(s0), *second = exec::seg_of(s1);
	if (!first) {
		*r0 = s1;
		return;
	}
	if (!second) {
		*r0 = s0;
		return;
	}
	if (!first->sites.empty() || !second->sites.empty()) {
		first->sites.resize(first->count);
		first->sites.insert(first->sites.end(), second->sites.begin(), second->sites.end());
		first->sites.resize(first->count + second->count);
	}
	first->count += second->count;
	first->slots.insert(first->slots.end(), second->slots.begin(), second->slots.end());
	delete second;
	*r0 = s0;
}

void rows::seg_pop(const Type &T, Owned a0, OptionOut out) {
	Slot raw = 0;
	a0.into(&raw);
	exec::Seg *seg = exec::seg_of(raw);
	if (!seg || seg->count == 0) {
		delete seg;
		out.set(false);
		return;
	}
	const uint32_t w = T.width;
	const auto &pair = out.type.args[0]->cases[0].parts;
	if (w) {
		std::copy_n(seg->slots.data(), w, out.slots + pair[0].offset);
	}
	Slot tail = 0;
	if (seg->count > 1) {
		seg->count -= 1;
		if (!seg->sites.empty()) {
			seg->sites.erase(seg->sites.begin());
		}
		if (w) {
			seg->slots.erase(seg->slots.begin(), seg->slots.begin() + ptrdiff_t(w));
		}
		tail = raw;
	} else {
		delete seg;
	}
	out.slots[pair[1].offset] = tail;
	out.set(true);
}

FaultKind rows::array_push(const Type &T, List a0, Owned a1) {
	return array_insert(T, a0, a0.shared().size(), std::move(a1));
}

// A storage swap cannot reject the new item. Check it here, using the
// actual tag for a bare array (§6.1.2 point 2).
FaultKind rows::array_admit(const Type &T, List a0, Owned a1, Slot *r0) {
	if (T.kind != exec::ValueKind::ENGINE || T.engine != Variant::NIL) {
		if (const FaultKind fault = check_item(a1.lend()); fault != FaultKind::NONE) {
			return fault;
		}
		a1.into(r0);
		return FaultKind::NONE;
	}
	const Array &array = a0.shared();
	Tag tag;
	tag.type = array.get_typed_builtin();
	if (tag.type == Variant::NIL) {
		a1.into(r0);
		return FaultKind::NONE;
	}
	if (tag.type == Variant::OBJECT) {
		tag.class_name = array.get_typed_class_name();
		tag.script = array.get_typed_script();
	}
	Variant value = into_element(std::move(a1));
	return receive(tag, value) && take_element(T, value, r0) ? FaultKind::NONE : FaultKind::ElementType;
}

FaultKind rows::array_insert(const Type &, List a0, int64_t a1, Owned a2) {
	if (const FaultKind fault = check_item(a2.lend()); fault != FaultKind::NONE) {
		return fault;
	}
	insert(shared(a0), a1, into_element(std::move(a2)));
	return FaultKind::NONE;
}

FaultKind rows::array_copy_at(const Type &T, List a0, List a1, int64_t a2) {
	Variant value = item(a1.shared(), a2);
	if (const auto boxed = boxed_item(value)) {
		std::vector<Slot> slots(std::max(1u, T.width));
		if (!copy_value(T, boxed->at, slots.data())) {
			return FaultKind::HoldRefused;
		}
		value = into_element(Owned(T, slots.data()));
	}
	if (a1.shared().is_read_only() && !hand_out(value)) {
		return FaultKind::HoldRefused;
	}
	insert(shared(a0), shared(a0).size(), std::move(value));
	return FaultKind::NONE;
}

FaultKind rows::array_remove(const Type &T, List a0, int64_t a1, Slot *r0) {
	Array &array = shared(a0);
	// The item is known to fit before anything changes (spec §4.5.1).
	if (!lend_element(T, item(array, a1), r0)) {
		return FaultKind::ElementType;
	}
	take_element(T, item(array, a1), r0);
	array.remove_at(a1);
	return FaultKind::NONE;
}

Container rows::array_swap_all(const Type &, List a0, Owned a1) {
	Array &array = shared(a0);
	Array old = array.duplicate(false);
	array.assign(lent<Array>(a1.lend().at));
	return old;
}

Or<Container> rows::array_duplicate(const Type &, List a0) {
	Array copy = a0.shared().duplicate(false);
	if (a0.shared().is_read_only()) {
		for (int64_t i = 0; i < copy.size(); i++) {
			if (!hand_out(item(copy, i))) {
				return FaultKind::HoldRefused;
			}
		}
	}
	return Container(std::move(copy));
}

// For what the engine does with an array whatever its items are. container.bare hands the items out.
Array rows::array_raw(const Type &, Owned a0) {
	return lent<Array>(a0.lend().at);
}

void rows::array_freeze(const Type &, List a0) {
	shared(a0).make_read_only();
}

} // namespace petrichor::library
