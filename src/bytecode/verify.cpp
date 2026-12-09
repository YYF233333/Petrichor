#include "bytecode/module.h"
#include "bytecode/opcodes.h"

#include <algorithm>
#include <cstring>
#include <type_traits>
#include <unordered_map>

namespace petrichor::bytecode {

namespace {

// Larger frames or instances are not something the compiler writes; the limit
// keeps a corrupt size from becoming a huge allocation.
constexpr uint32_t MAX_STORAGE = 1u << 20;
// Variant::OP_MAX.
constexpr uint8_t OPERATOR_COUNT = 25;

bool is_type(uint32_t p_word) {
	return p_word < uint32_t(ValueType::Count) && p_word != uint32_t(ValueType::Void);
}

// Values the engine reads and writes in their own layout: everything except
// Object, which a slot holds in a Variant, Variant itself and Task, which is
// the runtime's.
bool is_native(ValueType p_type) {
	return p_type != ValueType::Void && p_type != ValueType::Object && p_type != ValueType::Variant && p_type < ValueType::Variant;
}

// What a typed array can hold.
bool is_element(ValueType p_type) {
	return p_type == ValueType::Object || p_type == ValueType::Task || is_native(p_type);
}

// The element that SET_INDEX writes, besides a container's: a packed array's,
// or a part of a value of a fixed size; Void for other values.
ValueType written_element(ValueType p_type) {
	return packed_element(p_type) != ValueType::Void ? packed_element(p_type) : fixed_element(p_type);
}

// What SET_INDEX writes to.
bool is_indexable(ValueType p_type) {
	return p_type == ValueType::Array || p_type == ValueType::Dictionary || written_element(p_type) != ValueType::Void;
}

// The elements that GET_INDEX reads, besides a container's: those SET_INDEX
// writes, or a String's characters, each a String; Void for other values.
ValueType read_element(ValueType p_type) {
	return p_type == ValueType::String ? ValueType::String : written_element(p_type);
}

// Laid out as Result[T, E] is: two variants of one field each.
bool is_result(const TypeDesc &p_type) {
	return p_type.kind == TypeKind::PayloadEnum && p_type.values.size() == 2 && p_type.values[0].value == 1 && p_type.values[1].value == 1;
}

// The types of the slots that start at each offset: a struct and its first
// field start at the same one.
using Slots = std::unordered_map<uint32_t, std::vector<uint32_t>>;

class Verifier {
	const Module &module;
	std::string &error;

	// The function being checked: the slots of its frame and of the instance,
	// and instruction starts.
	const Function *function = nullptr;
	Slots frame;
	Slots instance;
	Slots statics; // Of the static variables that are not @late.
	std::vector<bool> starts;
	size_t at = 0;

	bool fail(const std::string &p_message) {
		error = p_message;
		if (function) {
			error = "in " + function->name + "() at " + std::to_string(at) + ": " + error;
		}
		return false;
	}

	ValueType storage(uint32_t p_type) const { return storage_of(module.types, p_type); }
	bool is_option(uint32_t p_type) const { return p_type < module.types.size() && module.types[p_type].kind == TypeKind::Option; }
	bool is_struct(uint32_t p_type) const { return has_fields(module.types, p_type); }
	// A type of the table that values have.
	bool has_values(uint32_t p_type) const { return is_option(p_type) || is_struct(p_type) || (p_type < module.types.size() && is_type(uint32_t(storage(p_type)))); }
	// No value: the result of a function that gives none.
	bool is_void(uint32_t p_type) const { return p_type >= module.types.size() || (module.types[p_type].kind == TypeKind::Value && module.types[p_type].value == ValueType::Void); }
	bool same_layout(uint32_t p_a, uint32_t p_b) const { return layout_key(module.types, p_a) == layout_key(module.types, p_b); }
	bool is_boxed(uint32_t p_type) const { return bytecode::is_boxed(module.types, p_type); }
	// What a typed container can keep: Variant keeps a side untyped (spec §3.13).
	bool kept(uint32_t p_type) const { return is_element(storage(p_type)) || storage(p_type) == ValueType::Variant || is_boxed(p_type); }

	// The type as an error names it.
	std::string type_name(uint32_t p_type) const {
		if (p_type >= module.types.size()) {
			return "?";
		}
		const TypeDesc &type = module.types[p_type];
		switch (type.kind) {
			case TypeKind::Object:
				return type.object.name;
			case TypeKind::Option:
				return type_name(type.element) + "?";
			case TypeKind::Array:
				return "Array[" + type_name(type.element) + "]";
			case TypeKind::Dictionary:
				return "Dictionary[" + type_name(type.key) + ", " + type_name(type.element) + "]";
			case TypeKind::Struct:
			case TypeKind::Enum:
			case TypeKind::PayloadEnum:
				return type.name.substr(type.name.rfind(':') + 1);
			default:
				return value_type_name(type.value);
		}
	}

	// The element and the key of a container, and the T of T?.
	std::vector<uint32_t> inner_types(const TypeDesc &p_type) const {
		std::vector<uint32_t> inner;
		if (p_type.kind == TypeKind::Option || p_type.kind == TypeKind::Array || p_type.kind == TypeKind::Dictionary) {
			inner.push_back(p_type.element);
		}
		if (p_type.kind == TypeKind::Dictionary) {
			inner.push_back(p_type.key);
		}
		return inner;
	}

	// Whether following elements, keys and the T of T? comes back to a type,
	// which only a field may: the type would have no end.
	bool has_cycle() const {
		std::vector<uint8_t> state(module.types.size()); // 1 while followed, 2 once done.
		std::vector<std::pair<uint32_t, size_t>> path;
		for (uint32_t root = 0; root < module.types.size(); root++) {
			if (state[root]) {
				continue;
			}
			state[root] = 1;
			path.push_back({ root, 0 });
			while (!path.empty()) {
				const uint32_t type = path.back().first;
				const std::vector<uint32_t> inner = inner_types(module.types[type]);
				if (path.back().second == inner.size()) {
					state[type] = 2;
					path.pop_back();
					continue;
				}
				const uint32_t next = inner[path.back().second++];
				if (state[next] == 1) {
					return true;
				}
				if (!state[next]) {
					state[next] = 1;
					path.push_back({ next, 0 });
				}
			}
		}
		return false;
	}

	// Each type is whole. Its fields and the T of T? come before it.
	bool types() {
		for (uint32_t i = 0; i < module.types.size(); i++) {
			const TypeDesc &type = module.types[i];
			const std::vector<uint32_t> inner = inner_types(type);
			const bool outside = std::any_of(inner.begin(), inner.end(), [&](uint32_t p_inner) { return p_inner >= module.types.size(); });
			if (type.kind >= TypeKind::Count || type.value >= ValueType::Count || outside || (type.kind == TypeKind::Option && type.element >= i)) {
				return fail("type " + std::to_string(i) + " is not a type");
			}
		}
		if (has_cycle()) {
			return fail("a type that holds itself without a field");
		}
		for (uint32_t i = 0; i < module.types.size(); i++) {
			const TypeDesc &type = module.types[i];
			if (!type.task_result.empty() && (type.kind != TypeKind::Object || type.object.name != "CoroutineTask")) {
				return fail("Task descriptor without a task handle");
			}
			if (type.kind == TypeKind::Option) {
				const ValueType inner = storage(type.element);
				// An object's T? is its nullable type, which only T?? wraps.
				const bool object = (inner == ValueType::Object || inner == ValueType::Task) && module.types[type.element].nullable;
				if (!is_native(inner) && inner != ValueType::Variant && !is_option(type.element) && !is_struct(type.element) && !object) {
					return fail("an option of no value type");
				}
			}
			if (type.kind == TypeKind::Array && !kept(type.element)) {
				return fail("an array of no element type");
			}
			if (type.kind == TypeKind::Dictionary && (!kept(type.key) || !kept(type.element))) {
				return fail("a dictionary of no key or value type");
			}
			for (const FieldDesc &field : type.fields) {
				if (!is_struct(i) || field.type >= i || !has_values(field.type)) {
					return fail("a field of type " + std::to_string(i) + " has no type");
				}
			}
			if ((type.kind == TypeKind::Enum || type.kind == TypeKind::PayloadEnum) && type.name.empty()) {
				return fail("an enum without a name");
			}
			if (!type.values.empty() && type.kind != TypeKind::Enum && type.kind != TypeKind::PayloadEnum) {
				return fail("values of type " + std::to_string(i) + ", which is no enum");
			}
			if (type.kind == TypeKind::PayloadEnum) {
				// The variant's index, then each variant's fields.
				uint64_t fields = 1;
				for (const EnumValueDesc &value : type.values) {
					fields += value.value >= 0 ? uint64_t(value.value) : uint64_t(1) << 32;
				}
				if (type.values.empty() || fields != type.fields.size() || storage(type.fields[0].type) != ValueType::Int) {
					return fail("an enum with payloads whose variants do not have its fields");
				}
			}
		}
		return true;
	}

	// The type of a slot, a member or a result.
	bool description(const Slot &p_slot, bool p_void) {
		if (p_slot.type >= module.types.size() || (!has_values(p_slot.type) && !(p_void && is_void(p_slot.type)))) {
			return fail("slot " + p_slot.name + " has no type");
		}
		return true;
	}

	// The slot and, inside a struct, the slots of its fields.
	void add_slot(Slots &r_slots, uint32_t p_offset, uint32_t p_type) {
		r_slots[p_offset].push_back(p_type);
		if (is_struct(p_type)) {
			const std::vector<uint32_t> offsets = field_offsets(module.types, p_type);
			for (size_t i = 0; i < offsets.size(); i++) {
				add_slot(r_slots, p_offset + offsets[i], module.types[p_type].fields[i].type);
			}
		}
	}

	template <typename T>
	bool layout(const std::vector<T> &p_slots, uint32_t p_size, Slots &r_slots) {
		if (p_size > MAX_STORAGE) {
			return fail("storage of " + std::to_string(p_size) + " bytes");
		}
		std::vector<std::pair<uint32_t, uint32_t>> ranges;
		for (const T &slot : p_slots) {
			if (!description(slot, false)) {
				return false;
			}
			uint64_t end = uint64_t(slot.offset) + type_size(module.types, slot.type);
			if constexpr (std::is_same_v<T, Member>) {
				end += slot.tracks_assignment() ? 8 : 0;
			}
			if (slot.offset % 8 != 0 || end > p_size) {
				return fail("slot " + slot.name + " does not fit");
			}
			ranges.push_back({ slot.offset, uint32_t(end) });
			add_slot(r_slots, slot.offset, slot.type);
		}
		std::sort(ranges.begin(), ranges.end());
		for (size_t i = 1; i < ranges.size(); i++) {
			if (ranges[i].first < ranges[i - 1].second) {
				return fail("slots overlap at " + std::to_string(ranges[i].first));
			}
		}
		return true;
	}

	/* Operands */

	// Whether some slot at the offset has a type that `p_fits`.
	template <typename Fits>
	static bool any(const Slots &p_slots, uint32_t p_offset, Fits p_fits) {
		const auto found = p_slots.find(p_offset);
		return found != p_slots.end() && std::any_of(found->second.begin(), found->second.end(), p_fits);
	}

	auto of_storage(ValueType p_type) const {
		return [this, p_type](uint32_t p_slot) { return !is_option(p_slot) && !is_struct(p_slot) && storage(p_slot) == p_type; };
	}

	auto laid_out_as(uint32_t p_type) const {
		return [this, p_type](uint32_t p_slot) { return same_layout(p_slot, p_type); };
	}

	// A slot of the engine type `p_type`, in its layout.
	bool slot(uint32_t p_offset, ValueType p_type) {
		return any(frame, p_offset, of_storage(p_type)) || fail(std::string("operand ") + std::to_string(p_offset) + " is not a slot of type " + value_type_name(p_type));
	}

	bool slot_or_none(uint32_t p_offset, ValueType p_type) {
		return p_offset == NO_SLOT || slot(p_offset, p_type);
	}

	// A slot laid out as the type `p_type` is.
	bool slot_like(uint32_t p_offset, uint32_t p_type) {
		return any(frame, p_offset, laid_out_as(p_type)) || fail(std::string("operand ") + std::to_string(p_offset) + " is not a slot of type " + type_name(p_type));
	}

	// A result slot: none for void, otherwise none or a slot of the type.
	bool result(uint32_t p_offset, uint32_t p_type) {
		if (is_void(p_type)) {
			return p_offset == NO_SLOT || fail("a void call has a result slot");
		}
		return p_offset == NO_SLOT || slot_like(p_offset, p_type);
	}

	// Slots of the same type of 8 bytes, of the frame or of the instance.
	bool same_8_byte(const Slots &p_a, uint32_t p_offset_a, const Slots &p_b, uint32_t p_offset_b, const char *p_what) {
		for (ValueType type : { ValueType::Bool, ValueType::Int, ValueType::Float }) {
			if (any(p_a, p_offset_a, of_storage(type)) && any(p_b, p_offset_b, of_storage(type))) {
				return true;
			}
		}
		return fail(p_what);
	}

	bool member(uint32_t p_offset, ValueType p_type) {
		return any(instance, p_offset, of_storage(p_type)) || fail(std::string("member operand ") + std::to_string(p_offset) + " is not a member of type " + value_type_name(p_type));
	}

	bool member_like(uint32_t p_offset, uint32_t p_type) {
		return any(instance, p_offset, laid_out_as(p_type)) || fail(std::string("member operand ") + std::to_string(p_offset) + " is not a member of type " + type_name(p_type));
	}

	// A place operand, the verify schema's 'p' (opcodes.h), of the engine type
	// `p_type`: a slot, a member, a static variable of this class that is not
	// @late, whose read LOAD_STATIC checks (spec §6.3), or a member, or a field
	// of one, of an object of a class of this language in a slot.
	bool place(uint32_t p_place, ValueType p_type) {
		const uint32_t offset = place_offset(p_place);
		switch (place_space(p_place)) {
			case Space::Frame:
				return slot(p_place, p_type);
			case Space::Self:
				return member(offset, p_type);
			case Space::Static:
				return any(statics, offset, of_storage(p_type)) || fail("place " + std::to_string(offset) + " is not a static variable of type " + value_type_name(p_type) + " that is not @late");
			case Space::Other:
				break;
		}
		if (!index(offset, function->other_members.size(), "other member")) {
			return false;
		}
		const OtherMember &other = function->other_members[offset];
		const auto scripted = [this](uint32_t p_slot) {
			const TypeDesc &type = module.types[p_slot];
			return type.kind == TypeKind::Object && !type.object.script.empty() && type.object.interface_name.empty();
		};
		if (!any(frame, other.object, scripted)) {
			return fail("operand " + std::to_string(other.object) + " is not a slot of an object of a class of this language");
		}
		if (!index(other.property, module.properties.size(), "property")) {
			return false;
		}
		Slots fields;
		add_slot(fields, 0, module.properties[other.property].type);
		if (!fields.count(other.field)) {
			return fail("field offset " + std::to_string(other.field) + " is not a field of the member");
		}
		return any(fields, other.field, of_storage(p_type)) || fail("place " + std::to_string(offset) + " is not a member of type " + value_type_name(p_type));
	}

	// A static variable of the type: of this class by its index, or of another
	// by a property, whose name the code looks up as it runs (spec §4.8).
	bool static_variable(uint32_t p_class, uint32_t p_variable, uint32_t p_type) {
		if (p_class != NO_SLOT) {
			return index(p_class, module.classes.size(), "class") && (!module.classes[p_class].script.empty() || fail("a static variable of an engine class")) && index(p_variable, module.properties.size(), "property") &&
					(same_layout(module.properties[p_variable].type, p_type) || fail("static variable " + module.properties[p_variable].name + " is not of type " + type_name(p_type)));
		}
		return index(p_variable, module.statics.size(), "static variable") && (same_layout(module.statics[p_variable].type, p_type) || fail("static variable " + module.statics[p_variable].name + " is not of type " + type_name(p_type)));
	}

	bool index(uint32_t p_index, size_t p_count, const char *p_table) {
		return p_index < p_count || fail(std::string("index ") + std::to_string(p_index) + " is outside the " + p_table + " table");
	}

	// One the compiler knows, which the instructions for scalars read.
	bool constant(uint32_t p_index, ValueType p_type) {
		if (!index(p_index, module.constants.size(), "constant")) {
			return false;
		}
		return (!is_option(module.constants[p_index].type) && storage(module.constants[p_index].type) == p_type && !module.constants[p_index].computed) || fail("the constant does not have the slot's type, or is computed");
	}

	bool constant_like(uint32_t p_index, uint32_t p_type) {
		if (!index(p_index, module.constants.size(), "constant")) {
			return false;
		}
		return same_layout(module.constants[p_index].type, p_type) || fail("the constant does not have the slot's type");
	}

	// A constant has a type of the table; a variant its index, with its fields
	// at their defaults.
	bool typed_constant(const Constant &p_constant) {
		if (p_constant.type >= module.types.size()) {
			return fail("a constant has no type");
		}
		const TypeDesc &type = module.types[p_constant.type];
		return type.kind != TypeKind::PayloadEnum || (p_constant.i >= 0 && uint64_t(p_constant.i) < type.values.size()) || fail("a constant of an enum with payloads names no variant");
	}

	// A type operand: an index into the type table, of a type a slot can hold.
	bool type_operand(uint32_t p_type) {
		return has_values(p_type) || fail("no type");
	}

	// A key or an element of a typed container, as it goes in.
	bool kept_operand(uint32_t p_offset, uint32_t p_type) {
		return is_boxed(p_type) ? slot(p_offset, ValueType::Variant) : slot_like(p_offset, p_type);
	}

	// The index of GET_INDEX and SET_INDEX: an int, or a key of the Dictionary.
	bool index_operand(uint32_t p_base, uint32_t p_index) {
		const TypeDesc &base = module.types[p_base];
		if (base.kind == TypeKind::Dictionary) {
			return kept_operand(p_index, base.key);
		}
		return slot(p_index, storage(p_base) == ValueType::Dictionary ? ValueType::Variant : ValueType::Int);
	}

	// What GET_INDEX and ITERATE read into: from a packed array or a String,
	// its element in the element's own layout, which the engine's getter writes there.
	bool element_operand(uint32_t p_base, uint32_t p_type, uint32_t p_dst) {
		const ValueType packed = read_element(storage(p_base));
		if (!type_operand(p_type) || !slot_like(p_dst, p_type)) {
			return false;
		}
		return packed == ValueType::Void || storage(p_type) == packed || fail("an element read as another type");
	}

	bool target(uint32_t p_pc) {
		return (p_pc < starts.size() && starts[p_pc]) || fail("jump to " + std::to_string(p_pc) + ", which is not an instruction");
	}

	/* Calls: target, dst, base, argc, then (type, offset) pairs */

	// Every argument names a slot of the type it states.
	bool arguments(const uint32_t *p_call) {
		const uint32_t argc = p_call[3];
		for (uint32_t i = 0; i < argc; i++) {
			const uint32_t type = p_call[4 + 2 * i];
			if (type >= module.types.size() || is_void(type) || !slot_like(p_call[5 + 2 * i], type)) {
				return fail("argument " + std::to_string(i) + " does not name a slot of its type");
			}
		}
		return true;
	}

	// The first `p_count` arguments hold their values as the parameters from
	// `p_first` on do.
	bool arguments_fit(const uint32_t *p_call, size_t p_count, const std::vector<Slot> &p_params, size_t p_first = 0) {
		for (size_t i = 0; i < p_count; i++) {
			if (!same_layout(p_call[4 + 2 * i], p_params[p_first + i].type)) {
				return fail("argument " + std::to_string(i) + " does not have the parameter's type");
			}
		}
		return true;
	}

	// Arguments passed to an engine function: Variant parameters and extra
	// vararg arguments take any value; others need exactly the parameter's
	// layout.
	// With `p_objects`, an object parameter takes an object that is no T?.
	bool engine_arguments(const uint32_t *p_call, const std::vector<ValueType> &p_params, bool p_vararg, bool p_objects = false) {
		const uint32_t argc = p_call[3];
		if (argc < p_params.size() || (!p_vararg && argc != p_params.size())) {
			return fail("wrong number of arguments");
		}
		for (size_t i = 0; i < p_params.size(); i++) {
			const ValueType param = p_params[i];
			const bool takes = is_native(param) || (p_objects && param == ValueType::Object);
			if (param != ValueType::Variant && (!takes || is_option(p_call[4 + 2 * i]) || storage(p_call[4 + 2 * i]) != param)) {
				return fail("argument " + std::to_string(i) + " does not have the parameter's type");
			}
		}
		return arguments(p_call);
	}

	// The engine writes a native return value straight into the result slot,
	// and an object as its pointer, which the slot then takes.
	bool engine_result(uint32_t p_dst, ValueType p_return, uint32_t p_result) {
		if (p_result >= module.types.size()) {
			return fail("the result has no type");
		}
		if (p_return != ValueType::Variant && (is_option(p_result) || p_return != storage(p_result))) {
			return fail("the result slot does not have the return type");
		}
		if (p_return != ValueType::Void && p_return != ValueType::Variant && p_return != ValueType::Object && !is_native(p_return)) {
			return fail("an engine function returns a value in a layout of this language");
		}
		return result(p_dst, p_result);
	}

	// A call through a MethodBind: the engine reads each argument and writes
	// the result in the layout the table gives, an object as its pointer; the
	// arguments a call leaves out have defaults.
	bool native_call(const uint32_t *p_call, const EngineCall &p_method) {
		const auto passes = [&](ValueType p_type) { return p_type == ValueType::Variant || p_type == ValueType::Object || is_native(p_type); };
		const uint32_t argc = p_call[3];
		if (p_method.defaults.size() > p_method.params.size() || argc > p_method.params.size() || argc + p_method.defaults.size() < p_method.params.size()) {
			return fail("wrong number of arguments");
		}
		for (size_t i = 0; i < p_method.params.size(); i++) {
			const ValueType param = p_method.params[i];
			if (!passes(param) || (i < argc && param != ValueType::Variant && (is_option(p_call[4 + 2 * i]) || storage(p_call[4 + 2 * i]) != param))) {
				return fail("argument " + std::to_string(i) + " does not have the parameter's type");
			}
		}
		const uint32_t dst = p_call[1];
		if (p_method.return_type == ValueType::Void ? dst != NO_SLOT : !passes(p_method.return_type) || is_option(p_method.result_type) || storage(p_method.result_type) != p_method.return_type) {
			return fail("the result slot does not have the return type");
		}
		return true;
	}

	// The result of a call of a coroutine, its Task handle (spec §9.1), or of
	// another function.
	bool call_result(uint32_t p_dst, bool p_async, uint32_t p_result) {
		return p_async ? slot_or_none(p_dst, ValueType::Task) : result(p_dst, p_result);
	}

	bool call(Op p_op, const uint32_t *p_call) {
		const uint32_t callee = p_call[0];
		const uint32_t dst = p_call[1];
		const uint32_t base = p_call[2];
		switch (p_op) {
			case Op::CALL: {
				if (!index(callee, module.functions.size(), "function") || (base != NO_SLOT && !fail("a function call has a base"))) {
					return false;
				}
				const Function &target_function = module.functions[callee];
				if (!target_function.takes(p_call[3])) {
					return fail("wrong number of arguments");
				}
				// Those that go into a rest parameter take any value.
				return arguments_fit(p_call, std::min<size_t>(p_call[3], target_function.fixed_params()), target_function.params) && arguments(p_call) && call_result(dst, target_function.is_async, target_function.result.type);
			}
			case Op::CALL_AWAIT_ENGINE:
				if (!function->is_async) {
					return fail("await in a synchronous function");
				}
				[[fallthrough]];
			case Op::CALL_ENGINE: {
				if (!index(callee, module.engine_calls.size(), "engine call") || !slot_or_none(base, ValueType::Object)) {
					return false;
				}
				const EngineCall &call = module.engine_calls[callee];
				if (!call.static_class.empty() && base != NO_SLOT) {
					return fail("a static engine call has a base");
				}
				return (call.owner.empty() || native_call(p_call, call)) && arguments(p_call) && result(dst, call.result_type);
			}
			case Op::CALL_SUPER:
			case Op::CALL_METHOD: {
				if (!index(callee, module.method_calls.size(), "method call")) {
					return false;
				}
				// The arguments a call may leave out have default values.
				const MethodCall &method = module.method_calls[callee];
				if (p_op == Op::CALL_SUPER) {
					if (module.base_script.empty() || method.static_class >= 0 || base != NO_SLOT) {
						return fail("a super call without a base script, or with a base");
					}
				} else if (method.static_class >= 0 ? base != NO_SLOT && !fail("a static method call has a base") : !slot(base, ValueType::Object)) {
					return false;
				}
				const uint32_t argc = p_call[3];
				const size_t fixed = method.params.size() - (method.is_vararg ? 1 : 0);
				if ((!method.is_vararg && argc > fixed) || argc + method.defaults < fixed) {
					return fail("wrong number of arguments");
				}
				return arguments_fit(p_call, std::min<size_t>(argc, fixed), method.params) && arguments(p_call) && call_result(dst, method.is_async, method.result.type);
			}
			case Op::CALL_UTILITY: {
				if (!index(callee, module.utility_calls.size(), "utility") || (base != NO_SLOT && !fail("a utility call has a base"))) {
					return false;
				}
				const UtilityCall &utility = module.utility_calls[callee];
				return engine_arguments(p_call, utility.params, utility.is_vararg) && engine_result(dst, utility.return_type, utility.result_type);
			}
			case Op::CALL_AWAIT_BUILTIN:
				if (!function->is_async) {
					return fail("await in a synchronous function");
				}
				[[fallthrough]];
			case Op::CALL_BUILTIN: {
				if (!index(callee, module.builtin_methods.size(), "built-in method")) {
					return false;
				}
				const BuiltinMethodCall &method = module.builtin_methods[callee];
				if (p_op == Op::CALL_AWAIT_BUILTIN && (method.base != ValueType::Callable || (method.method != "call" && method.method != "callv"))) {
					return fail("awaited built-in call is not a Callable invocation");
				}
				// A Callable that call() or callv() runs is read from its slot.
				const bool runs = method.base == ValueType::Callable && (method.method == "call" || method.method == "callv");
				if (!is_native(method.base) || !(method.is_static ? base == NO_SLOT || fail("a static built-in method has a base") : (p_op == Op::CALL_BUILTIN && !runs ? place(base, method.base) : slot(base, method.base)))) {
					return false;
				}
				if (method.filled_type != NO_SLOT && (storage(method.filled_type) != method.base || module.types[method.filled_type].kind == TypeKind::Value)) {
					return fail("the filled type is no container with types of the base's type");
				}
				return engine_arguments(p_call, method.params, method.is_vararg) && engine_result(dst, method.return_type, method.result_type);
			}
			case Op::CONSTRUCT: {
				if (!index(callee, module.constructors.size(), "constructor") || (base != NO_SLOT && !fail("a constructor has a base"))) {
					return false;
				}
				const ConstructorCall &constructor = module.constructors[callee];
				if (!is_native(constructor.type) || !slot(dst, constructor.type)) {
					return false;
				}
				// An object goes as its pointer, as for Signal(object, name), and a
				// Variant as itself, as the script of a typed Array's.
				for (ValueType param : constructor.params) {
					if (!is_native(param) && param != ValueType::Object && param != ValueType::Variant) {
						return fail("a constructor takes a value the engine has no layout for");
					}
				}
				// The old value of dst is destroyed before the engine reads the arguments.
				for (uint32_t i = 0; i < p_call[3] && !stores_last(Op::CONSTRUCT, constructor.type); i++) {
					if (p_call[5 + 2 * i] == dst) {
						return fail("a constructor writes over one of its arguments");
					}
				}
				return engine_arguments(p_call, constructor.params, false, true);
			}
			case Op::CALL_VALUE: {
				if (!index(callee, module.method_calls.size(), "method call") || !slot(base, ValueType::Callable)) {
					return false;
				}
				const MethodCall &method = module.method_calls[callee];
				const bool spread = method.method == "callv";
				// call() may leave out the arguments its function type marks.
				if ((!spread && method.method != "call") || method.static_class >= 0 || method.is_async || p_call[3] > method.params.size() || p_call[3] + method.defaults < method.params.size() ||
						(spread && (method.defaults != 0 || method.params.size() != 1 || storage(method.params[0].type) != ValueType::Array))) {
					return fail("CALL_VALUE of what is not call() or callv() of a function value");
				}
				return arguments_fit(p_call, p_call[3], method.params) && arguments(p_call) && result(dst, method.result.type);
			}
			case Op::TASK_ANY:
			case Op::TASK_ALL: {
				const ValueType result = p_op == Op::TASK_ANY ? ValueType::Int : ValueType::Void;
				const bool listed = p_call[3] == 1 && p_call[4] < module.types.size() && module.types[p_call[4]].kind == TypeKind::Array && storage(module.types[p_call[4]].element) == ValueType::Task &&
						!module.types[module.types[p_call[4]].element].nullable;
				if (callee >= module.types.size() || storage(callee) != result || base != NO_SLOT || (p_call[3] % 2 != 0 && !listed)) {
					return fail("a task of other tasks that is not Task.any() or Task.all()");
				}
				for (uint32_t i = 0; i < p_call[3] && !listed; i++) {
					if (storage(p_call[4 + 2 * i]) != (i % 2 ? ValueType::Int : ValueType::Task)) {
						return fail("Task.any() or Task.all() of what is not a task and whether it is owned");
					}
				}
				return arguments(p_call) && slot(dst, ValueType::Task);
			}
			case Op::RANGE: {
				const bool counts = callee < module.types.size() && storage(callee) == ValueType::Int;
				const bool lists = callee < module.types.size() && module.types[callee].kind == TypeKind::Array && storage(module.types[callee].element) == ValueType::Int;
				if ((!counts && !lists) || base != NO_SLOT || p_call[3] != 3) {
					return fail("RANGE of other than three ints into an int or an Array[int]");
				}
				for (uint32_t i = 0; i < 3; i++) {
					if (storage(p_call[4 + 2 * i]) != ValueType::Int) {
						return fail("RANGE of other than three ints into an int or an Array[int]");
					}
				}
				return arguments(p_call) && slot(dst, storage(callee));
			}
			case Op::MAKE_CONTAINER: {
				const ValueType made = callee < module.types.size() ? storage(callee) : ValueType::Void;
				if ((made != ValueType::Array && made != ValueType::Dictionary) || base != NO_SLOT || (made == ValueType::Dictionary && p_call[3] % 2 != 0)) {
					return fail("MAKE_CONTAINER of no Array or Dictionary, with a base or with a key without its value");
				}
				return arguments(p_call) && slot(dst, made);
			}
			case Op::MAKE_LAMBDA: {
				if (!index(callee, module.functions.size(), "function")) {
					return false;
				}
				const Function &lambda = module.functions[callee];
				if (!lambda.is_lambda || base != NO_SLOT || p_call[3] != lambda.captures) {
					return fail("MAKE_LAMBDA of what is not a lambda, with a base or with other captures");
				}
				return arguments_fit(p_call, p_call[3], lambda.params, lambda.params.size() - lambda.captures) && arguments(p_call) && slot(dst, ValueType::Callable);
			}
			case Op::CLEAR:
				return (callee == 0 && dst == NO_SLOT && base == NO_SLOT && arguments(p_call)) || fail("CLEAR with a target, a dst or a base");
			default:
				return fail("not a call");
		}
	}

	/* Instructions */

	// Whether the instruction needs the instance: members, or self as its base.
	bool uses_instance(Op p_op, const uint32_t *o) const {
		const char *schema = op_verify_schema(p_op);
		if (schema[0] == '@') {
			return true;
		}
		for (size_t i = 0; schema[i]; i++) {
			if (schema[i] == 'p' && place_space(o[i]) == Space::Self) {
				return true;
			}
		}
		switch (p_op) {
			case Op::GET_PROPERTY:
			case Op::GET_SIGNAL:
			case Op::METHOD_VALUE:
			case Op::ENGINE_METHOD_VALUE:
				return o[2] == NO_SLOT;
			case Op::SET_PROPERTY:
				return o[1] == NO_SLOT;
			case Op::CALL_AWAIT_ENGINE:
			case Op::CALL_ENGINE:
				return o[2] == NO_SLOT && (o[0] >= module.engine_calls.size() || module.engine_calls[o[0]].static_class.empty());
			case Op::CALL:
			case Op::MAKE_LAMBDA:
				return o[0] < module.functions.size() && !module.functions[o[0]].is_static;
			default:
				return false;
		}
	}

	bool check_schema(Op p_op, const uint32_t *o) {
		const char *s = op_verify_schema(p_op);
		if (*s == '@') {
			s++;
		}
		for (size_t i = 0; s[i]; i++) {
			bool ok = true;
			switch (s[i]) {
				case 'i':
					ok = slot(o[i], ValueType::Int);
					break;
				case 'f':
					ok = slot(o[i], ValueType::Float);
					break;
				case 'b':
					ok = slot(o[i], ValueType::Bool);
					break;
				case 's':
					ok = slot(o[i], ValueType::String);
					break;
				case 'S':
					ok = slot_or_none(o[i], ValueType::String);
					break;
				case 'o':
					ok = slot(o[i], ValueType::Object);
					break;
				case 'O':
					ok = slot_or_none(o[i], ValueType::Object);
					break;
				case 'a':
					ok = slot(o[i], ValueType::Task);
					break;
				case 'v':
					ok = slot(o[i], ValueType::Variant);
					break;
				case 'c':
					ok = slot(o[i], ValueType::Callable);
					break;
				case 'g':
					ok = slot(o[i], ValueType::Signal);
					break;
				case 'n':
					ok = member(o[i], ValueType::String);
					break;
				case 't':
					ok = type_operand(o[i]);
					break;
				case 'l':
					ok = slot_like(o[i], o[0]);
					break;
				case 'm':
					ok = member_like(o[i], o[0]);
					break;
				case 'k':
					ok = constant_like(o[i], o[0]);
					break;
				case 'N':
					ok = index(o[i], module.constants.size(), "constant") && (storage(module.constants[o[i]].type) == ValueType::StringName || fail("a name that is not a StringName"));
					break;
				case 'C':
					ok = index(o[i], module.classes.size(), "class");
					break;
				case 'P':
					ok = index(o[i], module.properties.size(), "property");
					break;
				case 'E':
					ok = index(o[i], module.fields.size(), "field");
					break;
				case 'R':
					ok = index(o[i], module.operators.size(), "operator");
					break;
				case 'j':
					ok = target(o[i]);
					break;
			}
			if (!ok) {
				return false;
			}
		}
		return true;
	}

	bool instruction(Op p_op, const uint32_t *o) {
		// A static function runs without an instance (spec §4.8).
		if (function->is_static && uses_instance(p_op, o)) {
			return fail("a static function uses the instance");
		}
		if (!check_schema(p_op, o)) {
			return false;
		}
		if (operand_count(p_op) < 0) {
			return call(p_op, o);
		}
		switch (p_op) {
			case Op::CONST_INT:
				return constant(o[1], ValueType::Int);
			case Op::CONST_FLOAT:
				return constant(o[1], ValueType::Float);
			case Op::CONST_BOOL:
				return o[1] <= 1 || fail("a bool other than 0 and 1");
			case Op::CONST_STRING:
				return constant(o[1], ValueType::String);
			case Op::CONST_VALUE: {
				const ValueType value_type = storage(o[0]);
				return module.constants[o[2]].computed || (value_type != ValueType::Bool && value_type != ValueType::Int && value_type != ValueType::Float && value_type != ValueType::String) || fail("a constant of a type that has an instruction of its own");
			}
			case Op::INIT_CONSTANT: {
				const int32_t at = int32_t(function - module.functions.data());
				return ((at == module.constants_function || at == module.waiting_function) || fail("INIT_CONSTANT outside a constants function")) && constant_like(o[1], o[0]) && (module.constants[o[1]].computed || fail("INIT_CONSTANT of a constant the compiler knows"));
			}
			case Op::LOAD_RESOURCE:
				return (storage(o[0]) == ValueType::Object || fail("a resource loaded into a slot that holds no object")) && constant(o[2], ValueType::String);
			case Op::MOVE_8:
				return same_8_byte(frame, o[0], frame, o[1], "an 8-byte move of another type");
			case Op::LOAD_MEMBER_8:
				return same_8_byte(frame, o[0], instance, o[1], "an 8-byte load of a member of another type");
			case Op::STORE_MEMBER_8:
				return same_8_byte(instance, o[0], frame, o[1], "an 8-byte store into a member of another type");
			case Op::LOAD_STATIC:
				return static_variable(o[2], o[3], o[0]);
			case Op::STORE_STATIC:
				return static_variable(o[1], o[2], o[0]);
			case Op::INIT_STATIC:
				return (int32_t(function - module.functions.data()) == module.static_init_function || fail("INIT_STATIC outside the static initializer")) && static_variable(NO_SLOT, o[1], o[0]);
			case Op::EVALUATE:
			case Op::DIVIDE_VECTOR: {
				const OperatorCall &op = module.operators[o[0]];
				if (op.op >= OPERATOR_COUNT || !is_native(op.left) || !is_native(op.result) || (op.right != ValueType::Void && !is_native(op.right))) {
					return fail("an operator outside the engine's table");
				}
				const bool integer_vector = op.left == ValueType::Vector2i || op.left == ValueType::Vector3i || op.left == ValueType::Vector4i;
				if (p_op == Op::DIVIDE_VECTOR && !(integer_vector && op.result == op.left && (op.right == ValueType::Int || op.right == op.left))) {
					return fail("DIVIDE_VECTOR of what is not an integer vector");
				}
				return slot(o[1], op.result) && slot(o[2], op.left) && (op.right == ValueType::Void ? (o[3] == NO_SLOT || fail("a unary operator has a right operand")) : slot(o[3], op.right));
			}
			case Op::GET_FIELD:
			case Op::SET_FIELD: {
				const FieldAccess &field = module.fields[o[0]];
				if (!is_native(field.base) || !is_native(field.type)) {
					return fail("a field outside the built-in types");
				}
				return p_op == Op::GET_FIELD ? slot(o[1], field.type) && place(o[2], field.base) : place(o[1], field.base) && slot(o[2], field.type);
			}
			case Op::GET_PROPERTY:
			case Op::SET_PROPERTY:
			case Op::GET_MEMBER_OF:
			case Op::SET_MEMBER_OF: {
				const uint32_t property = module.properties[o[0]].type;
				if (is_void(property)) {
					return fail("a property without a type");
				}
				// A property may be self's, NO_SLOT; a member is another object's.
				const auto object = [&](uint32_t p_slot) { return p_op == Op::GET_PROPERTY || p_op == Op::SET_PROPERTY ? slot_or_none(p_slot, ValueType::Object) : slot(p_slot, ValueType::Object); };
				return p_op == Op::GET_PROPERTY || p_op == Op::GET_MEMBER_OF ? slot_like(o[1], property) && object(o[2]) : object(o[1]) && slot_like(o[2], property);
			}
			case Op::CHECK_ENUM:
				return module.types[o[0]].kind == TypeKind::Enum || fail("CHECK_ENUM of no enum");
			case Op::NEW_OBJECT:
				return module.classes[o[0]].interface_name.empty() || fail("new() of an interface");
			case Op::NEW_WITHOUT_INIT:
				return (!module.classes[o[0]].script.empty() || fail("_init() of an engine class")) && (module.classes[o[0]].interface_name.empty() || fail("new() of an interface")) &&
						((function->code.size() >= at + 8 && Op(o[2]) == Op::CALL_METHOD && o[3] < module.method_calls.size() && module.method_calls[o[3]].method == "_init" && o[5] == o[1]) || fail("NEW_WITHOUT_INIT not followed by its _init()"));
			case Op::GET_SCRIPT:
				return !module.classes[o[0]].script.empty() || fail("the script of an engine class");
			case Op::NEW_CONTAINER:
				return (storage(o[0]) == ValueType::Array || storage(o[0]) == ValueType::Dictionary || fail("a container of a type that is not one")) && slot(o[1], storage(o[0]));
			case Op::GET_STACK:
				return ((module.types[o[0]].kind == TypeKind::Array && storage(module.types[o[0]].element) == ValueType::Dictionary) || fail("the call stack into other than an Array[Dictionary]")) && slot(o[1], ValueType::Array);
			case Op::GET_INDEX:
				if (o[0] >= module.types.size() || (!is_indexable(storage(o[0])) && storage(o[0]) != ValueType::String)) {
					return fail("an index into a value that has none");
				}
				return element_operand(o[0], o[1], o[2]) && place(o[3], storage(o[0])) && index_operand(o[0], o[4]);
			case Op::ITERATE:
				if (o[0] >= module.types.size() || storage(o[0]) == ValueType::Dictionary || fixed_element(storage(o[0])) != ValueType::Void || (!is_indexable(storage(o[0])) && storage(o[0]) != ValueType::String)) {
					return fail("iterating over a value that has no elements");
				}
				return element_operand(o[0], o[1], o[2]) && place(o[3], storage(o[0]));
			case Op::SET_INDEX: {
				if (o[0] >= module.types.size() || !is_indexable(storage(o[0]))) {
					return fail("an index into a value that has none");
				}
				if (!place(o[1], storage(o[0])) || !index_operand(o[0], o[2])) {
					return false;
				}
				const TypeDesc &base = module.types[o[0]];
				if (base.kind == TypeKind::Array || base.kind == TypeKind::Dictionary) {
					return kept_operand(o[3], base.element);
				}
				const ValueType element = written_element(storage(o[0]));
				return slot(o[3], element == ValueType::Void ? ValueType::Variant : element);
			}
			case Op::IS_NONE:
				return is_option(o[0]) || storage(o[0]) == ValueType::Object || storage(o[0]) == ValueType::Task || storage(o[0]) == ValueType::Variant || fail("None is only tested on objects, tasks and options");
			case Op::SOME:
				return (is_option(o[0]) || fail("Some of a type that is not T?")) && slot_like(o[2], module.types[o[0]].element);
			case Op::LESS:
				return is_boxed(o[0]) || fail("LESS of a type that the engine orders");
			case Op::CHECK_RANGE:
				return o[0] < uint32_t(IntRange::COUNT) || fail("no integer range");
			case Op::ITER_STATE:
				return (o[0] <= 1 || fail("no such iteration method")) && slot(o[2], ValueType::Array);
			case Op::STRUCT_METHOD_VALUE: {
				if (!index(o[0], module.method_calls.size(), "method call")) {
					return false;
				}
				const MethodCall &method = module.method_calls[o[0]];
				return ((method.static_class >= 0 && !method.params.empty()) || fail("a struct method without its class or self")) && slot_like(o[2], method.params[0].type);
			}
			case Op::TO_VARIANT:
			case Op::FROM_VARIANT:
				return is_option(o[0]) || is_struct(o[0]) || is_element(storage(o[0])) || fail("no value type");
			case Op::IS_TYPE:
			case Op::CONSTRUCT_FROM:
				return (o[0] < module.types.size() && !is_option(o[0]) && !is_struct(o[0]) && is_native(storage(o[0]))) || fail("no built-in type");
			case Op::SAME_OBJECT:
				return o[0] <= 3 || fail("SAME_OBJECT of sides beyond two");
			case Op::BOX:
				return (is_boxed(o[0]) || fail("a box of a type that is not boxed")) && (o[3] <= 1 || fail("BOX takes 0 or 1"));
			case Op::ENCODE:
				return (is_boxed(o[0]) && (storage(o[0]) == ValueType::Array || storage(o[0]) == ValueType::Dictionary) || fail("encoding what is not a container of boxes")) && slot(o[1], storage(o[0]));
			case Op::UNWRAP:
				if (is_option(o[0])) {
					return slot_like(o[1], module.types[o[0]].element);
				}
				return storage(o[0]) == ValueType::Object || storage(o[0]) == ValueType::Task ? slot(o[1], storage(o[0])) : fail("unwrapping what is not T?");
			case Op::CHECK_MUST:
			case Op::MARK_ASSIGNED:
				return (o[0] < module.members.size() && module.members[o[0]].tracks_assignment()) || fail("a member that does not track whether it is assigned");
			case Op::UNWRAP_OK: {
				// Ok's value is the field after the variant's index.
				const TypeDesc &type = module.types[o[0]];
				return (is_result(type) || fail("UNWRAP_OK of what is not a Result")) && slot_like(o[1], type.fields[1].type);
			}
			case Op::TRY_FROM: {
				// Err holds a struct whose one field is the message.
				const TypeDesc &type = module.types[o[0]];
				const bool error = is_result(type) && type.fields[2].type < o[0] && module.types[type.fields[2].type].kind == TypeKind::Struct;
				const std::vector<FieldDesc> *fields = error ? &module.types[type.fields[2].type].fields : nullptr;
				return (fields && fields->size() == 1 && storage((*fields)[0].type) == ValueType::String) || fail("TRY_FROM to what is not a Result[T, ConversionError]");
			}
			case Op::TASK_OF:
			case Op::TASK_DELAY:
				return !module.types[o[0]].task_result.empty() || fail("a task made of what is not a Task");
			case Op::TASK_SETTLED: {
				const TypeDesc &settled = module.types[o[0]];
				return (settled.kind == TypeKind::PayloadEnum && settled.name == "Settled" && o[3] <= 1) || fail("TASK_SETTLED of what is not a Settled[T]");
			}
			case Op::AWAIT_TASK:
			case Op::AWAIT_SIGNAL:
				return (function->is_async || fail("await in a synchronous function")) && (o[0] == NO_SLOT || frame.count(o[0]) || fail("unknown await result slot")) && (p_op == Op::AWAIT_SIGNAL || o[2] <= 1 || fail("invalid await ownership"));
			case Op::RETURN:
				return (!is_void(function->result.type) || fail("a void function returns a value")) && slot_like(o[0], function->result.type);
			default:
				return true;
		}
	}

	/* Dead slots: read only once written (starts_dead()) */

	// The frame's slots that start dead, also inside structs and T?, by offset.
	std::vector<uint32_t> dying;

	void add_dying(uint32_t p_offset, uint32_t p_type) {
		if (is_option(p_type)) {
			add_dying(p_offset + 8, module.types[p_type].element);
		} else if (is_struct(p_type)) {
			const std::vector<uint32_t> offsets = field_offsets(module.types, p_type);
			for (size_t i = 0; i < offsets.size(); i++) {
				add_dying(p_offset + offsets[i], module.types[p_type].fields[i].type);
			}
		} else if (starts_dead(storage(p_type))) {
			dying.push_back(p_offset);
		}
	}

	// The bytes an operand takes, from its offset: a value of the type, or
	// the one slot there, for an operand of an engine type or a place.
	struct Use {
		uint32_t offset;
		uint32_t size;
	};
	Use typed(uint32_t p_offset, uint32_t p_type) const { return { p_offset, type_size(module.types, p_type) }; }
	static Use leaf(uint32_t p_offset) { return { p_offset, 1 }; }

	// A key or element as kept_operand() names it.
	Use kept_use(uint32_t p_offset, uint32_t p_type) const { return is_boxed(p_type) ? leaf(p_offset) : typed(p_offset, p_type); }

	// The type of a call's result in its dst, or NO_SLOT for a slot of an
	// engine type or a Task.
	uint32_t call_result(Op p_op, const uint32_t *p_call) const {
		switch (p_op) {
			case Op::CALL:
				return module.functions[p_call[0]].is_async ? NO_SLOT : module.functions[p_call[0]].result.type;
			case Op::CALL_SUPER:
			case Op::CALL_METHOD:
			case Op::CALL_VALUE:
				return module.method_calls[p_call[0]].is_async ? NO_SLOT : module.method_calls[p_call[0]].result.type;
			case Op::CALL_ENGINE:
			case Op::CALL_AWAIT_ENGINE:
				return module.engine_calls[p_call[0]].result_type;
			case Op::CALL_UTILITY:
				return module.utility_calls[p_call[0]].result_type;
			case Op::CALL_BUILTIN:
			case Op::CALL_AWAIT_BUILTIN:
				return module.builtin_methods[p_call[0]].result_type;
			default:
				return NO_SLOT;
		}
	}

	// What the instruction reads, writes and, CLEAR, puts back to dead, of
	// the frame. An operand is written when the emit schema says dst (D, d),
	// but a place is read, as is every other operand.
	void uses(Op p_op, const uint32_t *o, std::vector<Use> &r_reads, std::vector<Use> &r_writes, std::vector<Use> &r_clears) const {
		const auto in_frame = [](uint32_t p_at) { return p_at != NO_SLOT && place_space(p_at) == Space::Frame; };
		if (operand_count(p_op) < 0) {
			const uint32_t result = call_result(p_op, o);
			if (p_op != Op::CLEAR && o[1] != NO_SLOT) {
				r_writes.push_back(result == NO_SLOT ? leaf(o[1]) : typed(o[1], result));
			}
			if (in_frame(o[2])) {
				r_reads.push_back(leaf(o[2]));
			}
			for (uint32_t i = 0; i < o[3]; i++) {
				(p_op == Op::CLEAR ? r_clears : r_reads).push_back(typed(o[5 + 2 * i], o[4 + 2 * i]));
			}
			return;
		}
		const char *emit = op_emit_schema(p_op);
		const char *verify = op_verify_schema(p_op);
		verify += *verify == '@' ? 1 : 0;
		const size_t checked = std::char_traits<char>::length(verify);
		for (size_t i = 0; emit[i]; i++) {
			const char letter = i < checked ? verify[i] : '.';
			if (!std::strchr("DdAB", emit[i]) || !in_frame(o[i])) {
				continue;
			}
			Use use = letter == 'l' ? typed(o[i], o[0]) : leaf(o[i]);
			switch (p_op) {
				case Op::GET_INDEX:
				case Op::SET_INDEX: {
					// index_operand() and the kept element of SET_INDEX.
					const TypeDesc &base = module.types[o[0]];
					if (i == (p_op == Op::GET_INDEX ? 4u : 2u) && base.kind == TypeKind::Dictionary) {
						use = kept_use(o[i], base.key);
					} else if (p_op == Op::GET_INDEX && i == 2) {
						use = typed(o[i], o[1]);
					} else if (p_op == Op::SET_INDEX && i == 3 && (base.kind == TypeKind::Array || base.kind == TypeKind::Dictionary)) {
						use = kept_use(o[i], base.element);
					}
					break;
				}
				case Op::ITERATE:
					use = i == 2 ? typed(o[i], o[1]) : use;
					break;
				case Op::SOME:
					use = i == 2 ? typed(o[i], module.types[o[0]].element) : use;
					break;
				case Op::UNWRAP:
					use = i == 1 && is_option(o[0]) ? typed(o[i], module.types[o[0]].element) : use;
					break;
				case Op::UNWRAP_OK:
					use = i == 1 ? typed(o[i], module.types[o[0]].fields[1].type) : use;
					break;
				case Op::GET_PROPERTY:
				case Op::GET_MEMBER_OF:
					use = i == 1 ? typed(o[i], module.properties[o[0]].type) : use;
					break;
				case Op::SET_PROPERTY:
				case Op::SET_MEMBER_OF:
					use = i == 2 ? typed(o[i], module.properties[o[0]].type) : use;
					break;
				case Op::STRUCT_METHOD_VALUE:
					use = i == 2 ? typed(o[i], module.method_calls[o[0]].params[0].type) : use;
					break;
				case Op::RETURN:
					use = typed(o[i], function->result.type);
					break;
				case Op::AWAIT_TASK:
				case Op::AWAIT_SIGNAL:
					// What it receives goes into the slot there (CoroutineFrame::receive()).
					for (const Slot &slot : function->slots) {
						use = slot.offset == o[i] ? typed(o[i], slot.type) : use;
					}
					break;
				default:
					break;
			}
			((emit[i] == 'D' || emit[i] == 'd') && letter != 'p' ? r_writes : r_reads).push_back(use);
		}
	}

	// The slot that holds the dying slot at the offset, as an error names it.
	std::string slot_named(uint32_t p_offset) const {
		for (const Slot &slot : function->slots) {
			if (p_offset >= slot.offset && p_offset < slot.offset + type_size(module.types, slot.type)) {
				return (slot.name.empty() ? "a temporary" : "\"" + slot.name + "\"") + " at offset " + std::to_string(slot.offset);
			}
		}
		return "at offset " + std::to_string(p_offset);
	}

	// On every path, each dying slot that an instruction reads was written
	// since the function began, as its parameters are, or since CLEAR. Where
	// paths meet, a slot is written when it is on each.
	bool written_before_read(const Function &p_function) {
		dying.clear();
		for (const Slot &slot : p_function.slots) {
			add_dying(slot.offset, slot.type);
		}
		if (dying.empty()) {
			return true;
		}
		std::sort(dying.begin(), dying.end());
		// The dying slots of the bytes a use takes, as a range of `dying`.
		const auto range = [&](const Use &p_use) {
			return std::make_pair(std::lower_bound(dying.begin(), dying.end(), p_use.offset) - dying.begin(), std::lower_bound(dying.begin(), dying.end(), p_use.offset + p_use.size) - dying.begin());
		};
		const std::vector<uint32_t> &code = p_function.code;
		// By instruction start; empty for one no path has reached yet.
		std::vector<std::vector<bool>> written(code.size());
		written[0].resize(dying.size());
		for (const Slot &param : p_function.params) {
			const auto [first, end] = range(typed(param.offset, param.type));
			std::fill(written[0].begin() + first, written[0].begin() + end, true);
		}
		std::vector<size_t> work{ 0 };
		std::vector<Use> reads, writes, clears;
		while (!work.empty()) {
			at = work.back();
			work.pop_back();
			std::vector<bool> state = written[at];
			const Op op = Op(code[at]);
			const uint32_t *o = code.data() + at + 1;
			reads.clear();
			writes.clear();
			clears.clear();
			uses(op, o, reads, writes, clears);
			for (const Use &use : reads) {
				const auto [first, end] = range(use);
				for (auto i = first; i < end; i++) {
					if (!state[i]) {
						return fail("reads " + slot_named(dying[i]) + " before it may have been written");
					}
				}
			}
			// A jump writes nothing that may die: ITERATE jumps instead of
			// reading an element into its dst.
			std::vector<std::pair<size_t, std::vector<bool>>> next;
			const char *verify = op_verify_schema(op);
			for (size_t i = 0; verify[i]; i++) {
				if (verify[i] == 'j') {
					next.push_back({ o[i], state });
				}
			}
			for (const auto &[changes, value] : { std::make_pair(&writes, true), std::make_pair(&clears, false) }) {
				for (const Use &use : *changes) {
					const auto [first, end] = range(use);
					std::fill(state.begin() + first, state.begin() + end, value);
				}
			}
			if (op != Op::JUMP && op != Op::RETURN && op != Op::RETURN_VOID) {
				next.push_back({ at + instruction_length(code.data() + at), std::move(state) });
			}
			for (auto &[to, met] : next) {
				if (!written[to].empty()) {
					for (size_t i = 0; i < met.size(); i++) {
						met[i] = met[i] && written[to][i];
					}
				}
				if (met != written[to]) {
					written[to] = std::move(met);
					work.push_back(to);
				}
			}
		}
		return true;
	}

	bool code(const Function &p_function) {
		const std::vector<uint32_t> &code = p_function.code;
		starts.assign(code.size(), false);
		std::vector<size_t> order;
		for (at = 0; at < code.size();) {
			if (code[at] >= uint32_t(Op::COUNT)) {
				return fail("unknown instruction " + std::to_string(code[at]));
			}
			if (operand_count(Op(code[at])) < 0 && (code.size() - at < 5 || code[at + 4] > (code.size() - at - 5) / 2)) {
				return fail("a call is cut off");
			}
			const size_t length = instruction_length(code.data() + at);
			if (code.size() - at < length) {
				return fail("an instruction is cut off");
			}
			starts[at] = true;
			order.push_back(at);
			at += length;
		}
		if (order.empty()) {
			return fail("no code");
		}
		for (size_t pc : order) {
			at = pc;
			if (!instruction(Op(code[pc]), code.data() + pc + 1)) {
				return false;
			}
		}
		// Only these leave without going on to the next instruction.
		at = order.back();
		const Op last = Op(code[at]);
		if (last != Op::RETURN && last != Op::RETURN_VOID && last != Op::JUMP) {
			return fail("code can run past its end");
		}
		return written_before_read(p_function);
	}

public:
	Verifier(const Module &p_module, std::string &r_error) :
			module(p_module), error(r_error) {}

	bool run() {
		if (module.inherited_members > module.members.size() || (module.base_script.empty() && module.inherited_members)) {
			return fail("invalid inherited member prefix");
		}
		if (!types()) {
			return false;
		}
		for (const Constant &each : module.constants) {
			if (!typed_constant(each)) {
				return false;
			}
		}
		for (const NamedConstant &each : module.named_constants) {
			if (!index(each.constant, module.constants.size(), "constant")) {
				return false;
			}
		}
		// The init and ready functions run with no arguments and give nothing.
		for (const int32_t index : { module.init_function, module.ready_function }) {
			if (index < -1 || index >= int32_t(module.functions.size())) {
				return fail("an initializer function is not a function of the module");
			}
			if (index >= 0 && (!is_void(module.functions[index].result.type) || !module.functions[index].params.empty())) {
				return fail("an initializer function takes or returns a value");
			}
		}
		if (module.parent_class < -1 || module.parent_class >= int32_t(module.classes.size())) {
			return fail("the class @parent requires is not a class of the module");
		}
		if (!layout(module.members, module.instance_size, instance)) {
			return false;
		}
		Slots all_statics;
		if (!layout(module.statics, module.statics_size, all_statics)) {
			return false;
		}
		for (const Member &variable : module.statics) {
			if (!variable.is_late) {
				add_slot(statics, variable.offset, variable.type);
			}
		}
		// The static initializer and the constants functions run once, with no
		// object; the reflected function takes an int and gives a Variant.
		for (const int32_t index : { module.static_init_function, module.constants_function, module.waiting_function, module.reflected_function }) {
			if (index < -1 || index >= int32_t(module.functions.size())) {
				return fail("a static initializer, constants or reflected function is not a function of the module");
			}
			const Function *run_once = index < 0 ? nullptr : &module.functions[index];
			const bool reflects = index == module.reflected_function;
			if (run_once && (!run_once->is_static || storage(run_once->result.type) != (reflects ? ValueType::Variant : ValueType::Void) || run_once->params.size() != (reflects ? 1 : 0) || (reflects && storage(run_once->params[0].type) != ValueType::Int))) {
				return fail("a static initializer or constants function takes or returns a value, the reflected function does not take an int and give a Variant, or one is not static");
			}
		}
		for (const Member &variable : module.statics) {
			for (const int32_t index : { variable.setter, variable.getter }) {
				if (index < -1 || index >= int32_t(module.functions.size()) || (index >= 0 && !module.functions[index].is_static)) {
					return fail("an accessor of the static variable " + variable.name + " is not a static function of the module");
				}
			}
		}
		// The engine passes the value a setter takes, and takes what a getter gives.
		for (const Member &member : module.members) {
			for (const int32_t index : { member.setter, member.getter }) {
				if (index < -1 || index >= int32_t(module.functions.size())) {
					return fail("an accessor of " + member.name + " is not a function of the module");
				}
			}
			if (member.setter >= 0) {
				const Function &setter = module.functions[member.setter];
				if (!is_void(setter.result.type) || setter.params.size() != 1 || setter.params[0].type != member.type) {
					return fail("the setter of " + member.name + " does not take its type");
				}
			}
			if (member.getter >= 0) {
				const Function &getter = module.functions[member.getter];
				if (getter.is_async || !getter.params.empty() || getter.result.type != member.type) {
					return fail("the getter of " + member.name + " does not give its type");
				}
			}
		}
		for (const SignalInfo &signal : module.signals) {
			for (const Slot &param : signal.params) {
				if (!has_values(param.type)) {
					return fail("an argument of the signal " + signal.name + " has no type");
				}
			}
		}
		for (const EngineCall &call : module.engine_calls) {
			if (call.result_type >= module.types.size()) {
				return fail("an engine call without a result type");
			}
		}
		// A receiver names a class of this language or an interface.
		const auto receiver = [&](int32_t p_class) {
			return p_class < 0 || (uint32_t(p_class) < module.classes.size() && !module.classes[p_class].script.empty()) || fail("a receiver of no class of this language");
		};
		for (const PropertyAccess &property : module.properties) {
			if (property.type >= module.types.size()) {
				return fail("a property without a type");
			}
			if (!receiver(property.receiver)) {
				return false;
			}
		}
		for (const ExportGroup &group : module.groups) {
			if (group.level > 2 || group.before_member > module.members.size()) {
				return fail("an export group outside the members");
			}
		}
		for (const MethodCall &call : module.method_calls) {
			for (const Slot &param : call.params) {
				if (!description(param, false)) {
					return false;
				}
			}
			if (call.defaults + (call.is_vararg ? 1 : 0) > call.params.size() || (call.is_vararg && storage(call.params.back().type) != ValueType::Array)) {
				return fail("more default values than parameters in a method call, or a rest parameter that is no Array");
			}
			if (call.static_class >= 0 && (uint32_t(call.static_class) >= module.classes.size() || module.classes[call.static_class].script.empty() || !module.classes[call.static_class].interface_name.empty())) {
				return fail("a static method call of no class of this language");
			}
			if (!receiver(call.receiver) || !description(call.result, true)) {
				return false;
			}
		}
		for (const Function &each : module.functions) {
			function = &each;
			frame.clear();
			at = 0;
			if (!description(each.result, true) || !layout(each.slots, each.frame_size, frame)) {
				return false;
			}
			if (each.params.size() > each.slots.size()) {
				return fail("more parameters than slots");
			}
			if (each.defaults.size() > each.params.size()) {
				return fail("more default values than parameters");
			}
			if ((each.given == NO_SLOT) != each.defaults.empty()) {
				return fail("default values without the slot of the argument count, or that slot without them");
			}
			if (each.given != NO_SLOT && !slot(each.given, ValueType::Int)) {
				return false;
			}
			if (each.rpc.mode > 2 || each.rpc.transfer_mode > 2) {
				return fail("an RPC mode the engine does not have");
			}
			for (size_t i = 0; i < each.params.size(); i++) {
				if (each.params[i].offset != each.slots[i].offset || each.params[i].type != each.slots[i].type) {
					return fail("parameter " + std::to_string(i) + " is not its slot");
				}
			}
			if (each.is_vararg && (each.captures + each.defaults.size() >= each.params.size() || storage(each.params[each.fixed_params()].type) != ValueType::Array)) {
				return fail("a rest parameter that is no Array");
			}
			for (const Preset &preset : each.presets) {
				const auto slot = std::find_if(each.slots.begin() + each.params.size(), each.slots.end(), [&](const Slot &p_slot) { return p_slot.offset == preset.offset; });
				const ValueType type = slot == each.slots.end() ? ValueType::Void : storage(slot->type);
				if ((type != ValueType::Int && type != ValueType::Float && type != ValueType::Bool) || (type == ValueType::Bool && preset.bits > 1) || is_option(slot->type)) {
					return fail("a preset value of what is not an int, a float or a bool slot");
				}
			}
			if (each.is_abstract && !each.code.empty()) {
				return fail("an abstract function with code");
			}
			if (each.is_inherited ? (!each.code.empty() || module.base_script.empty() || each.base_signature.empty()) : (!each.is_abstract && !code(each))) {
				return false;
			}
			if (each.is_abstract && (!module.is_abstract || each.is_static)) {
				return fail("an abstract function of a class that is not abstract, or a static one");
			}
			if (each.is_lambda ? each.captures + each.defaults.size() > each.params.size() || each.is_pub || each.is_override || each.is_abstract || each.is_inherited : each.captures != 0) {
				return fail("a lambda with more captures than parameters, or declared as a method");
			}
		}
		function = nullptr;
		const TablePrefix &prefix = module.init_tables;
		if (prefix.types > module.types.size() || prefix.constants > module.constants.size() || prefix.engine_calls > module.engine_calls.size() || prefix.properties > module.properties.size() ||
				prefix.utility_calls > module.utility_calls.size() || prefix.operators > module.operators.size() || prefix.fields > module.fields.size() ||
				prefix.constructors > module.constructors.size() || prefix.builtin_methods > module.builtin_methods.size() || prefix.classes > module.classes.size() ||
				prefix.method_calls > module.method_calls.size()) {
			return fail("the initializer functions' tables are larger than the module's");
		}
		return true;
	}
};

} // namespace

bool verify(const Module &p_module, std::string &r_error) {
	if (!Verifier(p_module, r_error).run()) {
		return false;
	}
	for (const Module &inner : p_module.inner_classes) {
		if (inner.name.empty()) {
			r_error = "an inner class without a name";
			return false;
		}
		if (!verify(inner, r_error)) {
			r_error = inner.name + ": " + r_error;
			return false;
		}
	}
	return true;
}

} // namespace petrichor::bytecode
