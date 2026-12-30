#include "library/builtin.h"

#include "library/handed.h"
#include "library/hold.h"
#include "library/item.h"

#include <godot_cpp/core/object.hpp>
#include <godot_cpp/godot.hpp>

#include <algorithm>
#include <cstring>
#include <map>
#include <memory>
#include <mutex>
#include <string_view>
#include <vector>

// The functions of the engine's own types, by the rule of builtin_rows.py: each
// row is one function of the engine, which takes and gives its values by
// address as they lie in their slots.

using namespace godot;

namespace petrichor::library {

namespace {

using exec::ValueKind;

struct Builtin {
	enum Kind {
		METHOD,
		METHOD_ANY, // Takes any number of Variants after its parameters: the last operand is an Array of them.
		STATIC,
		STATIC_ANY,
		CONSTRUCTOR,
		OPERATOR,
		MEMBER,
		WITH_MEMBER, // The value with another member.
		AXIS,
		WITH_AXIS,
		CONSTANT,
		UTILITY,
		UTILITY_ANY,
		DIVIDE_ITEMS, // The items of a vector of ints by those of another, or by "one" int.
		DIVISOR_OK, // No item is 0.
	};

	const char *name;
	const char *line;
	Kind kind;
	int32_t type; // GDExtensionVariantType.
	const char *what; // The function's name, or the type on an operator's right.
	int64_t which; // Its hash, or its number among several.
};

const Builtin BUILTINS[] = {
#include "library/builtins.gen.inc"
};

constexpr int MAX_ARGS = 16;

// What a value has to become for the engine's function, and its result to be
// in its slots.
enum class Way : uint8_t {
	IN_PLACE,
	BOOL, // One byte of the slot.
	PACKED, // The slot has a pointer to what holds the array.
	OBJECT, // An ObjectID, where the engine has an Object *.
	HELD, // As IN_PLACE, but the engine assigns to a value that has to be there.
};

struct Function {
	const Builtin *row;
	std::vector<Way> args;
	std::vector<Variant::Type> types;
	std::vector<uint32_t> offsets;
	bool gives = false;
	Way result = Way::IN_PLACE;
	const Type *optional = nullptr;
	Variant::Type result_type = Variant::NIL;
	uint32_t width = 0;
	union {
		GDExtensionPtrBuiltInMethod method = nullptr;
		GDExtensionPtrConstructor constructor;
		GDExtensionPtrOperatorEvaluator evaluator;
		GDExtensionPtrGetter getter;
		GDExtensionPtrSetter setter;
		GDExtensionPtrIndexedGetter indexed_getter;
		GDExtensionPtrIndexedSetter indexed_setter;
		GDExtensionPtrUtilityFunction utility;
	};
	Slot constant[MAX_NATIVE_WIDTH] = {};
	bool fails = false; // It calls what the engine may type by a class (builtin_rows.py).

	bool found() const {
		return row->kind == Builtin::CONSTANT || row->kind == Builtin::DIVIDE_ITEMS || row->kind == Builtin::DIVISOR_OK || method;
	}
};

Way way_of(const Type &p_type) {
	if (p_type.kind == ValueKind::BOOL) {
		return Way::BOOL;
	}
	if (p_type.kind == ValueKind::OBJECT || p_type.kind == ValueKind::BINDING) {
		return Way::OBJECT;
	}
	if (p_type.kind == ValueKind::ENGINE && is_packed(Variant::Type(p_type.engine))) {
		return Way::PACKED;
	}
	return p_type.holds ? Way::HELD : Way::IN_PLACE;
}

Variant::Type engine_type(const Type &p_type) {
	switch (p_type.kind) {
		case ValueKind::BOOL:
			return Variant::BOOL;
		case ValueKind::INT:
			return Variant::INT;
		case ValueKind::FLOAT:
			return Variant::FLOAT;
		case ValueKind::OBJECT:
		case ValueKind::BINDING:
			return Variant::OBJECT;
		default:
			return Variant::Type(p_type.engine);
	}
}

// A vector of 32-bit ints divided item by item in 64 bits, as spec §4.4.1 has
// it. No divisor is 0.
void divide(const Builtin &p_row, const void *const *p_args, int32_t *r_items) {
	const int count = p_row.type == GDEXTENSION_VARIANT_TYPE_VECTOR2I ? 2 : (p_row.type == GDEXTENSION_VARIANT_TYPE_VECTOR3I ? 3 : 4);
	const int32_t *a = static_cast<const int32_t *>(p_args[0]);
	for (int i = 0; i < count; i++) {
		const int64_t by = *p_row.what ? *static_cast<const int64_t *>(p_args[1]) : static_cast<const int32_t *>(p_args[1])[i];
		r_items[i] = int32_t(uint32_t(p_row.which ? int64_t(a[i]) % by : int64_t(a[i]) / by));
	}
}

// Calls the engine's function with values as it takes them. It writes the
// result where `r_out` points, or assigns to the value there.
void call(const Function &f, const void *const *p_args, void *r_out) {
	const Builtin &row = *f.row;
	const size_t count = f.args.size();
	// Of a function that takes any number of Variants the last operand is an
	// Array with those after its parameters.
	const auto call_any = [&](size_t p_first, auto p_call) {
		Handed all;
		for (size_t i = p_first; i + 1 < count; i++) {
			all.add(*static_cast<const Variant *>(p_args[i]));
		}
		all.add(*static_cast<const Array *>(p_args[count - 1]));
		p_call(reinterpret_cast<const void *const *>(all.at.data()), int32_t(all.at.size()));
	};
	void *base = count ? const_cast<void *>(p_args[0]) : nullptr;
	switch (row.kind) {
		case Builtin::METHOD:
			if (row.type == GDEXTENSION_VARIANT_TYPE_CALLABLE && count == 1 && std::strcmp(row.what, "get_method") == 0) {
				f.method(base, p_args + 1, r_out, 0);
				if (auto &got = *static_cast<StringName *>(r_out); got.is_empty()) {
					got = callable_method(*static_cast<const Callable *>(base));
				}
				break;
			}
			// callv and bindv unpack the array (6b1d992 core/variant/callable.cpp:72-85,133-144).
			if (row.type == GDEXTENSION_VARIANT_TYPE_CALLABLE && count == 2 && f.types[1] == Variant::ARRAY) {
				const auto &items = *static_cast<const Array *>(p_args[1]);
				const Array given = Handed(items).items(items);
				const void *args[] = { &given };
				f.method(base, args, r_out, 1);
				break;
			}
			if (row.type == GDEXTENSION_VARIANT_TYPE_SIGNAL && count == 3 && f.types[1] == Variant::CALLABLE) {
				if (Callable target = *static_cast<const Callable *>(p_args[1]); Handed::rebind(target)) {
					const void *args[] = { &target, p_args[2] };
					f.method(base, args, r_out, 2);
					break;
				}
			}
			f.method(base, p_args + 1, r_out, int32_t(count - 1));
			break;
		case Builtin::METHOD_ANY:
			call_any(1, [&](const void *const *p_all, int32_t p_count) { f.method(base, p_all, r_out, p_count); });
			break;
		case Builtin::STATIC:
			if (row.type == GDEXTENSION_VARIANT_TYPE_CALLABLE && count == 2 && std::strcmp(row.what, "create") == 0) {
				*static_cast<Callable *>(r_out) = create_callable(*static_cast<const Variant *>(p_args[0]), *static_cast<const StringName *>(p_args[1]), f.method);
				break;
			}
			f.method(nullptr, p_args, r_out, int32_t(count));
			break;
		case Builtin::STATIC_ANY:
			call_any(0, [&](const void *const *p_all, int32_t p_count) { f.method(nullptr, p_all, r_out, p_count); });
			break;
		case Builtin::CONSTRUCTOR:
			f.constructor(r_out, p_args);
			break;
		case Builtin::OPERATOR:
			f.evaluator(p_args[0], count > 1 ? p_args[1] : nullptr, r_out);
			break;
		case Builtin::MEMBER:
			f.getter(p_args[0], r_out);
			break;
		case Builtin::WITH_MEMBER:
			std::memcpy(r_out, p_args[0], f.width * sizeof(Slot));
			f.setter(r_out, p_args[1]);
			break;
		case Builtin::AXIS:
			f.indexed_getter(p_args[0], *static_cast<const int64_t *>(p_args[1]), r_out);
			break;
		case Builtin::WITH_AXIS:
			std::memcpy(r_out, p_args[0], f.width * sizeof(Slot));
			f.indexed_setter(r_out, *static_cast<const int64_t *>(p_args[1]), p_args[2]);
			break;
		case Builtin::CONSTANT:
			std::memcpy(r_out, f.constant, f.width * sizeof(Slot));
			break;
		case Builtin::UTILITY:
			f.utility(r_out, p_args, int32_t(count));
			break;
		case Builtin::UTILITY_ANY: {
			// methods.txt has made one text of all.
			const Variant text = *static_cast<const String *>(p_args[0]);
			const void *one = &text;
			f.utility(r_out, &one, 1);
			break;
		}
		case Builtin::DIVIDE_ITEMS:
			divide(row, p_args, static_cast<int32_t *>(r_out));
			break;
		case Builtin::DIVISOR_OK: {
			const int32_t *items = static_cast<const int32_t *>(p_args[0]);
			*static_cast<uint8_t *>(r_out) = std::all_of(items, items + row.which, [](int32_t p_item) { return p_item != 0; });
			break;
		}
	}
}

// A primitive has values without a holding alone, which lie in their slots as
// the engine takes them.
void run_prim(void *p_context, const void *const *p_args, void *r_result) {
	const Function &f = *static_cast<const Function *>(p_context);
	if (f.result == Way::BOOL) {
		*static_cast<Slot *>(r_result) = 0; // The engine writes one byte of it.
	}
	call(f, p_args, r_result);
}

uint32_t run_request(exec::Thread &, void *p_context, const Slot *p_args, Slot *r_payload) {
	const Function &f = *static_cast<const Function *>(p_context);
	const void *args[MAX_ARGS];
	Object *objects[MAX_ARGS];
	for (size_t i = 0; i < f.args.size(); i++) {
		const Slot *at = p_args + f.offsets[i];
		args[i] = at;
		if (f.args[i] == Way::OBJECT) {
			objects[i] = static_cast<Object *>(*at ? gdextension_interface::object_get_instance_from_id(*at) : nullptr);
			args[i] = &objects[i];
		} else if (f.args[i] == Way::PACKED) {
			args[i] = packed_at(f.types[i], at);
		}
	}
	Slot out[MAX_NATIVE_WIDTH] = {};
	if (f.fails) {
		Handed given(*static_cast<const Array *>(args[1]));
		const bool signal = f.types[0] == Variant::SIGNAL;
		Callable target;
		if (!signal) {
			target = *static_cast<const Callable *>(args[0]);
		}
		if (!(signal ? given.prepare(*static_cast<const Signal *>(args[0])) : given.prepare(target))) {
			*r_payload = fault_slot(FaultKind::ObjectFreed);
			return 1;
		}
		// Signal.emit and Callable.call_deferred consume the checked arguments.
		f.method(signal ? const_cast<void *>(args[0]) : &target, reinterpret_cast<const void *const *>(given.at.data()), out, int32_t(given.at.size()));
		return 0;
	}
	// The engine assigns its result to a value that is there already.
	if (const auto empty = native(f.result_type).empty; f.gives && empty && f.row->kind != Builtin::CONSTRUCTOR) {
		empty(out, nullptr);
	}
	call(f, args, out);
	if (!f.gives) {
		return 0;
	}
	switch (f.result) {
		case Way::IN_PLACE:
		case Way::BOOL:
		case Way::HELD: // It moves, and its hold with it.
			std::copy_n(out, f.width, r_payload);
			break;
		case Way::PACKED:
			share_packed(f.result_type, out, r_payload);
			native(f.result_type).destroy(out);
			break;
		case Way::OBJECT: {
			const GDExtensionObjectPtr object = *reinterpret_cast<const GDExtensionObjectPtr *>(out);
			// The engine returns a borrowed pointer (6b1d992, callable.cpp:159,490
			// and variant_utility.cpp:1124). The program keeps the result.
			const ObjectRef ref(object ? gdextension_interface::object_get_instance_id(object) : 0, 0);
			const bool held = object && hold_object(ref.id);
			give(r_payload, ref);
			if (f.optional) {
				OptionOut{ *f.optional, r_payload }.set(held);
			}
			break;
		}
	}
	return 0;
}

const Builtin *find(const std::string &p_name) {
	const Builtin *end = BUILTINS + std::size(BUILTINS);
	// builtin_rows.py sorts them by name.
	const Builtin *at = std::lower_bound(BUILTINS, end, p_name, [](const Builtin &p_row, const std::string &p_wanted) { return p_wanted.compare(p_row.name) > 0; });
	return at != end && p_name == at->name ? at : nullptr;
}

// The engine's function of the row, on operands and a result of these types.
std::unique_ptr<Function> function_of(const Builtin &p_row, const std::vector<const Type *> &p_params, const Type *p_result) {
	auto made = std::make_unique<Function>();
	Function &f = *made;
	f.row = &p_row;
	f.fails = std::strstr(p_row.line, " failed(Fault) ") != nullptr;
	uint32_t at = 0;
	for (const Type *t : p_params) {
		f.args.push_back(way_of(*t));
		f.types.push_back(engine_type(*t));
		f.offsets.push_back(at);
		at += t->width;
	}
	if (p_result) {
		f.gives = true;
		const Type *object = maybe_object(*p_result);
		const Type &given = object ? *object : *p_result;
		f.optional = object ? p_result : nullptr;
		f.result = way_of(given);
		f.width = p_result->width;
		f.result_type = engine_type(given);
	}
	const GDExtensionVariantType type = GDExtensionVariantType(p_row.type);
	const StringName what(p_row.what);
	switch (p_row.kind) {
		case Builtin::METHOD:
		case Builtin::METHOD_ANY:
		case Builtin::STATIC:
		case Builtin::STATIC_ANY:
			f.method = gdextension_interface::variant_get_ptr_builtin_method(type, what._native_ptr(), p_row.which);
			break;
		case Builtin::CONSTRUCTOR:
			f.constructor = gdextension_interface::variant_get_ptr_constructor(type, int32_t(p_row.which));
			break;
		case Builtin::OPERATOR: {
			const Variant::Type right = p_params.size() > 1 ? engine_type(*p_params[1]) : Variant::NIL;
			f.evaluator = gdextension_interface::variant_get_ptr_operator_evaluator(GDExtensionVariantOperator(p_row.which), type, GDExtensionVariantType(right));
			break;
		}
		case Builtin::MEMBER:
			f.getter = gdextension_interface::variant_get_ptr_getter(type, what._native_ptr());
			break;
		case Builtin::WITH_MEMBER:
			f.setter = gdextension_interface::variant_get_ptr_setter(type, what._native_ptr());
			break;
		case Builtin::AXIS:
			f.indexed_getter = gdextension_interface::variant_get_ptr_indexed_getter(type);
			break;
		case Builtin::WITH_AXIS:
			f.indexed_setter = gdextension_interface::variant_get_ptr_indexed_setter(type);
			break;
		case Builtin::CONSTANT: {
			Variant value;
			gdextension_interface::variant_get_constant_value(type, what._native_ptr(), value._native_ptr());
			lend_item(*p_result, value, f.constant);
			break;
		}
		case Builtin::UTILITY:
		case Builtin::UTILITY_ANY:
			f.utility = gdextension_interface::variant_get_ptr_utility_function(what._native_ptr(), p_row.which);
			break;
		case Builtin::DIVIDE_ITEMS:
		case Builtin::DIVISOR_OK:
			break;
	}
	return made;
}

} // namespace

bool has_builtin(const std::string &p_name) {
	return find(p_name) != nullptr;
}

const void *bind_builtin(const std::string &p_name, const std::string &p_text, const std::vector<const Type *> &p_params, const Type *p_result, std::string &r_error) {
	const Builtin *row = find(p_name);
	if (!row || p_text != row->line) {
		r_error = p_text + ": " + (row ? "the run time's line is " + std::string(row->line) : "the run time has no " + p_name);
		return nullptr;
	}
	static std::mutex mutex;
	static std::map<std::pair<const Builtin *, const Type *>, std::unique_ptr<Function>> all;
	std::lock_guard<std::mutex> lock(mutex);
	std::unique_ptr<Function> &made = all[{ row, p_result }];
	if (!made) {
		made = function_of(*row, p_params, p_result);
	}
	if (!made->found()) {
		r_error = "this engine has no " + p_name + " as " + row->line;
		return nullptr;
	}
	return made.get();
}

const PrimCall BUILTIN_PRIM = run_prim;
const AskCall BUILTIN_ASK = run_request;

} // namespace petrichor::library
