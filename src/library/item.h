#pragma once

#include "library/native.h"
#include "library/value.h"

// Values of the language in a container of the engine, or in a Variant. A
// container that others can share is the engine's from the start (spec
// §6.1.2 point 2), so an item can be anything that they have put there, and
// each read checks it against the type (§6.1.2 point 2).

namespace petrichor::library {

// Where a value meets the host (spec §6.1.1, §6.1.2).
enum class Place {
	VALUE, // By itself: an argument, a result, a property.
	ITEM, // In a container that the two share, where a function is a Callable.
	KEY, // In a dictionary that they share.
};

// Whether the values of the type have a form of the engine's own there that says all of them.
// The compiler asks `crosses` in lean/Front/Build/Emit/Rows.lean, which has to say the same.
bool crosses(const Type &p_type, Place p_place = Place::VALUE);
inline bool is_native_table(const Type &p_key, const Type &p_value) {
	return crosses(p_key, Place::KEY) && crosses(p_value, Place::ITEM);
}
// Whether the host can call a function of the type, also for its result if `p_returns`.
bool is_callable(const Type &p_function, bool p_returns);

inline bool can_be_nil(const Type &p_type) {
	return is_option(p_type) || (p_type.kind == exec::ValueKind::ENGINE && p_type.engine == Variant::NIL);
}

inline std::string data_field(const exec::Case &p_case, const exec::Part &p_part) {
	return p_part.name.empty() ? (p_case.tag == "Err" ? "error" : "value") : p_part.name;
}

// New containers of the engine, typed for these items.
godot::Array new_array(const Type &p_item);
godot::Dictionary new_dictionary(const Type &p_key, const Type &p_value);
godot::Dictionary same_typed_dictionary(const godot::Dictionary &p_from);

// One rule for looking up a key in a host Dictionary (spec §6.1.2 points 2-3).
enum class KeyLookup {
	MISS,
	DIRECT,
	BYPASS,
};
KeyLookup prepare_key(const godot::Dictionary &p_table, const Variant &p_key, Variant &r_converted, const Variant *&r_out);
bool dict_has_key(const godot::Dictionary &p_table, const Variant &p_key);
bool dict_get_key(const godot::Dictionary &p_table, const Variant &p_key, Variant &r_value);
bool dict_erase_key(godot::Dictionary &r_table, const Variant &p_key, Variant *r_key = nullptr, Variant *r_value = nullptr);
bool dict_put_untyped_gone(godot::Dictionary &r_table, const Variant &p_key, Variant &r_value, bool p_replace);
bool store_untyped_entry(godot::Dictionary &r_table, const Variant &p_key, Variant &r_value);
bool needs_key_bypass(const godot::Dictionary &p_table, const Variant &p_key);
bool populate_typed(godot::Dictionary &r_target, const std::vector<std::pair<Variant, Variant>> &p_entries);
void clear_dict_stash();

// Exchange a checked value with the current entry, creating it if missing. Both are as the
// table keeps them: the engine's own values where the table is bare or shared (is_native_table),
// and what stored_key() and mapped_value() make in a private one.
void swap_stored(godot::Dictionary &r_table, const Variant &p_key, Variant &r_value);

// Whether the type has a value for a member without one (spec §2.2) that the
// library can make.
bool has_default(const Type &p_type);

// Whether the library can keep values of the type and what is in them; else
// the type that it cannot.
bool is_ready(const Type &p_type, std::string &r_why);

// Non-native values remain in their typed slots, private to the script container.
std::optional<Lent> boxed_item(const Variant &p_value);
Variant into_element(Owned &&p_value);
Variant probe_key(Lent p_value);
Variant stored_key(Owned &&p_value);
std::optional<Variant> freeze_key(Lent p_key);
std::optional<Variant> copy_entry(const Variant &p_key, const Variant &p_value);
Variant mapped_value(const Variant &p_key, Owned &&p_value);
const Variant &key_of_entry(const Variant &p_value);
bool lend_element(const Type &p_type, const Variant &p_value, Slot *r_slots);
bool take_element(const Type &p_type, Variant &r_value, Slot *r_slots);

enum class ItemUse {
	RECEIVE,
	PROBE,
	DECODE,
	TYPED,
};

// The value that the Variant holds, lent: its slots hold no hold of their own
// and last as long as the Variant keeps the value. False where it is no value
// of the type.
bool lend_item(const Type &p_type, const Variant &p_value, Slot *r_slots, ItemUse p_use = ItemUse::RECEIVE);

FaultKind check_item(Lent p_value, bool p_key = false);

// The value as a Variant with a hold of its own.
Variant to_item(const Type &p_type, const Slot *p_slots);
// An object that is gone, as to_item() gives it: with its ObjectID, and without the pointer, which
// the engine would follow (core/variant/variant.h:174-176; 6b1d992).
Variant gone_item(Slot p_id);
bool is_gone(const Variant &p_value);

// Takes the value out of the Variant, which is NIL afterwards. False where it
// is no value of the type; the Variant keeps it then.
bool take_item(const Type &p_type, Variant &r_value, Slot *r_slots, ItemUse p_use = ItemUse::RECEIVE);

// The entries of a dictionary in their order. A key alone does not lead to each
// value: a debug build of the engine takes that of an object that is gone for
// none of the dictionary's type, and gives the default of the value's type
// (core/variant/dictionary.cpp:123-132; 6b1d992).
class Entries {
	const godot::Array keys, values;

	static const godot::Variant &at(const godot::Array &p_array, int64_t p_index) {
		return *static_cast<const godot::Variant *>(godot::gdextension_interface::array_operator_index_const(&p_array, p_index));
	}

public:
	const int64_t size;

	explicit Entries(const godot::Dictionary &p_table) :
			keys(p_table.keys()), values(p_table.values()), size(keys.size()) {}

	const godot::Variant &key(int64_t p_index) const { return at(keys, p_index); }
	const godot::Variant &value(int64_t p_index) const { return at(values, p_index); }
};

// Whether all that is in a container from the host now can be read as the type
// has it: what the engine's own type does not say, such as null where the
// language allows none, an object of another script, a number outside of an
// enum. An object that is gone is no fault where the host hands the container
// over (spec §6.1.2 points 1 to 3), and one where `is` asks (§3.1.3 point 3).
bool is_sound(const Type &p_type, const Slot *p_container, ItemUse p_use = ItemUse::RECEIVE);
bool is_sound_item(const Type &p_type, const Variant &p_item, ItemUse p_use);

// What a typed container of the engine is typed with, for these items.
struct Tag {
	int64_t type = Variant::NIL; // NIL: any Variant.
	StringName class_name;
	Variant script;
};
Tag tag_of(const Type &p_type);

// Turns the value into one for a place that is typed so, as far as the language
// converts without being asked (spec §6.1.2 point 1); false where it does not.
bool receive(const Tag &p_tag, Variant &r_value);
// A new packed array with each item as receive() makes it; false where one does not convert.
bool packed_of(const Type &p_type, const godot::Array &p_items, Slot *r_slot);
// A copy of the value in which each container is read-only (spec §4.4.4).
Variant frozen_copy(const Variant &p_value);
godot::Array unpack_array(const godot::Array &p_items);
// Copy packed storage crossing a read-only boundary, including inside a boxed value.
bool hand_out(Variant &r_item);
// Whether the object's script is this one or derives from it.
bool has_script(const godot::Object *p_object, const Variant &p_script);

// The adapter's: a reference of the class to the object, formed with the
// binding that it has now (spec §6.1.2 point 2), or false where it has none
// of the class; and the engine class and the script of the class.
bool lend_reference(const Type &p_class, uint64_t p_object, Slot *r_slots);
Tag class_tag(const Type &p_class);
// Whether the script of the class can be had, which the engine types a
// container of its objects by.
bool knows_class(const Type &p_class);
// Whether the root that the scene has now is one of the class, by what the scene stores and
// without an instance of it (spec §6.6.3.1).
bool has_root(uint64_t p_scene, const Type &p_class);
// Whether the script instance is there that a reference was formed with.
bool binding_holds(uint64_t p_binding);
bool pet_matches_tag(uint64_t p_object, const StringName &p_class, const Variant &p_script);
bool signal_visible(const TypedSignal &p_signal);
// Whether each member that must have a value has one, in the script instance of the object and in
// those of all nodes below it, and of the resources that were copied with it (spec §5.1.2 point 2,
// §6.6.3 point 1).
bool is_complete(uint64_t p_object);
// While the engine copies resources on this thread: the script instances that it makes for the copies.
// Code of a script that runs meanwhile makes others.
class Copying {
	Copying *const outer;

public:
	std::vector<uint64_t> made;

	Copying();
	~Copying();
	Copying(const Copying &) = delete;
	Copying &operator=(const Copying &) = delete;
	// Whether each member that must have a value has one in all of them.
	bool is_complete() const;
	// If not, is_complete() says so of p_copy, which the others came with.
	void finish(uint64_t p_copy) const;
};
// The program no longer makes the object that object.new has given it: an error that ends the
// run leaves it alone from here on.
void end_making(uint64_t p_object);
// What a `_to_string` of the language gives for the object, also as that goes, or none.
std::optional<Or<String>> script_text(uint64_t p_object);
// The function as the engine has it, for whoever calls it to get its result.
Callable callable_of(Lent p_function);
// The function of the language that the Callable calls, or none.
std::optional<Lent> function_in(const Callable &p_callable);
// The function as p_type if the Callable grants that signature, excluding signal bridges (§6.3.3).
std::optional<Lent> granted_in(const Callable &p_callable, const Type &p_type);
void set_by_name(godot::Object *p_object, const godot::StringName &p_property, const godot::Variant &p_value);

} // namespace petrichor::library
