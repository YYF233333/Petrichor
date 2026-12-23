# https://github.com/SlayHorizon/godot-tiny-mmo/blob/f4ed04f20963c3285117e58b1149fa1117658d3c/source/common/gameplay/items/inventory.gd
# lines 18 to 123. MIT License, Copyright (c) 2025-2026 slayhorizon: see README.md.

class_name Inventory
static func normalize(raw: Dictionary) -> Dictionary:
	var out: Dictionary
	for key in raw:
		var slot: Dictionary = raw[key]
		var clean: Dictionary = {
			"id": int(slot.get("id", 0)),
			"a": int(slot.get("a", 1)),
		}
		if slot.get("p", false):
			clean["p"] = true
		out[int(key)] = clean
	return out


## Pin or unpin a slot (pinned items render first in the bag UI). No-op on a
## missing slot. Returns true if the slot exists.
static func set_pinned(inventory: Dictionary, slot_uid: int, pinned: bool) -> bool:
	if not inventory.has(slot_uid):
		return false
	if pinned:
		inventory[slot_uid]["p"] = true
	else:
		inventory[slot_uid].erase("p")
	return true


## Add an item to the inventory, stacking when the item allows it.
static func add_item(inventory: Dictionary, item_id: int, amount: int = 1) -> void:
	if item_id <= 0 or amount <= 0:
		return

	# `as Item` so a bad index entry (e.g. an id pointing at a PackedScene) yields
	# null instead of crashing the server on the strict assignment.
	var item: Item = ContentRegistryHub.load_by_id(&"items", item_id) as Item
	# Unknown items default to non-stackable (own slot) to stay safe.
	var stackable: bool = item != null and item.is_stackable()

	if stackable:
		for slot_uid in inventory:
			if int(inventory[slot_uid].get("id", 0)) == item_id:
				inventory[slot_uid]["a"] = int(inventory[slot_uid].get("a", 0)) + amount
				return
		# TODO: respect stack_limit by splitting into multiple slots when needed.

	inventory[next_uid(inventory)] = {"id": item_id, "a": amount}


## Remove up to `amount` from a slot, erasing the slot when it empties.
## Returns the amount actually removed (0 if the slot is missing).
static func remove_from_slot(inventory: Dictionary, slot_uid: int, amount: int = 1) -> int:
	if amount <= 0 or not inventory.has(slot_uid):
		return 0
	var have: int = int(inventory[slot_uid].get("a", 0))
	var removed: int = min(have, amount)
	var left: int = have - removed
	if left > 0:
		inventory[slot_uid]["a"] = left
	else:
		inventory.erase(slot_uid)
	return removed


## Remove one of the first slot holding the given item id. Returns true if removed.
static func remove_one_by_id(inventory: Dictionary, item_id: int) -> bool:
	for slot_uid in inventory:
		if int(inventory[slot_uid].get("id", 0)) == item_id:
			return remove_from_slot(inventory, slot_uid, 1) > 0
	return false


## Total amount of an item across all slots (used for currency / stack totals).
static func count(inventory: Dictionary, item_id: int) -> int:
	var total: int = 0
	for slot_uid in inventory:
		if int(inventory[slot_uid].get("id", 0)) == item_id:
			total += int(inventory[slot_uid].get("a", 0))
	return total


## Remove `amount` of an item across slots. No-op + false if not enough is held.
static func remove_amount_by_id(inventory: Dictionary, item_id: int, amount: int) -> bool:
	if amount <= 0 or count(inventory, item_id) < amount:
		return false
	var remaining: int = amount
	for slot_uid in inventory.keys():
		if int(inventory[slot_uid].get("id", 0)) == item_id:
			remaining -= remove_from_slot(inventory, slot_uid, remaining)
			if remaining <= 0:
				break
	return true


## True if any slot holds the given item id.
static func has_item(inventory: Dictionary, item_id: int) -> bool:
	for slot_uid in inventory:
		if int(inventory[slot_uid].get("id", 0)) == item_id:
			return true
	return false


## Next free slot uid. INT64 headroom is effectively unlimited for inventory sizes.
static func next_uid(inventory: Dictionary) -> int:
	var max_uid: int
	for slot_uid in inventory:
		max_uid = max(max_uid, int(slot_uid))
	return max_uid + 1


# --- In place of classes of other files.

class Item:
	var stacks: bool

	func _init(does_stack: bool) -> void:
		stacks = does_stack

	func is_stackable() -> bool:
		return stacks


class ContentRegistryHub:
	static func load_by_id(_kind: StringName, id: int) -> Object:
		return Item.new(id < 20) if id < 100 else null


# --- What is called.

func main() -> void:
	var bag := normalize({"1": {"id": 7.0, "a": 3.0, "p": true}, "4": {"id": 9.0}})
	print(bag)
	add_item(bag, 7, 2)
	add_item(bag, 20)
	add_item(bag, 20, 5)
	add_item(bag, 100, 1)
	add_item(bag, 0, 5)
	print(bag)
	print(count(bag, 7), " ", count(bag, 20), " ", has_item(bag, 9), " ", has_item(bag, 8))
	print(set_pinned(bag, 1, false), " ", set_pinned(bag, 99, true))
	print(remove_from_slot(bag, 1, 2), " ", remove_from_slot(bag, 4, 5), " ", remove_from_slot(bag, 4))
	print(remove_amount_by_id(bag, 20, 4), " ", remove_amount_by_id(bag, 7, 100), " ", remove_one_by_id(bag, 20))
	print(bag, " ", next_uid(bag), " ", next_uid({}))
