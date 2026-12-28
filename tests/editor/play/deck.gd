extends "driver.gd"

# A new run, its deck view, the first battle, one card and the next turn. The map and the order of
# the cards are random.

var battle: Node
var hand: Node
var amount: int


func play():
	for part: Callable in [start, open_deck, enter_battle, deal, play_card, end_turn]:
		var wrong = await part.call()
		if wrong != "":
			return wrong
	return ""


func start():
	seed(1)
	var wrong := click("VBoxContainer/NewRun")
	if wrong:
		return wrong
	await frames(4)
	wrong = click("StartButton")
	if wrong:
		return wrong
	if not await until(func(): return scene() != null and scene().has_node("Map"), 60):
		return "no map after the choice of a character"
	print("PLAY run started")
	return ""


func open_deck():
	var view = scene().get_node("TopBar/DeckView")
	var shown = view.get_node("MarginContainer/VBoxContainer/ScrollContainer/Cards")
	var number: String = scene().get_node("TopBar/BarItems/DeckButton/Counter").text
	var wrong := click("TopBar/BarItems/DeckButton")
	if wrong:
		return wrong
	await frames(4)
	var title: String = view.get_node("MarginContainer/VBoxContainer/Title").text
	if not view.visible or title != "Deck" or shown.get_child_count() == 0 or number != str(shown.get_child_count()):
		return "the deck view shows %d cards under %s, the counter %s" % [shown.get_child_count(), title, number]
	var there = shown.get_children().map(func(item): return item.card.id)
	var wanted = view.card_pile.cards.map(func(card): return card.id)
	if there != wanted:
		return "the deck view shows %s, the deck has %s" % [there, wanted]
	wrong = click("TopBar/DeckView/BackButton")
	if wrong:
		return wrong
	await frames(4)
	if view.visible:
		return "the deck view stays open"
	print("PLAY deck shown in its order")
	return ""


# The game does not let the host read whether a room is open. Its setter plays "highlight".
func is_open(room: Node) -> bool:
	return room.get_node("AnimationPlayer").assigned_animation == "highlight"


func enter_battle():
	var map = scene().get_node("Map")
	var rooms = map.get_node("Visuals/Rooms").get_children()
	# map_generator puts the first row at y from 0 to 5, and each other one 25 higher.
	var row = rooms.filter(func(room): return room.position.y >= 0.0)
	var open = rooms.filter(is_open)
	print("NOTE %d rooms, %d in the first row, %d open" % [rooms.size(), row.size(), open.size()])
	if open.size() < 2 or open != row:
		return "the open rooms are not the first row"
	open[0].input_event.emit(get_tree().root, left_button(true), 0)
	if open[0].get_node("AnimationPlayer").assigned_animation != "select" or rooms.any(is_open):
		return "a click does not choose the room"
	var current = scene().get_node("CurrentView")
	if not await until(func(): return current.get_child_count() > 0, 150):
		return "the room leads to no view"
	battle = current.get_child(0)
	if battle.scene_file_path != "res://scenes/battle/battle.tscn" or map.visible:
		return "no battle in the place of the map, but " + battle.scene_file_path
	print("PLAY battle entered")
	return ""


func counter(button: String) -> int:
	return int(battle.get_node("BattleUI/" + button + "/Counter").text)


func deal():
	hand = battle.get_node("BattleUI/Hand")
	var end = battle.get_node("BattleUI/EndTurnButton")
	amount = hand.char_stats.cards_per_turn
	var seen := []
	var dealt := func():
		if seen.is_empty() or seen.back() != hand.get_child_count():
			seen.append(hand.get_child_count())
		return seen.back() >= amount
	if not await until(dealt, 200) or amount < 1 or seen != range(seen[0], amount + 1):
		return "the cards do not come one by one: %s of %d" % [seen, amount]
	if not await until(func(): return not end.disabled and hand.get_children().all(func(card): return not card.disabled), 60):
		return "the hand cannot be played"
	var left = scene().get_node("TopBar/DeckView").card_pile.cards.size() - amount
	if counter("DrawPileButton") != left or counter("DiscardPileButton") != 0 or battle.get_node("EnemyHandler").get_child_count() == 0:
		return "wanted %d cards to draw, none discarded and an enemy" % left
	print("NOTE hand ", hand.get_children().map(func(card): return card.card.id))
	print("PLAY hand dealt")
	return ""


func mana() -> int:
	return int(battle.get_node("BattleUI/ManaUI/ManaLabel").text.get_slice("/", 0))


func play_card():
	var enemy = battle.get_node("EnemyHandler").get_child(0)
	var health = enemy.get_node("StatsUI/Health/HealthLabel")
	var shield = battle.get_node("Player/StatsUI/Block/BlockLabel")
	var card = null
	for wanted in ["warrior_block", "warrior_slash", "warrior_axe_attack"]:
		for item in hand.get_children():
			if card == null and item.card.id == wanted and not item.disabled:
				card = item
	if card == null:
		return "no card that this driver can play"
	var id: String = card.card.id
	var left: int = mana() - card.card.cost
	var health_before := int(health.text)
	var shield_before := int(shield.text)

	card.mouse_entered.emit()
	card.gui_input.emit(left_button(true))
	var motion := InputEventMouseMotion.new()
	motion.position = Vector2(100, 60)
	motion.relative = Vector2(5, -5)
	get_tree().root.push_input(motion, true)
	await frames(8)
	if not is_instance_valid(card) or card.get_parent() == hand:
		return "a drag leaves the card in the hand"
	var detector = card.get_node("DropPointDetector")
	detector.area_entered.emit(battle.get_node("CardDropArea"))
	if id == "warrior_axe_attack":
		get_tree().root.push_input(motion, true)
		await frames(4)
		detector.area_entered.emit(enemy)
	get_tree().root.push_input(left_button(false), true)
	await frames(8)

	print("NOTE %s: mana %d, block %s, health %s" % [id, mana(), shield.text, health.text])
	if is_instance_valid(card) or mana() != left:
		return "the card is not paid for"
	if hand.get_child_count() != amount - 1 or counter("DiscardPileButton") != 1:
		return "the card does not go to the discard pile"
	if int(shield.text) <= shield_before if id == "warrior_block" else int(health.text) >= health_before:
		return "the card has no effect"
	print("PLAY card paid and resolved")
	return ""


func end_turn():
	var end = battle.get_node("BattleUI/EndTurnButton")
	var full: int = hand.char_stats.max_mana
	end.pressed.emit()
	await frames(4)
	if not end.disabled:
		return "the turn does not end"
	if not await until(func(): return not end.disabled and hand.get_child_count() == amount, 600):
		return "the enemies do not give the turn back"
	if mana() != full or counter("DiscardPileButton") != amount:
		return "the next turn begins with mana %d and %d discarded" % [mana(), counter("DiscardPileButton")]
	print("PLAY next turn")
	return ""
