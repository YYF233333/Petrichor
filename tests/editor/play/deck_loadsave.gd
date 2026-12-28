extends "driver.gd"

# Goes on with the run that deck.gd has left, in a process of its own.


func play():
	if not FileAccess.file_exists("user://savegame.tres"):
		return "the first process saved no game"
	var wrong := click("VBoxContainer/Continue")
	if wrong:
		return wrong
	print("PLAY save found")
	var in_view := func(): return scene() != null and scene().has_node("CurrentView") and scene().get_node("CurrentView").get_child_count() > 0
	if not await until(in_view, 150):
		return "the saved run has no view"
	var battle = scene().get_node("CurrentView").get_child(0)
	if battle.scene_file_path != "res://scenes/battle/battle.tscn":
		return "the saved run goes on in " + battle.scene_file_path
	var cards: int = scene().get_node("TopBar/DeckView").card_pile.cards.size()
	if cards != 10:
		return "the saved deck has %d cards, not the 10 of a new run" % cards
	var hand = battle.get_node("BattleUI/Hand")
	var end = battle.get_node("BattleUI/EndTurnButton")
	if not await until(func(): return hand.get_child_count() == hand.char_stats.cards_per_turn and not end.disabled, 300):
		return "the hand is not dealt"
	print("PLAY battle restored")
	return ""
