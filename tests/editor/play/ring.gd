extends "driver.gd"

# Starts a level of the breakout game, serves a ball, and lets it fly.


func ammo() -> int:
	return int(scene().get_node("UI/Hud/Ammo").text.trim_prefix("Ammo: "))


func play():
	for autoload in ["BreakoutManager", "ValueManager", "Utility", "ResourceManager"]:
		var script = get_tree().root.get_node(autoload).get_script()
		if script == null or script.resource_path.get_extension() != "pet":
			return "%s does not run a .pet script" % autoload
	if get_tree().root.has_node("DialogueManager"):
		return "the dialogue plugin is there"
	print("PLAY autoloads ready")

	var level := scene()
	var balls = level.get_node("Balls")
	if not await until(func(): return balls.get_child_count() == 1, 30):
		return "the level begins with %d balls" % balls.get_child_count()
	var first = balls.get_child(0)
	var place: Vector2 = first.position
	print("NOTE %d bricks, health %s, ammo %d" % [level.get_node("Level/Bricks").get_child_count(), level.get_node("UI/Status/Health/HealthBar/HealthInfo").text, ammo()])
	if not await until(func(): return is_instance_valid(first) and first.position.distance_to(place) > 1.0, 30):
		return "the first ball does not move"
	print("PLAY ball in flight")

	var before := ammo()
	Input.action_press("shoot")
	await frames(3)
	Input.action_release("shoot")
	await frames(4)
	if ammo() != before - 1 or is_instance_valid(first) or balls.get_child_count() != 1:
		return "a shot leaves ammo %d of %d and %d balls" % [ammo(), before, balls.get_child_count()]
	print("PLAY ball served")

	await frames(110)
	if scene() != level:
		return "the level ended"
	print("NOTE ammo %d, goal %s" % [ammo(), level.get_node("UI/Hud/Goal").text.replace("\n", " ")])
	print("PLAY level goes on")
	return ""
