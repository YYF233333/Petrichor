extends "driver.gd"

# Changes the weapon twice, and shoots an enemy twice, which kills it.

var detached := []


func play():
	await frames(24)
	for part: Callable in [change_weapons, shoot, clean_up]:
		var wrong = await part.call()
		if wrong != "":
			return wrong
	return ""


func press(action: String) -> void:
	Input.action_press(action)
	await get_tree().process_frame
	Input.action_release(action)


func change_weapons():
	var weapons = scene().get_node("Player").get("weapons")
	var crosshair = scene().get_node("HUD/Crosshair")
	var holder = scene().get_node("Player/Head/Camera/SubViewportContainer/SubViewport/CameraItem/Container")
	if weapons.size() != 2 or crosshair.texture != weapons[0].crosshair or holder.get_child_count() != 1:
		return "the game does not begin with the first of two weapons"
	for index in [1, 0]:
		detached.append(holder.get_child(0))
		await press("weapon_toggle")
		await frames(14)
		if crosshair.texture != weapons[index].crosshair or holder.get_child_count() != 1 or holder.get_child(0) == detached.back():
			return "weapon %d does not take the place of the other" % index
		print("PLAY weapon %d in hand" % index)
	return ""


func shoot():
	var enemy = scene().get_node("Enemies/enemy-flying")
	var cooldown = scene().get_node("Player/Cooldown")
	var ray = scene().get_node("Player/Head/Camera/RayCast")
	enemy.set_process(false)
	var centre: Vector3 = enemy.get_node("CollisionShape3D").global_position - enemy.global_position
	for shot in 2:
		if not await until(func(): return cooldown.is_stopped(), 120):
			return "the weapon does not cool down"
		enemy.global_position = ray.global_position - 2.0 * ray.global_basis.z - centre
		await get_tree().physics_frame
		await get_tree().process_frame
		ray.force_raycast_update()
		if ray.get_collider() != enemy:
			return "the enemy is not in the line of fire, but %s" % ray.get_collider()
		await press("shoot")
		await frames(3)
		var impact := get_tree().root.get_children().any(func(node): return node.scene_file_path == "res://objects/impact.tscn")
		if cooldown.is_stopped() or not impact:
			return "shot %d hits nothing" % shot
		if is_instance_valid(enemy) != (shot == 0):
			return "the enemy is %s after shot %d" % ["alive" if is_instance_valid(enemy) else "gone", shot]
		print("PLAY shot %d hit" % shot)
	return ""


# The game takes the model of the last weapon out of the tree and never frees it. With the dummy
# renderer an export of it crashes as it ends, so what is left here is freed. Sounds that still play
# as the engine ends count as leaks.
func clean_up():
	detached = detached.filter(func(node): return is_instance_valid(node) and node.get_parent() == null)
	print("NOTE %d weapon models outside of the tree" % detached.size())
	for node in detached:
		node.free()
	detached.clear()
	scene().get_node("Player/SoundFootsteps").stop()
	for sound in get_tree().root.get_node("Audio").get_children():
		sound.stop()
	await frames(2)
	return ""
