# https://github.com/LiGameAcademy/godot4_turn_based_combat_system/blob/b59a47a67dacc72df7b968f78532fa6d619082e7/scripts/core/battle/turn_order_manager.gd
# lines 1 to 105. MIT License, Copyright (c) 2025 老李游戏学院: see README.md.

extends Node
class_name TurnOrderManager

## 回合管理器
## 负责管理战斗回合的顺序和流程
## 包括构建回合队列、获取下一个角色、检查角色位置等

## 回合队列
var turn_queue: Array[Character] = []
## 当前行动者
var current_character: Character = null
var current_turn_index: int = -1
## 角色注册管理器
var _character_registry: BattleCharacterRegistryManager

signal turn_changed(character)				## 当回合角色改变时发出

## 初始化
## [param character_registry] BattleCharacterRegistryManager 实例
func initialize(character_registry: BattleCharacterRegistryManager) -> void:
	if not character_registry:
		push_error("TurnOrderManager requires a BattleCharacterRegistryManager reference.")
		return
	_character_registry = character_registry
	current_turn_index = 0

## 构建回合队列
func build_queue() -> void:
	turn_queue.clear()

	# 收集所有存活角色
	var all_characters: Array[Character] = []
	for player in _character_registry.get_player_team(true):
		if player.is_alive:
			all_characters.append(player)

	for enemy in _character_registry.get_enemy_team(true):
		if enemy.is_alive:
			all_characters.append(enemy)

	# 按速度排序
	all_characters.sort_custom(func(a, b): return a.speed > b.speed)
	turn_queue = all_characters

	print("回合顺序已生成: %d 个角色" % turn_queue.size())

## 队列中是否还存在下一个角色
func has_next_character() -> bool:
	return not turn_queue.is_empty()

## 获取下一个角色
## [return] 下一个角色
func get_next_character() -> Character:
	if turn_queue.is_empty():
		push_error("回合队列为空！无法获取下一个角色！")
		return null

	current_character = turn_queue.pop_front()
	current_turn_index += 1
	turn_changed.emit(current_character)
	return current_character

## 检查角色是否为玩家角色
## [param character] 要检查的角色
## [param player_characters] 玩家角色列表
## [return] 是否为玩家角色
func is_player_character(character: Character, player_characters: Array[Character]) -> bool:
	return player_characters.has(character)

## 获取剩余回合数
## [return] 剩余回合数
func get_remaining_turn_count() -> int:
	return turn_queue.size()

## 获取角色在队列中的位置
## [param character] 要检查的角色
## [return] 角色在队列中的位置
func get_character_position_in_queue(character: Character) -> int:
	return turn_queue.find(character)

## 在队列中插入角色
## [param character] 要插入的角色
## [param position] 插入位置
func insert_character_at_position(character: Character, position: int = 0) -> void:
	if position < 0 or position > turn_queue.size():
		turn_queue.append(character)
	else:
		turn_queue.insert(position, character)

	print("%s 已被插入到回合队列位置 %d" % [character.character_name, position])

## 从队列中移除角色
## [param character] 要移除的角色
## [return] 是否成功移除
func remove_character_from_queue(character: Character) -> bool:
	if turn_queue.has(character):
		turn_queue.erase(character)
		print("%s 已从回合队列中移除" % character.character_name)
		return true
	return false

## 清空队列
func clear_queue() -> void:
	turn_queue.clear()
	current_character = null


# --- In place of classes of other files.

class Character:
	var character_name: String
	var speed: int
	var is_alive: bool

	func _init(n: String, s: int, alive: bool = true) -> void:
		character_name = n
		speed = s
		is_alive = alive


class BattleCharacterRegistryManager:
	var players: Array[Character] = []
	var enemies: Array[Character] = []

	func get_player_team(_alive: bool) -> Array[Character]:
		return players

	func get_enemy_team(_alive: bool) -> Array[Character]:
		return enemies


# --- What is called.

func main() -> void:
	var registry := BattleCharacterRegistryManager.new()
	registry.players = [Character.new("Ann", 7), Character.new("Bo", 3), Character.new("Cy", 9, false)]
	registry.enemies = [Character.new("Orc", 5), Character.new("Imp", 8)]
	initialize(registry)
	turn_changed.connect(func(c): print("turn: ", c.character_name))
	build_queue()
	print(get_remaining_turn_count(), " ", get_character_position_in_queue(registry.players[0]))
	var first := get_next_character()
	print(first.character_name, " ", is_player_character(first, registry.players))
	insert_character_at_position(first, 1)
	insert_character_at_position(registry.players[2], 99)
	print(remove_character_from_queue(registry.enemies[0]), " ", remove_character_from_queue(registry.enemies[0]))
	while has_next_character():
		print(get_next_character().character_name, " ", current_turn_index)
	clear_queue()
	print(current_character == null)
