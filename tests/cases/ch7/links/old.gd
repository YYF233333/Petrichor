extends Node

signal done
signal pressed_at(line: int)

func old() -> void:
	done.emit()

func takes(line: int, column: int) -> void:
	pressed_at.emit(line, column)
