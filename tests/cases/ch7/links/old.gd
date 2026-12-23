extends Node

signal done

func old() -> void:
	done.emit()
