extends Node

func _ready():
	var node := get_parent().get_child(0)
	var ordinary: Callable = node.exposed()
	var bridge: Callable = node.renamed.get_connections()[0].callable
	print(node.renamed.is_connected(ordinary))
	print(ordinary.call())
	print(bridge.call() == null)
	print(ordinary.call())
	node.renamed.disconnect(ordinary)
	print(node.renamed.is_connected(bridge))
	var counter = node.counter()
	print(counter == ordinary, " ", node.boxed() == ordinary)
	if counter is Callable:
		print(counter.call())
	var action = node.through_native()
	if action is Callable:
		print(action.call())
	var held = node.holder().read()
	if held is Callable:
		print(held.call())
