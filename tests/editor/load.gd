extends MainLoop


func _initialize() -> void:
	for path in OS.get_cmdline_user_args():
		var script = ResourceLoader.load(path)
		if script is Script and (script.can_instantiate() or script.is_abstract()):
			print("loaded ", path)


func _process(_delta: float) -> bool:
	return true
