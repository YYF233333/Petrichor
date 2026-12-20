extends SceneTree

# int_loop of benchmarks/project in GDScript and as Core-K, with the check of
# the literal divisor 7 and without it, in one process: one warm-up, then
# five samples each, the order turning each round. Prints one JSON line.

const N := 2_000_000
const RUNS := 5


func _initialize() -> void:
	PetExecTest.allow_unadmitted(true)
	var cases := {
		"gdscript": load("res://bench/int_loop.gd").new(),
		"k_checked": load("res://k/exec-k-step1-int_loop.petk").new(),
		"k_unchecked": load("res://k/exec-k-step1-int_loop_unchecked.petk").new(),
	}
	var names := cases.keys()
	var samples := {}
	var results := {}
	for name in names:
		samples[name] = []
		results[name] = []
	for round in RUNS + 1:
		for i in names.size():
			var name: String = names[(round + i) % names.size()]
			var start := Time.get_ticks_usec()
			var result: Variant = cases[name].call("run", N)
			var usec := Time.get_ticks_usec() - start
			results[name].append(result)
			if round > 0:
				samples[name].append(usec)
	var out := { "engine": Engine.get_version_info().string, "iterations": N }
	for name in names:
		var sorted: Array = samples[name].duplicate()
		sorted.sort()
		out[name] = { "usec": samples[name], "min_ns_per_iteration": sorted[0] * 1000.0 / N, "median_ns_per_iteration": sorted[RUNS / 2] * 1000.0 / N, "results": results[name] }
	print("bench: " + JSON.stringify(out))
	quit()
