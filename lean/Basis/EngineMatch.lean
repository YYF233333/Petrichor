import Basis.Form

/- What Godot answers about `match` (03 §3.8). -/

namespace Basis.Godot

asked MatchNone : "static func f():\n\tmatch 5:\n\t\t1: return \"one\"\n\treturn \"none\"\n" => "none"
/-- A variable takes whatever is there, also `null`. -/
asked MatchNull : "static func f():\n\tvar v: Variant = null\n\tmatch v:\n\t\tvar x: return [x]\n" => "[<null>]"
/-- A value pattern goes by the kind of the value, and a text is its name. -/
asked MatchKinds : "static func g(v):\n\tmatch v:\n\t\t\"a\": return \"text\"\n\t\t1: return \"int\"\n\t\t1.0: return \"float\"\n\treturn \"none\"\nstatic func f(): return [g(&\"a\"), g(\"a\"), g(1), g(1.0)]\n" => "[\"text\", \"text\", \"int\", \"float\"]"
asked MatchFloatByInt : "static func f():\n\tmatch 1.0:\n\t\t1: return \"same\"\n\treturn \"none\"\n" => "none"
/-- A `Variant` for a pattern goes by its kind too. -/
asked MatchVariantPattern : "static func g(x: float, v: Variant):\n\tmatch x:\n\t\tv: return \"same\"\n\treturn \"none\"\nstatic func f(): return [g(1.0, 1), g(1.0, 1.0)]\n" => "[\"none\", \"same\"]"
/-- A name is the value that it has when the branch is tried. -/
asked MatchVariable : "static func f():\n\tvar n := 3\n\tmatch 3:\n\t\tn: return \"same\"\n\treturn \"none\"\n" => "same"
/-- The length counts, unless `..` stands at the end. -/
asked MatchArray : "static func f():\n\tmatch [1, 2, 3]:\n\t\t[1, 2]: return \"two\"\n\t\t[1, ..]: return \"open\"\n" => "open"
asked MatchTyped : "static func f():\n\tvar ints: Array[int] = [1]\n\tmatch ints:\n\t\t[1]: return \"items\"\n\treturn \"none\"\n" => "items"
/-- A packed array is no array to a pattern. -/
asked MatchPacked : "static func f():\n\tmatch PackedInt32Array([1]):\n\t\t[1]: return \"items\"\n\treturn \"none\"\n" => "none"
asked MatchWithin : "static func f():\n\tmatch [[1]]:\n\t\t[[var x]]: return x\n" => "1"
/-- As many entries as the pattern has keys, unless `..` stands at the end. A key alone asks whether it is there. -/
asked MatchDictionary : "static func g(d):\n\tmatch d:\n\t\t{\"a\": 1}: return \"exact\"\n\t\t{\"b\"}: return \"key\"\n\t\t{\"a\": var x, ..}: return x\nstatic func f(): return [g({\"a\": 1}), g({\"b\": 5}), g({\"a\": 2, \"b\": 3}), g({&\"a\": 1})]\n" => "[\"exact\", \"key\", 2, \"exact\"]"
/-- A key that stands twice counts for two entries, also with `..`, which asks for at least as many as there are keys. -/
asked MatchKeyTwice : "static func f():\n\tvar out := []\n\tmatch {\"a\": 1}:\n\t\t{\"a\": 1, \"a\": 1}: out.append(\"closed\")\n\tmatch {\"a\": 1}:\n\t\t{\"a\": 1, \"a\": 1, ..}: out.append(\"open\")\n\treturn out\n" => "[]"
asked MatchFreed : "static func f():\n\tvar n := Node.new()\n\tn.free()\n\tmatch n:\n\t\tnull: return \"null\"\n\t\t_: return \"other\"\n" => "other"
asked MatchNoNumber : "static func f():\n\tmatch NAN:\n\t\tNAN: return \"same\"\n\treturn \"none\"\n" => "none"
asked MatchGuard : "static func g(v):\n\tmatch v:\n\t\tvar x when x > 1: return \"big\"\n\t\t1, 2: return \"small\"\nstatic func f(): return [g(1), g(2)]\n" => "[\"small\", \"big\"]"
asked MatchBindOr : "static func g(v):\n\tmatch v:\n\t\tvar x, 1: return x\n" => "refused" saying "3: Parse Error: Cannot use a variable bind with multiple patterns."
asked MatchShadow : "static func f():\n\tvar x := 1\n\tmatch 2:\n\t\tvar x: return x\n" => "refused" saying "4: Parse Error: There's already a variable named \"x\" in this scope."
/-- It does not count the cases: with both truth values, and with both cases of an enum, it takes a way out for possible. -/
asked MatchTruthValues : "static func g(b: bool) -> int:\n\tmatch b:\n\t\ttrue: return 1\n\t\tfalse: return 2\n" => "refused" saying "1: Parse Error: Not all code paths return a value."
asked MatchEnumCases : "enum E { A, B }\nstatic func g(e: E) -> int:\n\tmatch e:\n\t\tE.A: return 1\n\t\tE.B: return 2\n" => "refused" saying "2: Parse Error: Not all code paths return a value."
/-- And it does not say that a case is missing. -/
asked MatchMissing : "enum E { A, B }\nstatic func g(e: E):\n\tmatch e:\n\t\tE.A: return 1\nstatic func f(): return g(E.B)\n" => "<null>"
asked MatchElse : "static func g(b: bool) -> int:\n\tmatch b:\n\t\t_: return 1\nstatic func h(b: bool) -> int:\n\tmatch b:\n\t\tvar x: return 1\n" => "compiles"
asked MatchOpenAll : "static func g(a: Array) -> int:\n\tmatch a:\n\t\t[..]: return 1\n" => "refused" saying "1: Parse Error: Not all code paths return a value."
/-- A branch that nothing reaches is taken without a word. -/
asked MatchAfterAll : "static func f():\n\tmatch 1:\n\t\t_: return \"any\"\n\t\t1: return \"one\"\n" => "any"

end Basis.Godot
