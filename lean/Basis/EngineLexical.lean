import Basis.Form

/-
What Godot answers about words, lines, blocks and the forms of declarations, statements and patterns (01). The order of
operators is in EngineRanks.lean.

`refused` does not say why, and a source can be refused for another reason than the one that is asked about. So beside each
refusal there is a source that differs from it in the one point and compiles, where there is one; and what Godot said stands behind
the answer.
-/

namespace Basis.Lexical

/-- A script whose `f()` gives a value. -/
def value (code : String) : String := "static func f():\n\treturn " ++ code ++ "\n"

/-- A script whose `f()` has these lines, one step in. -/
def run (lines : List String) : String := "static func f():\n" ++ String.join (lines.map fun line => "\t" ++ line ++ "\n")

/-- A script that writes a file of these bytes and gives what its `g()` gives. -/
def file (bytes : String) : String :=
  "static func f():\n\tvar h := FileAccess.open(\"res://written.gd\", FileAccess.WRITE)\n\th.store_buffer(PackedByteArray([" ++ bytes ++
  "]) + \"static func g(): return 'read'\\n\".to_utf8_buffer())\n\th.close()\n" ++
  "\tvar s: Variant = ResourceLoader.load(\"res://written.gd\", \"\", ResourceLoader.CACHE_MODE_IGNORE)\n" ++
  "\treturn s.g() if s is GDScript and s.can_instantiate() else \"refused\"\n"

/-! ## Files and lines -/

asked FileBom : (file "0xEF, 0xBB, 0xBF") => "read"
asked FileTwoBoms : (file "0xEF, 0xBB, 0xBF, 0xEF, 0xBB, 0xBF") => "refused" saying "Parse Error"
/-- An `é` in Latin-1, in a comment. -/
asked FileLatin : (file "0x23, 0xE9, 0x0A") => "refused" saying "contains invalid unicode"
asked CrLf : "static func f():\r\n\treturn 1\r\n" => "1"
asked CrAlone : "var a = 1\rvar b = 2\n" => "refused" saying "Parse Error"
asked CrInComment : "# a\r b\nvar a = 1\n" => "compiles"
asked Comments : "# a\n## b\n### c\nstatic func f(): # d\n\treturn \"# e\" # f\n" => "# e"

asked BracketLines : (run ["return [max(1,", "", "# x", "  2), {", "'a': [", "3]}]"]) => "[2, { \"a\": [3] }]"
asked BracketLinesType : "var a: Array[\n\tint\n]\n" => "refused" saying "Parse Error"
asked SlashThen : (c ∈ [" ", " # x", "\t"].zipIdx) (.script (10000 + c.2) ("var a = 1 + \\" ++ c.1 ++ "\n\t2\n")) => "refused" saying "Parse Error"
asked SlashOver : (run ["return 1 + \\", "", "  ", " # x", "        2"]) => "3"
asked SlashFirst : (run ["\\", "return 5"]) => "5"
asked SlashLast : "var a = 1 \\\n" => "compiles"
/-- With an empty line or a comment behind it. -/
asked SlashLastThen : (c ∈ ["\n", "# x\n"].zipIdx) (.script (10830 + c.2) ("static func f():\n\treturn 1 \\\n" ++ c.1)) => "refused" saying "Parse Error"
asked SlashWrong : "var a = 1 + \\\n\nvar b = 2\n" => "refused" saying "Parse Error"
asked SlashInBrackets : (run ["return [1, \\", "2, \\", "]"]) => "[1, 2]"
asked SlashElse : (run ["if false: pass \\", "else: return 2", "return 1"]) => "refused" saying "Parse Error"

asked Semicolon : (run ["var a = 1; var b = 2; return a + b"]) => "3"
asked SemicolonLast : (run ["var a = 1;", "return a;"]) => "1"
asked SemicolonTwice : (run ["pass;;", "return 1"]) => "1"
asked SemicolonTwiceMembers : "var a = 1;; var b = 2; ;\n" => "compiles"
/-- A line with nothing else, behind another member and behind a statement. -/
asked SemicolonLine : (c ∈ ["var a = 1\n;\nstatic func f(): return 1\n", run ["pass", ";", "return 1"]].zipIdx) (.script (10835 + c.2) c.1) => "1"
asked SemicolonAlone : (run [";", "return 1"]) => "refused" saying "Parse Error"
/-- What stands behind `;` is a part of the body in the line. -/
asked SemicolonBody : (run ["var r = 0", "if false: r = 1; r = 2", "return r"]) => "0"
asked SemicolonBeforeIf : (run ["var r = 0; if true: r = 1", "return r"]) => "1"
asked SemicolonMembers : "var a = 1; var b = 2;\nclass A:\n\tvar c = 1; var d = 2\n" => "compiles"
asked SemicolonHead : "class_name LexicalHead; extends Node; var a = 1\n" => "compiles"

/-- 300 levels of parentheses, and 90 of blocks. -/
asked Deep : ("static func f(): return " ++ "".pushn '(' 300 ++ "1" ++ "".pushn ')' 300 ++ "\n") => "1"
asked DeepBlocks : ("static func f():\n" ++ String.join ((List.range 90).map fun n => "".pushn '\t' (n + 1) ++ "if true:\n") ++ "".pushn '\t' 91 ++ "return 1\n") => "1"

/-! ## Blocks -/

asked BlankLines : "static func f():\n\tvar a = 1\n\n      \n  # x\n\t\t\t# y\n# z\n\treturn a\n" => "1"
asked MixedInBrackets : (run ["return [1,", "    2]"]) => "[1, 2]"
asked MixedBehindSlash : (run ["return 1 + \\\n    2"]) => "3"
asked MixedInLine : "static func f():\n\t return 1\n" => "refused" saying "Parse Error"
asked MixedInFile : "static func f():\n\treturn 1\nstatic func g():\n    return 1\n" => "refused" saying "Parse Error"
asked Spaces : "static func f():\n    return 1\nstatic func g():\n    return 1\n" => "1"
asked FirstLine : "\tvar a = 1\n" => "refused" saying "Parse Error"
asked AllLinesDeep : "\tvar a = 1\n\tvar b = 2\n" => "refused" saying "Parse Error"
asked BlockByDepth : "static func f():\n   if false:\n            return 1\n   return 2\n" => "2"
asked IndentAlone : (run ["pass", "\treturn 1"]) => "refused" saying "Parse Error"
asked DedentWrong : "static func f():\n\t\tif true:\n\t\t\t\tpass\n\t\t\treturn 1\n" => "refused" saying "Parse Error"
asked NoBreakAtEnd : "static func f():\n\tif true:\n\t\treturn 1" => "1"

/-- Each body in its line and as a block. -/
asked Bodies : ("var p:\n\tget: return 1\n\tset(v): pass\nvar q:\n\tget:\n\t\treturn 1\n\tset(v):\n\t\tpass\n" ++
  run ["var r = 0", "if false: pass", "elif false: pass", "else: r += 1", "while r < 2: r += 1", "for i in 2: r += 1", "match r:", "\t4: r += 1", "\t_:", "\t\tpass", "return r"]) => "5"
asked EmptyBody : (c ∈ [run ["if true:", "return 1"], run ["if true:", "\t# x", "return 1"], "func g():\nvar a = 1\n", "class A:\nvar a = 1\n"].zipIdx)
  (.script (10010 + c.2) c.1) => "refused" saying "Parse Error"
asked CompoundInLine : (run ["if true: if true: return 1", "return 2"]) => "1"
asked CompoundNotLast : (run ["if true: if false: return 1; return 2", "return 3"]) => "3"
asked ElseSameLine : (c ∈ ["if false: pass else: return 2", "if false: pass; else: return 2"].zipIdx) (.script (10020 + c.2) (run [c.1, "return 1"])) => "refused" saying "Parse Error"
/-- The outer `if` has its `else` already. -/
asked ElseOne : (run ["if false: return 1", "else: if false: return 2", "else: return 3"]) => "3"
/-- Two could take the `else`: the inner one gets it, though it stands in the line of both. -/
asked ElseTwo : (c ∈ [["if false: if true: return 1", "else: return 2", "return 3"], ["if false: if true:", "\t\treturn 1", "else: return 2", "return 3"],
    ["if false: while true: if false: return 1", "else: return 2", "return 3"]].zipIdx) (.script (10030 + c.2) (run c.1)) => "3"
asked ClassInLine : "class A: pass\nclass B: var x = 1\n" => "compiles"
asked ClassFuncInLine : "class A extends RefCounted: func g(x): return x\nclass B: class C: pass;\nstatic func f(): return A.new().g(5)\n" => "5"
/-- What stands behind a `;`, `static` or an annotation goes to the class around, without a word. -/
asked ClassLineRest : (m ∈ ["var x = 1; var y = 2", "static func y(): return 2", "@export var y = 2"].zipIdx)
  (.script (10800 + m.2) ("class A: " ++ m.1 ++ "\nstatic func f():\n\tvar a = A.new()\n\treturn \"y\" in a or a.has_method(\"y\")\n")) => "false"
asked MatchInLine : (run ["match 1: 1: return 1"]) => "refused" saying "Parse Error"
asked AccessorsInLine : "var x: get: return 1\n" => "refused" saying "Parse Error"

/-! ## Lambdas -/

asked LambdaToComma : (run ["return [func(): return 1, func(): return 2].size()"]) => "2"
/-- What the last statement cannot take ends the body as well: the `:` and the `else` of what stands around the lambda. -/
asked LambdaToColon : (c ∈ [["return {func(): return 1: 2}.size()"], ["return [5 if func(): return 1 else 6].size()"], ["if func(): return 1: return 1"], ["match func(): return 1:", "\t_: return 1"]].zipIdx)
  (.script (10710 + c.2) (run c.1)) => "1"
asked LambdaToAccessor : "var x = func(): pass: set = s\nfunc s(v): pass\n" => "compiles"
/-- And so do further statements, with nothing between them, and the `else` of an `if`. -/
asked LambdaNoSeparator : (c ∈ [["var r = [0]", "var g = func(): r[0] += 1 r[0] += 2", "g.call()", "return r[0]"], ["var g = func(b): if b: return 1 else: return 3", "return g.call(false)"],
    ["var g = func(b): \\", "\tif b: \\", "\t\treturn 1 \\", "\telse: \\", "\t\treturn 3", "return g.call(false)"]].zipIdx) (.script (10840 + c.2) (run c.1)) => "3"
/-- But not an operator or a point. -/
asked LambdaNotBehind : (c ∈ ["pass.x", "pass + 1", "pass if true else 2"].zipIdx) (.script (10720 + c.2) (value ("[func(): " ++ c.1 ++ "]"))) => "refused" saying "Parse Error"
asked LambdaSemicolon : (run ["return [func(): pass; return 7, 3][0].call()"]) => "7"
asked LambdaSemicolonLast : (run ["return [func(): pass;, 3].size()"]) => "refused" saying "Parse Error"
asked LambdaLineInBrackets : (run ["return [func(): return 1", "].size()"]) => "1"
asked LambdaInnerBrackets : (run ["return [func(): return [1, 2,", "3], 4][0].call()"]) => "[1, 2, 3]"
asked LambdaSlash : (run ["var g = func(): return [5, 6] \\", "", "# x", ".size()", "return g.call()"]) => "2"
asked LambdaSlashInBrackets : (run ["return [func(): return [5, 6] \\", "\t.size()][0].call()"]) => "2"
asked LambdaBlockBelow : (run ["var g = func(b): if b:", "\t\treturn 1", "return [g.call(true), [func(b): if b:", "\t\treturn 2", "][0].call(true)]"]) => "[1, 2]"
asked LambdaElse : (run ["return [func(b): if b: return 1", "else: return 2][0].call(false)"]) => "2"
asked LambdaElseDeeper : (run ["return [func(b): if b: return 1", "\telse: return 2][0].call(false)"]) => "refused" saying "Parse Error"
asked LambdaElseBare : (run ["var g = func(b): if b: return 1", "else: return 2", "return g.call(false)"]) => "2"
asked LambdaBlock : (run ["return [", "          func(n):", "\tvar m = n * 2", "\treturn m", "][0].call(4)"]) => "8"
asked LambdaEnds : (run ["return [func():", "\t\treturn 1, func():", "\t\treturn 2", "\t\t\t\t, func():", "\t\treturn 3", "].size()"]) => "3"
asked LambdaBetween : (run ["return [func():", "\t\treturn 1", "\t.bind(1)].size()"]) => "refused" saying "Parse Error"
asked LambdaMatchComma : (run ["return [func(n):", "\tmatch n:", "\t\t1, 2: return 7", "\t\t_: return 8", ", 3][0].call(2)"]) => "7"
asked LambdaCommaDeep : (run ["return [func(n):", "\tif n:", "\t\tif n:", "\t\t\treturn 7, 3][0].call(true)"]) => "7"
asked LambdaCommaInMatch : (run ["return [func(n):", "\tmatch n:", "\t\t_: return 8, 3][0].call(2)"]) => "refused" saying "Parse Error"
/-- A name in the next line does not go on with the expression around the lambda. -/
asked LambdaGoesOn : (c ∈ [["return [func():", "\treturn 1", ".bind(1)].size()"], ["return [func():", "\treturn 1", "if true else 2].size()"],
    ["return [func(): return 1", ".bind(1)].size()"]].zipIdx) (.script (10040 + c.2) (run c.1)) => "refused" saying "Parse Error"
asked LambdaCallable : (run ["return (func(): return 1).call()"]) => "1"
asked LambdaSetter : "var x = func():\n\tpass\n: set = s\nfunc s(v): pass\n" => "compiles"
asked ValueSetter : "var x = 1\n: set = s\nfunc s(v): pass\n" => "refused" saying "Parse Error"
/-- Without a body it is no value. -/
asked LambdaNoBody : (c ∈ ["[func()]", "[func() -> int]", "(func())"].zipIdx) (.script (10700 + c.2) (value c.1)) => "refused" saying "Parse Error"
asked LambdaForms : (run ["var g = func name(a: int, b = 2, ...c) -> int: return a + b", "return g.call(1)"]) => "3"

/-! ## Words -/

asked Names : (run ["var größe = 1", "var Größe = 2", "var 名前 = 3", "var _x1 = 4", "return [größe, Größe, 名前, _x1]"]) => "[1, 2, 3, 4]"
/-- How many characters a name can begin with, and how many it can go on with: those of Unicode 18.0 with XID_Start and
XID_Continue, and `_`. tests/grammar/letters.py asks which. -/
asked NameLetters : (run ["var found := []", "for before: String in [\"\", \"a\"]:", "\tvar n := 0", "\tfor c in range(1, 0x110000):",
  "\t\tif (c < 0xD800 or c > 0xDFFF) and (before + char(c)).is_valid_unicode_identifier(): n += 1", "\tfound.append(n)", "return found"]) => "[158717, 162081]"
/-- A digit of another script, and a mark on the letter before it. -/
asked NamesGoOn : (run ["var a\u0663 = 1", "var e\u0301 = 2", "return a\u0663 + e\u0301"]) => "3"
/-- An arrow, a blank that does not break, a character without a width, and an emoji. -/
asked NamesRefused : (c ∈ ["→", "\u00a0", "\u200b", "😀"].zipIdx) (.script (10050 + c.2) ("var a" ++ c.1 ++ "b = 1\n")) => "refused" saying "Parse Error"
def reserved : List String :=
  ["and", "as", "assert", "await", "break", "breakpoint", "class", "class_name", "const", "continue", "elif", "else", "enum", "extends", "false", "for", "func",
   "if", "in", "is", "not", "null", "or", "pass", "return", "self", "signal", "static", "super", "true", "var", "while"]
asked Reserved : (w ∈ reserved.zipIdx) (.script (10100 + w.2) ("var " ++ w.1 ++ " = 1\n")) => "refused" saying "Parse Error"
asked ReservedMore : (w ∈ ["void", "preload", "yield", "namespace", "trait", "_"].zipIdx) (.script (10140 + w.2) ("var " ++ w.1 ++ " = 1\n")) => "refused" saying "Parse Error"
asked AfterDot : (w ∈ (reserved.filter (· ∉ ["true", "false", "null"])).zipIdx) (.script (10150 + w.2) (value ("{'" ++ w.1 ++ "': 5}." ++ w.1))) => "5"
asked AfterDotValue : (w ∈ ["true", "false", "null"].zipIdx) (.script (10190 + w.2) (value ("{}." ++ w.1))) => "refused" saying "Parse Error"
asked InPath : "extends Node\nfunc g(): return [$A/if, $class, $A/\"b\"]\n" => "compiles"
asked InPathValue : "extends Node\nfunc g(): return $A/true\n" => "refused" saying "Parse Error"
asked Contextual : (w ∈ ["async", "get", "implements", "interface", "match", "pub", "set", "struct", "when"].zipIdx)
  (.script (10200 + w.2) (run ["var " ++ w.1 ++ " = 5", "return " ++ w.1])) => "5"
asked NameNone : "var None = 1\n" => "compiles"
asked MatchStatement : (run ["match (1):", "\t1: return 5"]) => "5"
/-- At the begin of a statement `match` is no name in Godot. -/
asked MatchName : (c ∈ [["var match = 1", "match = 2", "return match"], ["var match = [1]", "match[0] = 2", "return match"]].zipIdx) (.script (10210 + c.2) (run c.1)) => "refused" saying "Parse Error"

asked Values : (value "[true, false, null]") => "[true, false, <null>]"
asked WholeNumbers : (value "[1_000, 007, 0b1010, 0B1_1, 0xfF, 0XF_F, 9223372036854775807]") => "[1000, 7, 10, 3, 255, 255, 9223372036854775807]"
asked NumbersRefused : (n ∈ ["1__0", "0x_F", "0b_1", "0x", "0b", "0b12", "1._5", "1e", "1e_1", "1e+"].zipIdx) (.script (10220 + n.2) (value n.1)) => "refused" saying "Parse Error"
/-- A `_` behind the last digit, before a point, and behind the last part. -/
asked UnderscoreLast : (value "[1_, 1_.5, 1.5_, 0xF_]") => "[1, 1.5, 1.5, 15]"
asked LiteralLeast : (value "-9223372036854775808") => "-9223372036854775808"
/-- A number that does not fit becomes another one. -/
asked LiteralOver : (value "[9223372036854775808, 99999999999999999999, 0x1FFFFFFFFFFFFFFFF]") => "[-9223372036854775808, 9223372036854775807, 9223372036854775807]" saying "Cannot represent"
/-- The numbers of 64 bits from `2^63` on become the largest one. -/
asked LiteralBits : (value "[0xFFFFFFFFFFFFFFFF, 0x8000000000000000]") => "[9223372036854775807, 9223372036854775807]" saying "Cannot represent"
asked Floats : (value "[.5, 1., 1.e5, 1e3, 1E+2, 1_0.5e-1, 1e1_0]") => "[0.5, 1.0, 100000.0, 1000.0, 100.0, 1.05, 10000000000.0]"
/-- The first two are the same number, by the rule of the nearest one and the even one of two. The last one is larger than zero. -/
asked FloatNearest : (value "[9007199254740993.0 == 9007199254740992.0, 5e-324 > 0]") => "[false, false]"
asked FloatOver : (value "1e400") => "inf"
asked Texts : (value "['a', \"b\", '''c''', \"\"\"d\"\"\", '']") => "[\"a\", \"b\", \"c\", \"d\", \"\"]"
asked TextLines : (value "['a\nb'.length(), '''a\nb'''.length(), \"a\r\nb\".length()]") => "[3, 3, 4]"
asked Prefixes : (value "[typeof(&\"a\"), typeof(^\"a\"), typeof(r\"a\"), &'''a''', ^'a/b', r'''\\n''']") => "[21, 22, 4, &\"a\", ^\"a/b\", \"\\\\n\"]"
asked PrefixesTwo : (c ∈ ["&r\"a\"", "r&\"a\"", "^r\"a\""].zipIdx) (.script (10240 + c.2) (value c.1)) => "refused" saying "Parse Error"
asked PrefixTouches : (value "1 &\"a\"") => "refused" saying "Parse Error"
/-- A character that turns the direction of a text. -/
asked TextDirection : (value "\"a\u202eb\"") => "refused" saying "Parse Error"

asked TwoPoints : (run ["match [1, 2]:", "\t[1, ..]: return 5"]) => "5"
asked NumberTouch : (n ∈ ["1.x", "1abc", "1if true else 2", "1.5x"].zipIdx) (.script (10250 + n.2) (value n.1)) => "refused" saying "Parse Error"
asked NumberPoint : (n ∈ ["1.5.y", "0xFF.y", "0b1.y"].zipIdx) (.script (10260 + n.2) (value n.1)) => "refused" saying "Parse Error"
asked Escapes : (value "['\\a\\b\\f\\n\\r\\t\\v\\\\\\\"\\''.length(), '\\u0041\\U000042', '\\n'.unicode_at(0)]") => "[10, \"AB\", 10]"
asked EscapesRefused : (t ∈ ["'\\q'", "'\\u12'", "'\\x41'", "'\\0'"].zipIdx) (.script (10270 + t.2) (value t.1)) => "refused" saying "Parse Error"
asked Halves : (value "['\\uD83D\\uDE00'.length(), '\\uD83D\\U00DE00'.length()]") => "[1, 1]"
asked HalfAlone : (t ∈ ["'\\uD800'", "'\\uDE00'", "'\\uD83Dx\\uDE00'"].zipIdx) (.script (10280 + t.2) (value t.1)) => "refused" saying "Parse Error"
/-- There is no character of this number. -/
asked EscapeOver : (value "'\\U110000'.length()") => "1"
asked SlashLf : (value "'a\\\nb'") => "ab"
asked SlashCrLf : (value "'a\\\r\nb'.length()") => "3"
asked Raw : (value "[r\"a\\\"b\".length(), r\"a\\\\\".length(), r'\\n'.length()]") => "[4, 3, 2]"
asked RawEnd : (value "r\"a\\\"") => "refused" saying "Parse Error"
asked Longest : (value "[2**3, 1<<2, 3>=3, true&&false, 5--3, 2*-3, 3>-1]") => "[8, 4, true, false, 8, -6, true]"
asked Unknown : (c ∈ ["1 ` 2", "1 ? 2 : 3", "\"a", "(1", "1)", "[1)"].zipIdx) (.script (10290 + c.2) (value c.1)) => "refused" saying "Parse Error"

/-! ## Lists -/

asked Trailing : ("enum { A, B, }\nstatic func g(a, b,): return a\n" ++ value "[[1, 2,], {1: 2,}, max(1, 2,), g(3, 4,)]") => "[[1, 2], { 1: 2 }, 2, 3]"
asked TrailingRefused : (c ∈ ["(1,)", "[1][0,]", "[,]"].zipIdx) (.script (10300 + c.2) (value c.1)) => "refused" saying "Parse Error"
asked TrailingType : "var a: Array[int,]\n" => "refused" saying "Parse Error"
asked TrailingOutside : (c ∈ [run ["match 1:", "\t1, 2,: return 3"], "var x: get = a, set = b,\nfunc a(): return 1\nfunc b(v): pass\n"].zipIdx) (.script (10310 + c.2) c.1) => "refused" saying "Parse Error"
def accessors (block : String) : String := "var x:" ++ block ++ "\nfunc a(): return 1\nfunc b(v): pass\n"
asked AccessorForms : (c ∈ [" get = a, set = b", " set = b, get = a", "\n\tget = a,\n\tset = b", "\n\tget = a, set = b", "\n\tget(): return 1", "\n\tget:\n\t\treturn 1\n\tset(v): x = v"].zipIdx)
  (.script (10320 + c.2) (accessors c.1)) => "compiles"
asked AccessorSemicolon : (accessors "\n\tget = a;\n\tset = b") => "refused" saying "Parse Error"
asked AccessorSemicolonBetween : (accessors "\n\tget = a; set = b") => "refused" saying "Parse Error"
asked AccessorNoComma : (accessors "\n\tget = a\n\tset = b") => "refused" saying "Parse Error"
asked AccessorCommaBody : (accessors "\n\tget: return 1,\n\tset(v): pass") => "refused" saying "Parse Error"

/-! ## Heads of classes -/

asked HeadForms : (c ∈ ["extends Node\nclass_name LexicalA\n", "class_name LexicalB\nextends Node\n", "class_name LexicalC extends Node\n", "extends Node\n", "class_name LexicalD\n", ""].zipIdx)
  (.script (10330 + c.2) c.1) => "compiles"
asked HeadWrong : (c ∈ ["extends Node class_name LexicalE\n", "extends Node\nextends Node\n", "class_name LexicalF\nclass_name LexicalG\n", "var a = 1\nextends Node\n", "class_name LexicalH \"x\"\n"].zipIdx)
  (.script (10340 + c.2) c.1) => "refused" saying "Parse Error"
asked HeadNotes : "\"a\"\n@warning_ignore_start(\"unused_variable\")\nextends Node\n\"b\"\nclass_name LexicalI\n" => "compiles"
asked InnerHead : (c ∈ ["class A extends Node:\n\tpass\n", "class A:\n\textends Node\n", "class A:\n\textends Node; var a = 1\n"].zipIdx) (.script (10350 + c.2) c.1) => "compiles"
asked InnerHeadWrong : (c ∈ ["class A extends Node:\n\textends Node\n", "class A:\n\tvar a = 1\n\textends Node\n"].zipIdx) (.script (10360 + c.2) c.1) => "refused" saying "Parse Error"
asked InnerHeadText : "class A:\n\t\"a\"\n\textends Node\n" => "refused" saying "Parse Error"
/-- A class within the file that a path names. -/
asked BasePath : ("static func f():\n\tvar h := FileAccess.open(\"res://base.gd\", FileAccess.WRITE)\n\th.store_string(\"class Inner:\\n\\tpass\\n\")\n\th.close()\n" ++
  "\tvar s := GDScript.new()\n\ts.source_code = \"extends \\\"res://base.gd\\\".Inner\\n\"\n\treturn s.reload() == OK\n") => "true"
asked FileAnnotations : (c ∈ ["@tool\n@icon(\"res://a.png\")\n@static_unload\nextends Node\n", "@tool extends Node\n", "@tool()\nextends Node\n"].zipIdx) (.script (10370 + c.2) c.1) => "compiles"
asked FileAnnotationLate : (c ∈ ["extends Node\n@tool\nvar a = 1\n", "class_name LexicalJ\n@tool\nextends Node\n"].zipIdx) (.script (10380 + c.2) c.1) => "refused" saying "Parse Error"
asked AbstractFile : (c ∈ ["@abstract\nclass_name LexicalK\n", "@abstract extends Node\n"].zipIdx) (.script (10390 + c.2) c.1) => "compiles"
/-- Both belong to the method. -/
asked AbstractTwice : "@abstract @abstract func g()\n" => "refused" saying "Parse Error"
/-- The class of the file is not the one that is abstract. -/
asked AbstractInner : "@abstract\n# x\nclass A:\n\tpass\nstatic func f(): return new() != null\nstatic func new_a(): pass\n" => "true"
asked MemberAnnotationHead : (c ∈ ["@export\nextends Node\n", "@export\nclass_name LexicalL\n"].zipIdx) (.script (10400 + c.2) c.1) => "refused" saying "Parse Error"
asked WarningBeforeHead : "@warning_ignore(\"unused_variable\")\nextends Node\n" => "compiles"
asked WarningBeforeHeadOver : (c ∈ ["@tool\n", "\"a\"\n", "@abstract\n", "@warning_ignore(\"unused_parameter\")\n", "@warning_ignore_start(\"unused_parameter\")\n", "class_name LexicalN\n"].zipIdx)
  (.script (10810 + c.2) ("@warning_ignore(\"unused_variable\")\n" ++ c.1 ++ "extends Node\n")) => "compiles"
/-- A file with nothing else. -/
asked WarningAlone : "@warning_ignore(\"empty_file\")\n# x\n" => "compiles"
asked WarningInHead : "class_name LexicalO\n@warning_ignore(\"unused_variable\")\nextends Node\n" => "refused" saying "Parse Error"
asked AnnotationLines : (c ∈ ["@export\nvar a: int = 1\n", "@export\n\n# x\n@warning_ignore(\"unused_variable\")\nvar a: int = 1\n", "@export @warning_ignore(\"unused_variable\") var a: int = 1\n"].zipIdx)
  (.script (10410 + c.2) c.1) => "compiles"
asked AnnotationWrong : (c ∈ ["@export\n\tvar a: int = 1\n", "@export\n", "@export pass\n", "@ export var a: int = 1\n", "@warning_ignore()\nvar a = 1\n", "@warning_ignore var a = 1\n"].zipIdx)
  (.script (10420 + c.2) c.1) => "refused" saying "Parse Error"
asked AnnotationArguments : "@export_range(0, 1,) var a = 1\n@export_enum(\"A\", \"B\") var b = 1\n" => "compiles"
asked RegionLine : (c ∈ ["@warning_ignore_start(\"unused_variable\") var a = 1\n", "@export_group(\"A\") var a = 1\n", "@export_group(\"A\"); var a = 1\n", "@export_group\nvar a = 1\n"].zipIdx)
  (.script (10430 + c.2) c.1) => "refused" saying "Parse Error"
asked RegionForms : "@warning_ignore(\"unused_variable\")\n@warning_ignore_start(\"unused_variable\")\nvar a = 1\n@export_group(\"A\")\nvar b = 1\n" => "compiles"
asked RegionBehindOther : (c ∈ ["@export\n@warning_ignore_start(\"unused_variable\")\nvar a: int\n", "@export @export_group(\"A\")\nvar a: int\n"].zipIdx) (.script (10440 + c.2) c.1) => "compiles"

/-- Whether the variable behind these lines shows in the editor, as `@export` makes it. -/
def shows (before : String) : String :=
  before ++ "var a: int = 1\nstatic func f():\n\tfor p in new().get_property_list(): if p.name == \"a\": return p.usage & PROPERTY_USAGE_EDITOR != 0\n"
asked NoteReaches : (c ∈ ["@export\n", "@export\n@export_group(\"A\")\n", "@export\n@warning_ignore_start(\"unused_variable\")\n", "@export\n\"a\"\n"].zipIdx) (.script (10845 + c.2) (shows c.1)) => "true"
asked NoteReachesNot : (c ∈ ["", "@export_group(\"A\")\n"].zipIdx) (.script (10850 + c.2) (shows c.1)) => "false"
asked NoteWithoutMember : (c ∈ ["@export\n@export_group(\"A\")\n", "@warning_ignore(\"unused_variable\")\n@warning_ignore_start(\"unused_parameter\")\n"].zipIdx) (.script (10855 + c.2) ("var b = 1\n" ++ c.1)) => "refused" saying "Parse Error"

/-! ## Members -/


asked Members : ("signal s\nsignal t(a: int)\nenum { A }\nenum E { B = 2, C }\nconst D = 1\nvar e = 1\nstatic var g: int = 1\nfunc h(): pass\nstatic func i() -> int: return 1\n" ++
  "class J:\n\tpass\n\"a text\"\npass\nvar k := 1\n@export_category(\"L\")\n") => "compiles"
asked TextLine : "var x; \"a\"\n" => "compiles"
asked TextLineWrong : (c ∈ ["\"a\"; var y = 1\n", "\"a\";\nvar y = 1\n"].zipIdx) (.script (10450 + c.2) c.1) => "refused" saying "Parse Error"
asked TextAnnotated : "@export \"a\"\nvar b: int = 1\n" => "compiles"
asked TextInClass : "class A:\n\t\"a\"\n" => "compiles"
asked EnumBrace : "enum E\n{ A }\nenum\n{ B }\n" => "compiles"
asked EnumBraceDeep : "enum E\n\t{ A }\n" => "refused" saying "Parse Error"
asked EnumEmpty : "enum E {}\n" => "compiles"
asked EnumNone : "enum E { None }\n" => "compiles"
asked StaticClass : "static class A:\n\tpass\n" => "refused" saying "Parse Error"
/-- Where a member can have accessors, `get =` begins them. -/
asked GetMember : "class get:\n\tpass\nfunc h(): return null\nvar x: get = null\n" => "refused" saying "Parse Error"
asked GetMemberAccessor : "class get:\n\tpass\nfunc h(): return null\nvar x: get = h\n" => "compiles"
/-- Where nothing can have them, `get` is a type. -/
asked GetElsewhere : ("class get:\n\tpass\nconst c: get = null\nfunc g(x: get = null): pass\n" ++ run ["var x: get = null", "return x"]) => "<null>"
asked BodyMissing : "func g()\nvar a = 1\n" => "refused" saying "Parse Error"
asked BodyAbstract : "@abstract class A:\n\t@abstract func g()\n\t@abstract func h(a: int) -> int\n" => "compiles"
asked BodyAbstractWrong : (c ∈ ["@abstract class A:\n\t@abstract func g(): pass\n", "@abstract class A:\n\t@abstract static func g()\n"].zipIdx) (.script (10460 + c.2) c.1) => "refused" saying "Parse Error"
/-- A body of a text alone. -/
asked BodyText : "func g():\n\t\"a\"\nfunc h(): \"a\"\n" => "compiles"
asked BodyRegion : "func g():\n\t@warning_ignore_start(\"unused_variable\")\nvar a = 1\n" => "refused" saying "Parse Error"
asked Inferred : ("var a := 1\nconst B := 2\nfunc g(c := 3): return c\nvar d : = 4\nvar e: = 5\n") => "compiles"
asked InferredTyped : (c ∈ ["var a: int := 1\n", "const A: int := 1\n", "func g(a: int := 1): pass\n"].zipIdx) (.script (10470 + c.2) c.1) => "refused" saying "Parse Error"
asked ConstEmpty : "const A\n" => "refused" saying "Parse Error"
asked AbstractDefault : "@abstract class A:\n\t@abstract func g(a = 1)\n" => "compiles"
asked ParamsOrder : "func g(a, b: int, c = 1, d := 2, ...e): pass\nfunc h(...a: Array): pass\n" => "compiles"
asked ParamColonAlone : "func g(a :, b : ): return [a, b]\n" => "compiles"
asked ParenBelow : "func g # x\n(a): return a\n" => "compiles"
asked ParenDeep : "func g\n\t(a): return a\n" => "refused" saying "Parse Error"
asked ParamsWrong : (c ∈ ["a = 1, b", "...a, b", "...a = []", "a b"].zipIdx) (.script (10480 + c.2) ("func g(" ++ c.1 ++ "): pass\n")) => "refused" saying "Parse Error"
asked SignalForms : "signal a\nsignal b()\nsignal c(d: int, e: String,)\n" => "compiles"
asked SignalUntyped : "signal a(b, c)\n" => "compiles"
asked TypeForms : "class A:\n\tclass B:\n\t\tpass\nvar a: A.B\nvar b: Array[int]\nvar c: Dictionary[int, String]\nfunc g() -> void: pass\n" => "compiles"

/-! ## Statements -/

asked Statements : (run ["var a = 1", "const B = 2", "a += B", "assert(a == 3)", "assert(true, 'x',)", "pass", "'a text'", "1 + 2", "for i: int in 3:", "\tif i == 1: continue", "\tif i == 2: break",
  "\ta += 1", "while true: break", "return a"]) => "4"
asked StatementsWrong : (c ∈ [["var a = 1", "a = a = 2"], ["var a = 1", "return (a = 2)"], ["assert true"], ["assert()"], ["assert(true, 'x', 1)"], ["for i, j in 3: pass"], ["for i in 3: pass", "else: pass"],
    ["while false: pass", "else: pass"], ["if false: pass", "else: pass", "elif true: pass"], ["var a = 1, b = 2"], ["static var a = 1"], ["var a = 1", "a++"]].zipIdx) (.script (10500 + c.2) (run c.1)) => "refused" saying "Parse Error"
asked ReturnBare : (run ["return", "1"]) => "<null>"
asked Assignments : (run ["var a = 7", "a **= 2", "a <<= 1", "a >>= 1", "a &= 63", "a |= 64", "a ^= 1", "a %= 100", "a -= 1", "a *= 2", "a /= 2", "a += 1", "return a"]) => "12"
asked StatementAnnotation : (run ["@warning_ignore(\"unused_variable\")", "var a = 1", "@warning_ignore(\"unused_variable\") var b = 2", "return a + b"]) => "3"
asked StatementAnnotationWrong : (run ["@export var a = 1", "return a"]) => "refused" saying "Parse Error"
/-- In the body of one line, and with nothing behind it. -/
asked StatementAnnotationLoose : (c ∈ [["if true: @warning_ignore(\"unused_variable\")", "var a = 1", "return 7"], ["if true:", "\tpass", "\t@warning_ignore(\"unused_variable\")", "return 7"]].zipIdx)
  (.script (10520 + c.2) (run c.1)) => "7"
asked LambdaAlone : (run ["func(): pass", "return 1"]) => "refused" saying "Parse Error"

/-! ## Values -/

asked Atoms : ("extends Node\nvar x = 1\nfunc g(): return [1, x, self, (x), $A, [x], {}, func(): pass]\n") => "compiles"
asked SuperForms : "class A:\n\tfunc m(a): return a\nclass B extends A:\n\tfunc m(a): return super(a) + super.m(a)\nstatic func f(): return B.new().m(2)\n" => "4"
asked SuperWrong : (c ∈ ["super", "super.m", "(super.m)(a)", "(super)(a)"].zipIdx) (.script (10530 + c.2) ("class A:\n\tfunc m(a): return a\nclass B extends A:\n\tfunc m(a): return " ++ c.1 ++ "\n")) => "refused" saying "Parse Error"
asked Dictionaries : (value "[{'a': 1, 2: 3}, {b = 1, 'c' = 2, r\"d\" = 3}, {}]") => "[{ \"a\": 1, 2: 3 }, { &\"b\": 1, &\"c\": 2, &\"d\": 3 }, {  }]"
asked DictionariesWrong : (c ∈ ["{a = 1, 'b': 2}", "{'b': 2, a = 1}", "{if = 1}", "{&\"a\" = 1}", "{1 = 1}"].zipIdx) (.script (10540 + c.2) (value c.1)) => "refused" saying "Parse Error"
asked DictionaryParen : (value "{('a') = 1}") => "{ &\"a\": 1 }"
asked Paths : ("extends Node\nfunc g(a, b): return [$A, $A/B, $A / B, $\"A\"/B, $%A, %A, %A/B, $A/%B, $/root/A, $ A, %\"A\", $\"../A\", $A.name, $A/B.name, a % b, a %b, $when]\n") => "compiles"
asked PathsWrong : (c ∈ ["$2", "$A/", "$../A", "$&\"A\"", "$A //B", "$A/2", "$A % 2"].zipIdx) (.script (10550 + c.2) ("extends Node\nfunc g(): return " ++ c.1 ++ "\n")) => "refused" saying "Parse Error"
asked Calls : ("static func h(a = 1): return a\n" ++ value "[h(2), (h)(3), ((h))(4), 'ab'.length(), ('ab'.length)(), [5][0]]") => "[2, 3, 4, 2, 2, 5]"
asked CallsWrong : (c ∈ ["h()()", "[h][0]()", "'a'()", "(1)(2)", "(func(): return 1)()", "x[y]()"].zipIdx) (.script (10560 + c.2) ("static func h(): return h\nstatic func g(x, y): return " ++ c.1 ++ "\n")) => "refused" saying "Parse Error"
asked CallNamed : (value "max(a = 1, 2)") => "refused" saying "Parse Error"

/-! ## Patterns -/

def matching (subject pattern : String) : String := "const q = 1\nstatic func f():\n\tmatch " ++ subject ++ ":\n\t\t" ++ pattern ++ ": return 1\n\treturn 0\n"
def onePattern : List String := ["_", "var x", "1", "q", "(1)", "(q)", "1, 2", "1 if true else 2", "3 - 2", "1 when true", "var x when x == 1"]
asked PatternsOfOne : (p ∈ onePattern.zipIdx) (.script (10600 + p.2) (matching "1" p.1)) => "1"
def listPatterns : List String := ["[1, 2]", "[1, ..]", "[..]", "[1, ..,]", "[1, 2,]", "[var x, _]", "[_, 2]", "var x"]
asked PatternsOfList : (p ∈ listPatterns.zipIdx) (.script (10620 + p.2) (matching "[1, 2]" p.1)) => "1"
def dictPatterns : List String := ["{'a': 1}", "{'a'}", "{'a': var x}", "{..}", "{'a': _, }"]
asked PatternsOfDictionary : (p ∈ dictPatterns.zipIdx) (.script (10640 + p.2) (matching "{'a': 1}" p.1)) => "1"
def wrongPatterns : List String := ["_.x", "[1].x", "[1] + [2]", "[1][0]", "{'a': 1}.x", "..", "var x: int", "var if", "[.., 1]", "[.., ..]", "{a = 1}", "1, 2,"]
asked PatternsWrong : (p ∈ wrongPatterns.zipIdx) (.script (10660 + p.2) (matching "1" p.1)) => "refused" saying "Parse Error"
asked PatternRestFirst : (matching "{'a': 1}" "{.., 'a'}") => "1"
/-- In parentheses what begins with `[` is a value, and no constant one. -/
asked PatternParen : (p ∈ ["([1])", "({})"].zipIdx) (.script (10680 + p.2) (matching "[1]" p.1)) => "refused" saying "Parse Error"
asked PatternCall : (matching "Vector2(1, 2)" "Vector2(1, 2)") => "1"
asked PatternCallValue : (matching "1" "abs(q + randi())") => "refused" saying "Parse Error"
asked PatternBindTwo : (matching "1" "1, var x") => "refused" saying "Parse Error"
asked MatchBranches : (run ["match 1:", "\t@warning_ignore(\"unreachable_pattern\")", "\t1: return 1", "return 2"]) => "1"
asked MatchPass : (run ["match 1:", "\tpass", "return 2"]) => "2"
asked MatchPassAmong : (run ["match 1:", "\tpass", "\t1: return 1", "\tpass", "return 2"]) => "1"
asked MatchOther : (c ∈ ["@export", "@warning_ignore_start(\"unused_variable\")", "pass;"].zipIdx)
  (.script (10820 + c.2) (run ["match 1:", "\t" ++ c.1, "\t2: return 1", "return 2"])) => "refused" saying "Parse Error"
asked MatchNoteLast : (run ["match 1:", "\t1: pass", "\t@warning_ignore(\"unused_variable\")", "return 2"]) => "refused" saying "Parse Error"
asked PatternWhenName : (run ["var when = 1", "match 1:", "\twhen: return 5"]) => "5"

end Basis.Lexical
