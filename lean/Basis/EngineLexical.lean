import Basis.Form

/-
What Godot answers about words, lines, blocks and the forms of declarations, statements and patterns (01). The order of
operators is in EngineRanks.lean.

Beside a refusal there is a source that differs from it in the one point and compiles, where there is one.
-/

namespace Basis.Lexical

/-- A script whose `f()` gives a value. -/
def value (code : String) : String := "static func f():\n\treturn " ++ code ++ "\n"

/-- A script whose `f()` has these lines, one step in. -/
def run (lines : List String) : String := "static func f():\n" ++ String.join (lines.map fun line => "\t" ++ line ++ "\n")

/-- A script that writes a file of these bytes and gives what its `g()` gives, which is its name. Each one has a name of its own: Godot
keeps the class of a path, and goes on with the old one if it cannot read the new file. -/
def file (name bytes : String) : String :=
  "static func f():\n\tvar h := FileAccess.open(\"res://" ++ name ++ ".gd\", FileAccess.WRITE)\n\th.store_buffer(PackedByteArray([" ++ bytes ++
  "]) + \"static func g(): return '" ++ name ++ "'\\n\".to_utf8_buffer())\n\th.close()\n" ++
  "\tvar s: Variant = ResourceLoader.load(\"res://" ++ name ++ ".gd\", \"\", ResourceLoader.CACHE_MODE_IGNORE)\n" ++
  "\treturn s.g() if s is GDScript and s.can_instantiate() else \"refused\"\n"

/-- A script that lets Godot write the documentation of these files, in a folder of its own, and gives for each what stands there about the class and about `a`. -/
def docs (name : String) (files : List String) : String :=
  "static func f():\n\tvar here := ProjectSettings.globalize_path(\"res://docs_" ++ name ++ "\")\n\tDirAccess.make_dir_recursive_absolute(here + \"/in\")\n" ++
  "\tDirAccess.make_dir_recursive_absolute(here + \"/out\")\n" ++
  "\tFileAccess.open(here + \"/in/project.godot\", FileAccess.WRITE).store_string(\"config_version=5\\n\")\n" ++
  "\tvar all := [" ++ ", ".intercalate (files.map fun file => "\"" ++ file.replace "\n" "\\n" ++ "\"") ++ "]\n" ++
  "\tfor i in all.size(): FileAccess.open(here + \"/in/%d.gd\" % i, FileAccess.WRITE).store_string(all[i])\n" ++
  "\tOS.execute(OS.get_executable_path(), [\"--headless\", \"--path\", here + \"/in\", \"--doctool\", here + \"/out\", \"--gdscript-docs\", \"res://\"])\n" ++
  "\treturn range(all.size()).map(func(i):\n\t\tvar xml := FileAccess.get_file_as_string(here + \"/out/%d.gd.xml\" % i)\n" ++
  "\t\treturn [xml.get_slice(\"<brief_description>\", 1).get_slice(\"<\", 0).strip_edges(), " ++
  "xml.get_slice(\"<member name=\\\"a\\\"\", 1).get_slice(\">\", 1).get_slice(\"<\", 0).strip_edges()])\n"

/-! ## Files and lines -/

/-- An `é` in a comment, in UTF-8. -/
asked FilePlain : (file "plain" "0x23, 0xC3, 0xA9, 0x0A") => "plain"
/-- The same one in Latin-1. -/
asked FileLatin : (file "latin" "0x23, 0xE9, 0x0A")
    => "refused" saying "5: Script 'res://latin.gd' contains invalid unicode (UTF-8), so it was not loaded. | 5: Failed loading resource: res://latin.gd. | 5: Error loading resource: 'res://latin.gd'."
asked FileBom : (file "bom" "0xEF, 0xBB, 0xBF") => "bom"
asked FileTwoBoms : (file "boms" "0xEF, 0xBB, 0xBF, 0xEF, 0xBB, 0xBF")
    => "refused" saying "1: Parse Error: Invalid character \"\ufeff\" (U+FEFF). | 5: Failed to load script \"res://boms.gd\" with error \"Parse error\"."
asked CrLf : "static func f():\r\n\treturn 1\r\n" => "1"
asked CrAlone : "var a = 1\rvar b = 2\n" => "refused" saying "1: Parse Error: Stray carriage return character in source code."
asked CrInComment : "# a\r b\nvar a = 1\n" => "compiles"
asked CrInText : "static func f():\n\treturn 'a\rb'.unicode_at(1)\n" => "13"
asked Comments : "# a\n## b\n### c\nstatic func f(): # d\n\treturn \"# e\" # f\n" => "# e"
/-- Lines that touch the member or its annotation, and one behind it. -/
asked DocAbove : (docs "above" ["extends Node\n## one\nvar a = 1\n", "extends Node\n## one\n## two\n@export\nvar a = 1\n", "extends Node\n### one\nvar a = 1\n",
  "extends Node\nvar a = 1 ## one\n", "## one\nvar a = 1\n"]) => "[[\"\", \"one\"], [\"\", \"one two\"], [\"\", \"# one\"], [\"\", \"one\"], [\"\", \"one\"]]"
/-- Lines in front of the first member that do not touch it. -/
asked DocOfFile : (docs "file" ["## one\nextends Node\nvar a = 1\n", "extends Node\n## one\n\nvar a = 1\n", "extends Node\n## one\n\n## two\nvar a = 1\n",
  "extends Node\n## one\n\n## two\n\n## three\nvar a = 1\n"]) => "[[\"one\", \"\"], [\"one\", \"\"], [\"one\", \"two\"], [\"one\", \"three\"]]"
/-- Between an annotation and what it is about: of the first member they are about the class, of another one about nothing. -/
asked DocBetween : (docs "between" ["extends Node\n@export\n## one\nvar a = 1\n", "extends Node\n## one\n@export\n## two\nvar a = 1\n",
  "extends Node\nvar b = 1\n@export\n## one\nvar a = 1\n"]) => "[[\"one\", \"\"], [\"\", \"one\"], [\"\", \"\"]]"
/-- Above the member, and behind it as well: the one behind it counts. -/
asked DocBoth : (docs "both" ["extends Node\nvar b = 1\n## one\nvar a = 1 ## two\n"]) => "[[\"\", \"two\"]]"
/-- At the first member the lines above it are about the class then. -/
asked DocBothFirst : (docs "both_first" ["extends Node\n## one\nvar a = 1 ## two\n"]) => "[[\"one\", \"two\"]]"

asked BracketLines : (run ["return [max(1,", "", "# x", "  2), {", "'a': [", "3]}]"]) => "[2, { \"a\": [3] }]"
/-- Of a type outside of other brackets. -/
asked BracketLinesType : (c ∈ [("var a: Array[\n\tint\n]\n", "1: Parse Error: Expected type for collection after \"[\"."),
  ("func g() -> Array[\n\tint\n]: return []\n", "1: Parse Error: Expected type for collection after \"[\"."),
  (run ["var a = [] as Array[", "\tint", "]"], "2: Parse Error: Expected type for collection after \"[\"."),
  ("var a: Array[int\n]\n", "1: Parse Error: Expected closing \"]\" after collection type.")].zipIdx) (.script (10900 + c.2) c.1.1) => "refused" saying c.1.2
/-- Of a type within the parentheses of the parameters. -/
asked BracketLinesParam : "func g(a: Array[\n\tint\n], b: Dictionary[\n\tint,\n\tint\n]): pass\n" => "compiles"
asked BracketLinesSet : "var x:\n\tset(\n\t\tv\n\t): x = v\n" => "refused" saying "2: Parse Error: Expected parameter name after \"(\"."
asked SlashThen : (c ∈ [" ", " # x", "\t"].zipIdx) (.script (10000 + c.2) ("var a = 1 + \\" ++ c.1 ++ "\n\t2\n"))
    => "refused" saying "1: Parse Error: Expected new line after \"\\\"."
asked SlashOver : (run ["return 1 + \\", "", "  ", " # x", "        2"]) => "3"
asked SlashFirst : (run ["\\", "return 5"]) => "5"
/-- In the last line of the file, also with an empty line or a comment behind it, where no block is open. -/
asked SlashLast : (c ∈ ["var a = 1 \\\n", "var a = 1 \\\n\n", "var a = 1 \\\n# x\n"].zipIdx) (.script (10904 + c.2) c.1) => "compiles"
/-- In a block with nothing behind it, and in a body in the line. -/
asked SlashLastBlock : (c ∈ ["static func f():\n\treturn 1 \\\n", "static func f(): return 1 \\\n\n"].zipIdx) (.script (10907 + c.2) c.1) => "1"
/-- In a block with an empty line or a comment behind it. -/
asked SlashLastThen : (c ∈ ["\n", "# x\n"].zipIdx) (.script (10830 + c.2) ("static func f():\n\treturn 1 \\\n" ++ c.1)) => "refused" saying "2: Parse Error: Expected end of statement after return statement, found \"Dedent\" instead."
/-- Without a line break behind it, and without one behind the line that it joins to its own. -/
asked SlashNoBreak : (c ∈ [("var a = 1 \\", "1: Parse Error: Expected new line after \"\\\"."),
  ("static func f():\n\treturn 1 + \\\n\t2", "3: Parse Error: Expected end of statement after return statement, found \"Dedent\" instead.")].zipIdx)
    (.script (10909 + c.2) c.1.1) => "refused" saying c.1.2
/-- Where no block is open the last line needs none. -/
asked SlashNoBreakTop : "var a = 1 + \\\n2" => "compiles"
asked SlashWrong : "var a = 1 + \\\n\nvar b = 2\n" => "refused" saying "1: Parse Error: Expected expression after \"+\" operator."
asked SlashInBrackets : (run ["return [1, \\", "2, \\", "]"]) => "[1, 2]"
asked SlashElse : (run ["if false: pass \\", "else: return 2",
  "return 1"]) => "refused" saying "2: Parse Error: Expected end of statement after \"pass\", found \"else\" instead."

asked Semicolon : (run ["var a = 1; var b = 2; return a + b"]) => "3"
asked SemicolonLast : (run ["var a = 1;", "return a;"]) => "1"
asked SemicolonTwice : (run ["pass;;", "return 1"]) => "1"
asked SemicolonTwiceMembers : "var a = 1;; var b = 2; ;\n" => "compiles"
/-- A line with nothing else, behind another member and behind a statement. -/
asked SemicolonLine : (c ∈ ["var a = 1\n;\nstatic func f(): return 1\n", run ["pass", ";", "return 1"]].zipIdx) (.script (10835 + c.2) c.1) => "1"
asked SemicolonAlone : (run [";", "return 1"]) => "refused" saying "2: Parse Error: Expected statement, found \";\" instead."
/-- A line that begins with it and goes on, behind a statement and behind a member. -/
asked SemicolonBegins : (c ∈ [run ["var a = 1", "; a += 1; return a"],
  "var a = 1\n; var b = 2\nstatic func f(): return new().b\n"].zipIdx) (.script (10911 + c.2) c.1) => "2"
/-- What stands behind `;` is a part of the body in the line. -/
asked SemicolonBody : (run ["var r = 0", "if false: r = 1; r = 2", "return r"]) => "0"
/-- Such a line goes on with the body in the line above it. Without the `;` it does not. -/
asked SemicolonBeginsBody : (c ∈ [(["var r = 0", "if false: pass", "; r += 1", "return r"], "0"),
  (["var r = 0", "if false: pass", "r += 1", "return r"], "1")].zipIdx) (.script (10913 + c.2) (run c.1.1)) => c.1.2
asked SemicolonBeforeIf : (run ["var r = 0; if true: r = 1", "return r"]) => "1"
asked SemicolonMembers : "var a = 1; var b = 2;\nclass A:\n\tvar c = 1; var d = 2\n" => "compiles"
asked SemicolonHead : "class_name LexicalHead; extends Node; var a = 1\n" => "compiles"

/-- 300 levels of parentheses, and 90 of blocks. -/
asked Deep : ("static func f(): return " ++ "".pushn '(' 300 ++ "1" ++ "".pushn ')' 300 ++ "\n") => "1"
asked DeepBlocks : ("static func f():\n" ++ String.join ((List.range 90).map fun n => "".pushn '\t' (n + 1) ++ "if true:\n") ++ "".pushn '\t' 91 ++ "return 1\n")
    => "1"

/-! ## Blocks -/

asked BlankLines : "static func f():\n\tvar a = 1\n\n      \n  # x\n\t\t\t# y\n# z\n\treturn a\n" => "1"
asked MixedInBrackets : (run ["return [1,", "    2]"]) => "[1, 2]"
asked MixedBehindSlash : (run ["return 1 + \\\n    2"]) => "3"
asked MixedInLine : (c ∈ [run [" return 1"], "static func f():\n \treturn 1\n"].zipIdx) (.script (10915 + c.2) c.1)
    => "refused" saying "2: Parse Error: Mixed use of tabs and spaces for indentation."
asked MixedInFile : "static func f():\n\treturn 1\nstatic func g():\n    return 1\n"
    => "refused" saying "4: Parse Error: Used space character for indentation instead of tab as used before in the file."
asked Spaces : "static func f():\n    return 1\nstatic func g():\n    return 1\n" => "1"
asked FirstLine : "\tvar a = 1\n" => "refused" saying "1: Parse Error: Unexpected \"Indent\" in class body."
asked AllLinesDeep : "\tvar a = 1\n\tvar b = 2\n" => "refused" saying "1: Parse Error: Unexpected \"Indent\" in class body."
asked BlockByDepth : "static func f():\n   if false:\n            return 1\n   return 2\n" => "2"
asked IndentAlone : (run ["pass", "\treturn 1"]) => "refused" saying "3: Parse Error: Expected statement, found \"Indent\" instead."
asked DedentWrong : "static func f():\n\t\tif true:\n\t\t\t\tpass\n\t\t\treturn 1\n"
    => "refused" saying "4: Parse Error: Unindent doesn't match the previous indentation level."
asked NoBreakAtEnd : "static func f():\n\tif true:\n\t\treturn 1" => "1"
/-- Without a line break behind it, a last line that has a lambda in brackets is refused. -/
asked NoBreakLambda : (c ∈ [("static func f():\n\treturn [func(): return 1].size()", "1", ""),
  ("static func f():\n\tprint(func(): pass)", "refused", "3: Parse Error: Expected end of file."),
  ("func g(): print(func(): pass)", "compiles", "")].zipIdx) (.script (10917 + c.2) c.1.1) => c.1.2.1 saying c.1.2.2

/-- Each body in its line and as a block. -/
asked Bodies : ("var p:\n\tget: return 1\n\tset(v): pass\nvar q:\n\tget:\n\t\treturn 1\n\tset(v):\n\t\tpass\n" ++
  run ["var r = 0", "if false: pass", "elif false: pass", "else: r += 1", "if false:", "\tpass", "elif false:", "\tpass", "else:", "\tr += 1", "while r < 3: r += 1",
    "while r < 4:", "\tr += 1", "for i in 2: r += 1", "for i in 2:", "\tr += 1", "match r:", "\t8: r += 1", "\t_:", "\t\tpass", "return r"]) => "9"
/-- A comment is no body. -/
asked EmptyBody : (c ∈ [(run ["if true:", "return 1"], "2: Parse Error: Expected indented block after \"if\" block."),
  (run ["if true:", "\t# x", "return 1"], "2: Parse Error: Expected indented block after \"if\" block."),
  (run ["while false:", "\t# x", "return 1"], "2: Parse Error: Expected indented block after \"while\" block."),
  ("func g():\n\t# x\nvar a = 1\n", "1: Parse Error: Expected indented block after function declaration."),
  ("class A:\n\t# x\nvar a = 1\n", "1: Parse Error: Expected indented block after class declaration.")].zipIdx) (.script (10920 + c.2) c.1.1)
    => "refused" saying c.1.2
/-- Bodies that do nothing, without a `pass`. -/
asked BodyOther : (c ∈ [["if true:", "\t'a text'", "return 1"], ["if true:", "\t@warning_ignore_start(\"unused_variable\")", "return 1"],
  ["if true: 'a text'", "return 1"]].zipIdx) (.script (10925 + c.2) (run c.1)) => "1"
asked CompoundInLine : (c ∈ [["if true: if true: return 1", "return 2"], ["if true: while true: return 1"], ["if true: for i in 3: return 1", "return 2"],
  ["if true: match 1:", "\t1: return 1", "return 2"]].zipIdx) (.script (10928 + c.2) (run c.1)) => "1"
asked CompoundNotLast : (run ["if true: if false: return 1; return 2", "return 3"]) => "3"
asked ElseSameLine : (c ∈ [("if false: pass else: return 2", "2: Parse Error: Expected end of statement after \"pass\", found \"else\" instead."),
  ("if false: pass; else: return 2", "2: Parse Error: Expected statement, found \"else\" instead.")].zipIdx) (.script (10020 + c.2) (run [c.1.1,
  "return 1"])) => "refused" saying c.1.2
/-- The outer `if` has its `else` already. -/
asked ElseOne : (run ["if false: return 1", "else: if false: return 2", "else: return 3"]) => "3"
/-- Two could take the `else` or the `elif`: the inner one gets it, though it stands in the line of both. -/
asked ElseTwo : (c ∈ [["if false: if true: return 1", "else: return 2", "return 3"], ["if false: if true:", "\t\treturn 1", "else: return 2", "return 3"],
  ["if false: while true: if false: return 1", "else: return 2", "return 3"],
  ["if false: if false: return 1", "elif true: return 2", "return 3"]].zipIdx) (.script (10932 + c.2) (run c.1)) => "3"
asked ClassInLine : "class A: pass\nclass B: var x = 1\n" => "compiles"
asked ClassFuncInLine : "class A extends RefCounted: func g(x): return x\nclass B: class C: pass;\nstatic func f(): return A.new().g(5)\n" => "5"
/-- What stands behind a `;`, `static` or an annotation goes to the class around, without a word: whether that one has it, and whether `A` does. -/
asked ClassLineRest : (c ∈ ["var x = 1; var y = 2", "static func y(): return 2",
  "@export var y = 2"].zipIdx) (.script (10936 + c.2) ("class A: " ++ c.1 ++ "\nstatic func f(): return [new(), A.new()].map(func(a): return \"y\" in a or a.has_method(\"y\"))\n")) => "[true, false]"
/-- And it is not static there. -/
asked ClassLineStatic : "class A: static func y(): return 2\nstatic func f(): return y()\n"
    => "refused" saying "2: Parse Error: Cannot call non-static function \"y()\" from the static function \"f()\"."
/-- Behind a function the `;` goes on with its body. -/
asked ClassLineBody : "class A: func g(): pass; var y = 1\nstatic func f(): return \"y\" in new() or \"y\" in A.new()\n" => "false"
asked MatchInLine : (run ["match 1: 1: return 1"]) => "refused" saying "2: Parse Error: Expected a newline after \"match\" statement."
asked AccessorsInLine : "var x: get: return 1\n" => "refused" saying "1: Parse Error: Property with inline code must go to an indented block."

/-! ## Lambdas -/

/-- The name of a lambda is that of a variable around it, in its default and in its body. -/
asked LambdaNameOutside : (run ["var me := 5", "var g := func me(x: int = me): return [x, me]", "return g.call()"]) => "[5, 5]"
asked LambdaNameUnknown : (c ∈ ["func up(x: int = up.call(1)): return x", "func up(x: int): return up.call(x)"].zipIdx) (.script (20350 + c.2) (run ["var g := " ++ c.1, "return g"]))
    => "refused" saying "2: Parse Error: Identifier \"up\" not declared in the current scope."
asked LambdaToComma : (run ["return [func(): return 1, func(): return 2].size()"]) => "2"
/-- What the last statement cannot take ends the body as well: the `:` and the `else` of what stands around the lambda. -/
asked LambdaToColon : (c ∈ [["return {func(): return 1: 2}.size()"], ["return [5 if func(): return 1 else 6].size()"], ["if func(): return 1: return 1"], ["match func(): return 1:", "\t_: return 1"]].zipIdx)
  (.script (10710 + c.2) (run c.1)) => "1"
asked LambdaToAccessor : "var x = func(): pass: set = s\nfunc s(v): pass\n" => "compiles"
/-- Where nothing separates it, a second statement stands behind the lambda and not in it: it runs where the lambda is made. With a `;` it runs with the call. -/
asked LambdaNoSeparator : (c ∈ [(["var r = [0]", "var g = func(): r[0] += 1 r[0] += 2", "return r[0]"], "2"),
  (["var r = [0]", "var g = func(): r[0] += 1; r[0] += 2", "return r[0]"], "0"),
  (["var r = [0]", "var g = func(): r[0] += 1 r[0] += 2", "g.call()", "return r[0]"], "3"),
  (["var r = [0]", "var g = func(): r[0] += 1; r[0] += 2", "g.call()", "return r[0]"], "3")].zipIdx) (.script (10939 + c.2) (run c.1.1)) => c.1.2
/-- In brackets nothing can stand there. -/
asked LambdaNoSeparatorBrackets : (value "[func(): pass pass].size()") => "refused" saying "2: Parse Error: Expected closing \"]\" after array elements."
/-- The `else` of an `if` within the lambda can follow in the line. -/
asked LambdaElseInLine : (c ∈ [["var g = func(b): if b: return 1 else: return 3", "return g.call(false)"],
  ["var g = func(b): \\", "\tif b: \\", "\t\treturn 1 \\", "\telse: \\", "\t\treturn 3", "return g.call(false)"]].zipIdx) (.script (10943 + c.2) (run c.1)) => "3"
/-- An operator or a point behind the last statement does not end the body. -/
asked LambdaNotBehind : (c ∈ ["pass.x", "pass + 1", "pass if true else 2"].zipIdx) (.script (10720 + c.2) (value ("[func(): " ++ c.1 ++ "]"))) => "refused" saying "2: Parse Error: Expected closing \"]\" after array elements."
asked LambdaSemicolon : (run ["return [func(): pass; return 7, 3][0].call()"]) => "7"
asked LambdaSemicolonLast : (run ["return [func(): pass;, 3].size()"])
    => "refused" saying "2: Parse Error: Expected newline after \";\" at the end of lambda declaration."
asked LambdaLineInBrackets : (run ["return [func(): return 1", "].size()"]) => "1"
/-- The body ends with the line in brackets as well, and nothing can go on behind it. -/
asked LambdaLineGoesOn : (run ["return [func(): return [5, 6]",
  ".size()].size()"]) => "refused" saying "2: Parse Error: Expected closing \"]\" after array elements."
asked LambdaInnerBrackets : (run ["return [func(): return [1, 2,", "3], 4][0].call()"]) => "[1, 2, 3]"
asked LambdaSlash : (run ["var g = func(): return [5, 6] \\", "", "# x", ".size()", "return g.call()"]) => "2"
asked LambdaSlashInBrackets : (run ["return [func(): return [5, 6] \\", "\t.size()][0].call()"]) => "2"
asked LambdaBlockBelow : (run ["var g = func(b): if b:", "\t\treturn 1", "return [g.call(true), [func(b): if b:", "\t\treturn 2", "][0].call(true)]"]) => "[1, 2]"
/-- The last statement can also have a lambda with a block. -/
asked LambdaInLambda : (run ["return [func(): return func():", "\t\treturn 7", "][0].call().call()"]) => "7"
asked LambdaElse : (run ["return [func(b): if b: return 1", "else: return 2][0].call(false)"]) => "2"
asked LambdaElseDeeper : (run ["return [func(b): if b: return 1",
  "\telse: return 2][0].call(false)"]) => "refused" saying "2: Parse Error: Expected closing \"]\" after array elements."
asked LambdaElseBare : (run ["var g = func(b): if b: return 1", "else: return 2", "return g.call(false)"]) => "2"
asked LambdaBlock : (run ["return [", "          func(n):", "\tvar m = n * 2", "\treturn m", "][0].call(4)"]) => "8"
asked LambdaEnds : (run ["return [func():", "\t\treturn 1, func():", "\t\treturn 2", "\t\t\t\t, func():", "\t\treturn 3", "].size()"]) => "3"
/-- A bracket in a line of its own behind a block that stands 7 blanks in, in a statement that stands 2 in: how far in that line may begin. -/
asked LambdaClose : (c ∈ [("", "6", ""), ("  ", "6", ""), ("   ", "refused", "4: Parse Error: Unindent doesn't match the previous indentation level."),
  ("       ", "6", ""), ("         ", "6", ""), ("\t", "refused",
  "4: Parse Error: Unindent doesn't match the previous indentation level.")].zipIdx)
    (.script (10945 + c.2) ("static func f():\n  return [func():\n       return 6\n" ++ c.1.1 ++ "][0].call()\n")) => c.1.2.1 saying c.1.2.2
/-- Brackets within brackets, closed one after the other. -/
asked LambdaCloseTwo : (c ∈ [("func g(x): return x\nfunc h():\n\tg(g(\n\t\t\tfunc():\n\t\t\t\tpass\n\t\t)\n\t)\n", "refused",
  "6: Parse Error: Unindent doesn't match the previous indentation level."),
  ("func g(x): return x\nfunc h():\n\tg(g(\n\t\tfunc():\n\t\t\tpass\n\t\t)\n\t)\n", "refused",
  "6: Parse Error: Unindent doesn't match the previous indentation level."),
  ("func g(x): return x\nfunc h():\n\tg(\n\t\tfunc():\n\t\t\tpass\n\t)\n", "compiles", "")].zipIdx) (.script (10951 + c.2) c.1.1) => c.1.2.1 saying c.1.2.2
asked LambdaBetween : (run ["return [func():", "\t\treturn 1",
  "\t.bind(1)].size()"]) => "refused" saying "4: Parse Error: Unindent doesn't match the previous indentation level."
asked LambdaCommaDeep : (run ["return [func(n):", "\tif n:", "\t\tif n:", "\t\t\treturn 7, 3][0].call(true)"]) => "7"
/-- A comma or a bracket behind a branch of `match`, or in the next line as far in as the branch. -/
asked LambdaMatchTail : (c ∈ [(["return [func(n):", "\tmatch n:", "\t\t_: return 8, 3][0].call(2)"], "4: Parse Error: Expected expression for match pattern."),
  (["return [func(n):", "\tmatch n:", "\t\t_: return 8][0].call(2)"], "4: Parse Error: Expected expression for match pattern."),
  (["return [func(n):", "\tmatch n:", "\t\t_:", "\t\t\treturn 8, 3][0].call(2)"], "5: Parse Error: Expected expression for match pattern."),
  (["return [func(n):", "\tmatch n:", "\t\t_: return 8", "\t\t, 3][0].call(2)"],
  "4: Parse Error: Expected expression for match pattern.")].zipIdx) (.script (10954 + c.2) (run c.1.1)) => "refused" saying c.1.2
/-- In a line that is less far in. -/
asked LambdaMatchClosed : (c ∈ [["return [func(n):", "\tmatch n:", "\t\t1, 2: return 7", "\t\t_: return 8", ", 3][0].call(2)"],
  ["return [func(n):", "\tmatch n:", "\t\t_: return 7", "\t, 3][0].call(2)"],
  ["return [func(n):", "\tmatch n:", "\t\t_: return 7", "][0].call(2)"]].zipIdx) (.script (10958 + c.2) (run c.1)) => "7"
/-- A name in the next line does not go on with the expression around the lambda. -/
asked LambdaGoesOn : (c ∈ [["return [func():", "\treturn 1", ".bind(1)].size()"],
  ["return [func():", "\treturn 1", "if true else 2].size()"]].zipIdx) (.script (10961 + c.2) (run c.1))
    => "refused" saying "4: Parse Error: Expected closing \"]\" after array elements."
asked LambdaCallable : (run ["return (func(): return 1).call()"]) => "1"
asked LambdaSetter : "var x = func():\n\tpass\n: set = s\nfunc s(v): pass\n" => "compiles"
/-- Behind a body in the line as well. -/
asked LambdaLineGetter : "var x = func(): return 2\n: get = h\nfunc h(): return x\nstatic func f(): return new().x.call()\n" => "2"
/-- But not behind another value, or in parentheses. -/
asked ValueSetter : (c ∈ ["var x = 1\n: set = s\nfunc s(v): pass\n",
  "var x = (func(): pass)\n: set = s\nfunc s(v): pass\n"].zipIdx) (.script (10963 + c.2) c.1) => "refused" saying "2: Parse Error: Unexpected \":\" in class body."
/-- Nor behind a variable of a function. -/
asked LambdaLocalSetter : "func g():\n\tvar x = func():\n\t\tpass\n\t: set = s\nfunc s(v): pass\n"
    => "refused" saying "4: Parse Error: Expected statement, found \":\" instead."
/-- Without a body it is no value. -/
asked LambdaNoBody : (c ∈ ["[func()]", "[func() -> int]", "(func())"].zipIdx) (.script (10700 + c.2) (value c.1)) => "refused" saying "2: Parse Error: Expected \":\" after lambda declaration."
asked LambdaForms : (run ["var g = func name(a: int, b = 2, ...c) -> int: return a + b", "return g.call(1)"]) => "3"

/-! ## Words -/

asked Names : (run ["var größe = 1", "var Größe = 2", "var 名前 = 3", "var _x1 = 4", "return [größe, Größe, 名前, _x1]"]) => "[1, 2, 3, 4]"
/-- An `é` as one character, and as an `e` with a mark behind it. -/
asked NamesSameLook : (run ["var é = 1", "var e\u0301 = 2", "return [é, e\u0301]"]) => "[1, 2]"
/-- How many characters a name can begin with, and how many it can go on with: those of Unicode 18.0 with XID_Start and
XID_Continue, and `_`. tests/grammar/letters.py asks which. -/
asked NameLetters : (run ["var found := []", "for before: String in [\"\", \"a\"]:", "\tvar n := 0", "\tfor c in range(1, 0x110000):",
  "\t\tif (c < 0xD800 or c > 0xDFFF) and (before + char(c)).is_valid_unicode_identifier(): n += 1", "\tfound.append(n)", "return found"]) => "[158717, 162081]"
/-- A digit of another script, and a mark on the letter before it. -/
asked NamesGoOn : (run ["var a\u0663 = 1", "var e\u0301 = 2", "return a\u0663 + e\u0301"]) => "3"
/-- An arrow, a blank that does not break, a character without a width, and an emoji. -/
asked NamesRefused : (c ∈ [("→", "1: Parse Error: Invalid character \"→\" (U+2192)."), ("\u00a0", "1: Parse Error: Invalid white space character U+00A0."),
  ("\u200b", "1: Parse Error: Invalid white space character U+200B."),
  ("😀", "1: Parse Error: Invalid character \"😀\" (U+1F600).")].zipIdx) (.script (10050 + c.2) ("var a" ++ c.1.1 ++ "b = 1\n")) => "refused" saying c.1.2
/-- The first letter is a Cyrillic one, and the name looks like `as`. -/
asked NameLikeWord : "var аs = 1\n" => "refused" saying "1: Parse Error: Identifier \"аs\" is visually similar to the GDScript keyword \"as\" and thus not allowed."
/-- The same letter in a name that looks like no word of the language. -/
asked NameLikeOther : "var аb = 1\n" => "compiles"
def reserved : List String :=
  ["and", "as", "assert", "await", "break", "breakpoint", "class", "class_name", "const", "continue", "elif", "else", "enum", "extends", "false", "for", "func",
   "if", "in", "is", "not", "null", "or", "pass", "return", "self", "signal", "static", "super", "true", "var", "while"]
asked Reserved : (w ∈ reserved.zipIdx) (.script (10100 + w.2) ("var " ++ w.1 ++ " = 1\n"))
    => "refused" saying "1: Parse Error: Expected variable name after \"var\"."
asked ReservedMore : (w ∈ ["void", "preload", "yield", "namespace", "trait",
  "_"].zipIdx) (.script (10140 + w.2) ("var " ++ w.1 ++ " = 1\n")) => "refused" saying "1: Parse Error: Expected variable name after \"var\"."
/-- In the other places of a name. -/
asked ReservedElsewhere : (c ∈ [("func if(): pass\n", "1: Parse Error: Expected function name after \"func\"."),
  ("func g(if): pass\n", "1: Parse Error: Expected parameter name."),
  ("class if: pass\n", "1: Parse Error: Expected identifier for the class name after \"class\"."),
  ("const if = 1\n", "1: Parse Error: Expected constant name after \"const\"."), ("enum { if }\n", "1: Parse Error: Expected identifier for enum key."),
  ("signal if\n", "1: Parse Error: Expected signal name after \"signal\".")].zipIdx) (.script (10965 + c.2) c.1.1) => "refused" saying c.1.2
asked AfterDot : (w ∈ (reserved.filter (· ∉ ["true", "false", "null"])).zipIdx) (.script (10150 + w.2) (value ("{'" ++ w.1 ++ "': 5}." ++ w.1))) => "5"
asked AfterDotValue : (w ∈ ["true", "false", "null"].zipIdx) (.script (10190 + w.2) (value ("{}." ++ w.1)))
    => "refused" saying "2: Parse Error: Expected identifier after \".\" for attribute access."
asked InPath : ("extends Node\nfunc g(): return [" ++ ", ".intercalate ((reserved.filter (· ∉ ["true", "false",
  "null"])).map ("$A/" ++ ·)) ++ ", $class, $A/\"true\"]\n") => "compiles"
asked InPathValue : (c ∈ ["true", "false", "null"].zipIdx) (.script (10971 + c.2) ("extends Node\nfunc g(): return $A/" ++ c.1 ++ "\n"))
    => "refused" saying "2: Parse Error: Expected node path as string or identifier after \"/\"."
asked Contextual : (w ∈ ["async", "get", "implements", "interface", "match", "pub", "set", "struct", "when"].zipIdx)
  (.script (10200 + w.2) (run ["var " ++ w.1 ++ " = 5", "return " ++ w.1])) => "5"
asked ContextualFunctions : "static func match(a): return a\nstatic func when(a): return a\nstatic func f(): return match(when(5))\n" => "5"
asked NameNone : "var None = 1\n" => "compiles"
asked MatchStatement : (run ["match (1):", "\t1: return 5"]) => "5"
/-- At the begin of a statement `match` is no name in Godot. -/
asked MatchName : (c ∈ [(run ["var match = 1", "match = 2", "return match"], "3: Parse Error: Expected expression to test after \"match\"."),
  (run ["var match = [1]", "match[0] = 2", "return match"], "3: Parse Error: Assignment is not allowed inside an expression."),
  ("static func match(a): return a\nstatic func f():\n\tmatch(1)\n\treturn 1\n",
  "3: Parse Error: Expected \":\" after \"match\" expression.")].zipIdx) (.script (10974 + c.2) c.1.1) => "refused" saying c.1.2
/-- A member cannot have the name of a type of the engine. -/
asked NameTypeMember : (c ∈ [("var int = 1\n", "1: Parse Error: The member \"int\" cannot have the same name as a builtin type."),
  ("var Node = 1\n", "1: Parse Error: The member \"Node\" shadows a native class.")].zipIdx) (.script (10977 + c.2) c.1.1) => "refused" saying c.1.2
/-- A variable of a function can. -/
asked NameTypeLocal : (run ["var int = 5", "return int"]) => "5"

asked Values : (value "[true, false, null]") => "[true, false, <null>]"
asked WholeNumbers : (value "[1_000, 007, 0b1010, 0B1_1, 0xfF, 0XF_F, 9223372036854775807]") => "[1000, 7, 10, 3, 255, 255, 9223372036854775807]"
asked NumbersRefused : (c ∈ [("1__0", "2: Parse Error: Multiple underscores cannot be adjacent in a numeric literal."),
  ("0x_F", "2: Parse Error: Unexpected underscore after \"0x\"."), ("0b_1", "2: Parse Error: Unexpected underscore after \"0b\"."),
  ("0b1__0", "2: Parse Error: Multiple underscores cannot be adjacent in a numeric literal."), ("0x", "2: Parse Error: Expected hexadecimal digit after \"0x\"."),
  ("0b", "2: Parse Error: Expected binary digit after \"0b\"."), ("0b12", "2: Parse Error: Invalid numeric notation."),
  ("0o17", "2: Parse Error: Invalid numeric notation."), ("1._5", "2: Parse Error: Unexpected underscore after decimal point."),
  ("1e", "2: Parse Error: Expected exponent value after \"e\"."), ("1e_1", "2: Parse Error: Expected exponent value after \"e\"."),
  ("1e+", "2: Parse Error: Expected exponent value after \"e\".")].zipIdx) (.script (10979 + c.2) (value c.1.1)) => "refused" saying c.1.2
/-- A `_` behind the last digit, before a point, and behind the last part. -/
asked UnderscoreLast : (value "[1_, 1_.5, 1.5_, 0xF_, 0b1_]") => "[1, 1.5, 1.5, 15, 1]"
/-- The smallest whole number, in each way of writing. -/
asked LiteralLeast : (value "[-9223372036854775808, -0x8000000000000000, -0b1000000000000000000000000000000000000000000000000000000000000000]")
    => "[-9223372036854775808, -9223372036854775808, -9223372036854775808]"
/-- A whole number that is written where a float is wanted, also behind a minus. -/
asked LiteralToFloat : (run ["var x: float = 1", "var y: float = -0", "return [typeof(x), 1 / y]"]) => "[3, inf]"
asked LiteralInexact : (run ["var x: float = 9007199254740993", "return x == 9007199254740992.0"]) => "true"
/-- The numbers are worked out as they stand, and the result goes to the place. -/
asked LiteralsWorkedOut : (run ["var x: float = 1 / 2", "return x"]) => "0.0"
/-- A number that does not fit becomes another one, some with an error that stops nothing. -/
asked LiteralOver : (c ∈ [("9223372036854775808", "-9223372036854775808", ""), ("-9223372036854775809", "9223372036854775807", ""),
  ("99999999999999999999", "9223372036854775807", "Cannot represent 99999999999999999999 as a 64-bit signed integer, since the value is too large."),
  ("0x8000000000000000", "9223372036854775807", "Cannot represent 0x8000000000000000 as a 64-bit signed integer, since the value is too large."),
  ("- 0x8000000000000000", "-9223372036854775807", "Cannot represent 0x8000000000000000 as a 64-bit signed integer, since the value is too large."),
  ("0xFFFFFFFFFFFFFFFF", "9223372036854775807", "Cannot represent 0xFFFFFFFFFFFFFFFF as a 64-bit signed integer, since the value is too large."),
  ("0x1FFFFFFFFFFFFFFFF", "9223372036854775807", "Cannot represent 0x1FFFFFFFFFFFFFFFF as a 64-bit signed integer, since the value is too large."),
  ("0b1000000000000000000000000000000000000000000000000000000000000000", "9223372036854775807",
  "Cannot represent 0b1000000000000000000000000000000000000000000000000000000000000000 as a 64-bit signed integer, since the value is too large.")].zipIdx)
    (.script (10991 + c.2) (value c.1.1)) => c.1.2.1 saying c.1.2.2
asked Floats : (value "[.5, 1., 1.e5, 1e3, 1E+2, 1_0.5e-1, 1e1_0]") => "[0.5, 1.0, 100000.0, 1000.0, 100.0, 1.05, 10000000000.0]"
/-- The first two are the same number, by the rule of the nearest one and the even one of two. The last one is larger than zero. -/
asked FloatNearest : (value "[9007199254740993.0 == 9007199254740992.0, 5e-324 > 0]") => "[false, false]"
/-- Zeros in front take the place of digits. -/
asked FloatZeros : (value "[0.0000000000000000271 == 2e-17, 2.71e-17 == 2e-17]") => "[true, false]"
asked FloatOver : (value "[1e400, -1e400]") => "[inf, -inf]"
/-- An exponent of more than 32 bits, and one that is too large behind a zero. -/
asked FloatExponent : (value "[1e4294967296, 1e-4294967296, 0e400]") => "[1.0, 1.0, nan]"
asked Texts : (value "['a', \"b\", '''c''', \"\"\"d\"\"\", '']") => "[\"a\", \"b\", \"c\", \"d\", \"\"]"
asked TextLines : (value "['a\nb'.length(), '''a\nb'''.length(), \"a\r\nb\".length()]") => "[3, 3, 4]"
asked Prefixes : (value "[typeof(&\"a\"), typeof(^\"a\"), typeof(r\"a\"), &'''a''', ^'a/b', r'''\\n''']") => "[21, 22, 4, &\"a\", ^\"a/b\", \"\\\\n\"]"
asked PrefixesTwo : (c ∈ [("&r\"a\"", "2: Parse Error: Expected end of statement after return statement, found \"&\" instead."),
  ("r&\"a\"", "2: Parse Error: Expected end of statement after return statement, found \"Literal\" instead."),
  ("^r\"a\"", "2: Parse Error: Expected end of statement after return statement, found \"^\" instead.")].zipIdx) (.script (10240 + c.2) (value c.1.1))
    => "refused" saying c.1.2
asked PrefixTouches : (value "1 &\"a\"") => "refused" saying "2: Parse Error: Expected end of statement after return statement, found \"Literal\" instead."
/-- With a blank or a parenthesis between them it is an operator, also before a text. -/
asked PrefixApart : "func h(a): return [a & \"b\", a &(\"b\"), a ^ \"b\"]\nstatic func f(): return [6 & 3, 6 &(3), 6 ^ 3]\n" => "[2, 2, 5]"
asked PrefixUntyped : (c ∈ ["func h(a): return a &\"b\"\n", "func h(a): return a ^\"b\"\n"].zipIdx) (.script (10999 + c.2) c.1)
    => "refused" saying "1: Parse Error: Expected end of statement after return statement, found \"Literal\" instead."
/-- The characters that turn the direction of a text. -/
asked TextDirection : (c ∈ [("\u200e", "2: Parse Error: Invisible text direction control character present in the string, escape it (\"\\u200e\") to avoid confusion."), ("\u200f", "2: Parse Error: Invisible text direction control character present in the string, escape it (\"\\u200f\") to avoid confusion."), ("\u202a", "2: Parse Error: Invisible text direction control character present in the string, escape it (\"\\u202a\") to avoid confusion."), ("\u202b", "2: Parse Error: Invisible text direction control character present in the string, escape it (\"\\u202b\") to avoid confusion."), ("\u202c", "2: Parse Error: Invisible text direction control character present in the string, escape it (\"\\u202c\") to avoid confusion."), ("\u202d", "2: Parse Error: Invisible text direction control character present in the string, escape it (\"\\u202d\") to avoid confusion."), ("\u202e", "2: Parse Error: Invisible text direction control character present in the string, escape it (\"\\u202e\") to avoid confusion."), ("\u2066", "2: Parse Error: Invisible text direction control character present in the string, escape it (\"\\u2066\") to avoid confusion."), ("\u2067", "2: Parse Error: Invisible text direction control character present in the string, escape it (\"\\u2067\") to avoid confusion."), ("\u2068", "2: Parse Error: Invisible text direction control character present in the string, escape it (\"\\u2068\") to avoid confusion."), ("\u2069", "2: Parse Error: Invisible text direction control character present in the string, escape it (\"\\u2069\") to avoid confusion.")].zipIdx) (.script (11001 + c.2) (value ("\"a" ++ c.1.1 ++ "b\""))) => "refused" saying c.1.2
/-- In every form of a text. -/
asked TextDirectionForms : (c ∈ [("'a\u202eb'", "2: Parse Error: Invisible text direction control character present in the string, escape it (\"\\u202e\") to avoid confusion."), ("\"\"\"a\u202eb\"\"\"", "2: Parse Error: Invisible text direction control character present in the string, escape it (\"\\u202e\") to avoid confusion."), ("&'a\u202eb'", "2: Parse Error: Invisible text direction control character present in the string, escape it (\"\\u202e\") to avoid confusion."), ("^'a\u202eb'", "2: Parse Error: Invisible text direction control character present in the string, escape it (\"\\u202e\") to avoid confusion."), ("r'a\u202eb'", "2: Parse Error: Invisible text direction control character present in the string, use regular string literal instead of r-string.")].zipIdx) (.script (11012 + c.2) (value c.1.1)) => "refused" saying c.1.2
/-- Another character of this kind, and an escaped one. -/
asked TextDirectionOther : (value "[\"a\u061cb\".unicode_at(1), \"a\\u202Eb\".unicode_at(1)]") => "[1564, 8238]"

asked TwoPoints : (run ["match [1, 2]:", "\t[1, ..]: return 5"]) => "5"
/-- A number, and then `..` as a sign of its own. -/
asked NumberThenPoints : (c ∈ ["1..", "1.5..", "0xFF..", "1e3.."].zipIdx) (.script (11017 + c.2) (value c.1))
    => "refused" saying "2: Parse Error: Expected end of statement after return statement, found \"..\" instead."
asked NumberTouch : (n ∈ ["1.x", "1abc", "1if true else 2", "1.5x"].zipIdx) (.script (10250 + n.2) (value n.1))
    => "refused" saying "2: Parse Error: Invalid numeric notation."
/-- A mark, and a digit of another script. -/
asked NumberTouchOther : (c ∈ ["1\u0301", "1٣"].zipIdx) (.script (11021 + c.2) (value c.1)) => "refused" saying "2: Parse Error: Invalid numeric notation."
asked NumberPoint : (n ∈ [("1.5.y", "2: Parse Error: Cannot use a decimal point twice in a number."),
  ("0xFF.y", "2: Parse Error: Cannot use a decimal point in a hexadecimal number."),
  ("0b1.y", "2: Parse Error: Cannot use a decimal point in a binary number.")].zipIdx) (.script (10260 + n.2) (value n.1.1)) => "refused" saying n.1.2
/-- Behind an exponent the point asks for a member, as behind parentheses. -/
asked NumberExponentPoint : (c ∈ ["1e3.y", "(1e3).y"].zipIdx) (.script (11023 + c.2) (value c.1))
    => "refused" saying "2: Parse Error: Cannot find member \"y\" in base \"float\". | 2: Parse Error: Cannot find member \"y\" in base \"float\"."
asked Escapes : (value "['\\a\\b\\f\\n\\r\\t\\v\\\\\\\"\\''.length(), '\\u0041\\U000042', '\\n'.unicode_at(0)]") => "[10, \"AB\", 10]"
asked EscapesRefused : (t ∈ [("'\\q'", "2: Parse Error: Invalid escape in string."),
  ("'\\u12'", "2: Parse Error: Invalid hexadecimal digit in unicode escape sequence."), ("'\\x41'", "2: Parse Error: Invalid escape in string."),
  ("'\\0'", "2: Parse Error: Invalid escape in string.")].zipIdx) (.script (10270 + t.2) (value t.1.1)) => "refused" saying t.1.2
asked Halves : (value "['\\uD83D\\uDE00'.length(), '\\uD83D\\U00DE00'.length()]") => "[1, 1]"
asked HalfAlone : (t ∈ [("'\\uD800'", "2: Parse Error: Invalid UTF-16 sequence in string, unpaired lead surrogate"),
  ("'\\uDE00'", "2: Parse Error: Invalid UTF-16 sequence in string, unpaired trail surrogate."),
  ("'\\uD83Dx\\uDE00'", "2: Parse Error: Invalid UTF-16 sequence in string, unpaired trail surrogate.")].zipIdx) (.script (10280 + t.2) (value t.1.1))
    => "refused" saying t.1.2
/-- There is no character of this number, and Godot takes U+FFFD. -/
asked EscapeOver : (value "['\\U110000'.unicode_at(0), '\\U110000'.length()]") => "[65533, 1]"
/-- It does so for 0 as well. -/
asked EscapeZero : (value "['\\u0000'.unicode_at(0), '\\U000000'.unicode_at(0)]") => "[65533, 65533]"
asked SlashLf : (value "'a\\\nb'") => "ab"
asked SlashCrLf : "static func f():\n\treturn ['a\\\r\nb'.length(), 'a\\\r\nb'.unicode_at(1)]\n" => "[3, 10]"
/-- Before a CR alone the backslash stays, and the character behind the CR is lost. -/
asked SlashCr : "static func f():\n\treturn range(4).map(func(i): return 'a\\\rbc'.unicode_at(i))\n" => "[97, 92, 65533, 99]"
asked Raw : (value "[r\"a\\\"b\".length(), r\"a\\\\\".length(), r'\\n'.length()]") => "[4, 3, 2]"
asked RawEnd : (c ∈ ["r\"a\\\"", "r'a\\'", "r\"\"\"a\\\"\"\""].zipIdx) (.script (11025 + c.2) (value c.1)) => "refused" saying "2: Parse Error: Unterminated string."
asked Longest : (value "[2**3, 1<<2, 3>=3, true&&false, 5--3, 2*-3, 3>-1]") => "[8, 4, true, false, 8, -6, true]"
/-- With a blank within it is another sign. -/
asked SignsApart : (c ∈ [(run ["var a = 3", "a ** = 2"], "3: Parse Error: Expected expression after \"**\" operator."),
  (run ["var a = 3", "a << = 2"], "3: Parse Error: Expected expression after \"<<\" operator."),
  ("func g() - > int: return 1\n", "1: Parse Error: Expected end of statement after bodyless function declaration, found \"-\" instead.")].zipIdx)
    (.script (11028 + c.2) c.1.1) => "refused" saying c.1.2
asked SignsJoined : (value "[- -2, 2---3, 1++2, 2**-1, ~-2, !!true]") => "[2, -1, 3, 0, 1, true]"
asked Unknown : (c ∈ [("1 ` 2", "2: Parse Error: Expected end of statement after return statement, found \"`\" instead."),
  ("1 ? 2 : 3", "2: Parse Error: Unexpected \"?\" in source."), ("\"a", "2: Parse Error: Unterminated string."), ("'a", "2: Parse Error: Unterminated string."),
  ("'''a", "2: Parse Error: Unterminated string."), ("r\"\"\"a", "2: Parse Error: Unterminated string."),
  ("(1", "2: Parse Error: Expected closing \")\" after grouping expression."), ("[1", "2: Parse Error: Expected closing \"]\" after array elements."),
  ("{1: 2", "2: Parse Error: Expected closing \"}\" after dictionary elements."), ("1)", "2: Parse Error: Closing \")\" doesn't have an opening counterpart."),
  ("1]", "2: Parse Error: Closing \"]\" doesn't have an opening counterpart."), ("1}", "2: Parse Error: Closing \"}\" doesn't have an opening counterpart."),
  ("[1)", "2: Parse Error: Closing \")\" doesn't have an opening counterpart."),
  ("[1}", "2: Parse Error: Closing \"}\" doesn't have an opening counterpart.")].zipIdx) (.script (11031 + c.2) (value c.1.1)) => "refused" saying c.1.2

/-! ## Lists -/

asked Trailing : ("enum { A, B, }\nstatic func g(a, b,): return a\n" ++ value "[[1, 2,], {1: 2,}, max(1, 2,), g(3, 4,)]") => "[[1, 2], { 1: 2 }, 2, 3]"
asked TrailingRefused : (c ∈ [("(1,)", "2: Parse Error: Expected closing \")\" after grouping expression."),
  ("[1][0,]", "2: Parse Error: Expected \"]\" after subscription index."),
  ("[,]", "2: Parse Error: Expected expression as array element.")].zipIdx) (.script (10300 + c.2) (value c.1.1)) => "refused" saying c.1.2
asked TrailingType : (c ∈ ["var a: Array[int,]\n", "var a: Dictionary[int, String,]\n"].zipIdx) (.script (11045 + c.2) c.1)
    => "refused" saying "1: Parse Error: Expected type for collection after \",\"."
asked TrailingOutside : (run ["match 1:", "\t1, 2,: return 3"]) => "refused" saying "3: Parse Error: Expected expression for match pattern."
def accessors (block : String) : String := "var x:" ++ block ++ "\nfunc a(): return 1\nfunc b(v): pass\n"
asked AccessorForms : (c ∈ [" get = a, set = b", " set = b, get = a", "\n\tget = a,\n\tset = b", "\n\tget = a, set = b", "\n\tget(): return 1", "\n\tget:\n\t\treturn 1\n\tset(v): x = v"].zipIdx)
  (.script (10320 + c.2) (accessors c.1)) => "compiles"
/-- Behind the last one, or behind a body. -/
asked AccessorSemicolon : (c ∈ [" get = a;", " get = a, set = b;", "\n\tget = a;", "\n\tget = a,\n\tset = b;",
  "\n\tget: return 1;\n\tset(v): pass;"].zipIdx) (.script (11047 + c.2) (accessors c.1)) => "compiles"
/-- Between two that name a function there has to be a comma. -/
asked AccessorBetween : (c ∈ ["\n\tget = a\n\tset = b", "\n\tget = a;\n\tset = b",
  "\n\tget = a; set = b"].zipIdx) (.script (11052 + c.2) (accessors c.1)) => "refused" saying "2: Parse Error: Expected end of indented block for property."
/-- And none behind the last one. -/
asked AccessorCommaLast : (c ∈ [(" get = a,", "1: Parse Error: Inline setter/getter setting cannot span across multiple lines (use \"\\\\\"\" if needed)."),
  (" get = a, set = b,", "1: Parse Error: Expected end of statement after property declaration, found \",\" instead."),
  ("\n\tget = a,", "2: Parse Error: Expected end of statement after property declaration, found \"Dedent\" instead."),
  ("\n\tget = a,\n\tset = b,", "3: Parse Error: Expected end of statement after property declaration, found \",\" instead.")].zipIdx)
    (.script (11055 + c.2) (accessors c.1.1)) => "refused" saying c.1.2
asked AccessorMixed : (c ∈ [("\n\tget = a,\n\tset(v): pass", "3: Parse Error: Expected \"=\" after \"set\""),
  ("\n\tget: return 1\n\tset = b", "3: Parse Error: Expected \"(\" after \"set\".")].zipIdx) (.script (11059 + c.2) (accessors c.1.1)) => "refused" saying c.1.2
asked AccessorCommaBody : (accessors "\n\tget: return 1,\n\tset(v): pass")
    => "refused" saying "2: Parse Error: Expected end of statement after return statement, found \",\" instead."
asked AccessorsRead : "var x: get = a, set = b\nvar y:\n\tset(v): y = v\n\tget: return 7\nvar n = 0\nfunc a(): return 5\nfunc b(v): n = v\nstatic func f():\n\tvar o := new()\n\to.x = 3\n\treturn [o.x, o.n, o.y]\n" => "[5, 3, 7]"

/-! ## Heads of classes -/

asked HeadForms : (c ∈ ["extends Node\nclass_name LexicalA\n", "class_name LexicalB\nextends Node\n", "class_name LexicalC extends Node\n", "extends Node\n", "class_name LexicalD\n", ""].zipIdx)
  (.script (10330 + c.2) c.1) => "compiles"
asked HeadWrong : (c ∈ [("extends Node class_name LexicalE\n", "1: Parse Error: Expected end of statement after superclass, found \"class_name\" instead."),
  ("extends Node\nextends Node\n", "2: Parse Error: \"extends\" can only be used once."),
  ("class_name LexicalF\nclass_name LexicalG\n", "2: Parse Error: \"class_name\" can only be used once."),
  ("var a = 1\nextends Node\n", "2: Parse Error: Unexpected \"extends\" in class body."),
  ("class_name LexicalH \"x\"\n", "1: Parse Error: Expected end of statement after class_name statement, found \"Literal\" instead.")].zipIdx)
    (.script (10340 + c.2) c.1.1) => "refused" saying c.1.2
asked HeadNotes : "\"a\"\n@warning_ignore_start(\"unused_variable\")\nextends Node\n\"b\"\nclass_name LexicalI\n" => "compiles"
/-- With a `;` between them both orders are taken. -/
asked HeadOneLine : (c ∈ ["extends Node; class_name LexicalS\n", "class_name LexicalT; extends Node\n"].zipIdx) (.script (11061 + c.2) c.1) => "compiles"
/-- Between the two, a text can stand and this cannot. -/
asked HeadRegion : (c ∈ [("extends Node\n@warning_ignore_start(\"unused_variable\")\nclass_name LexicalU\n",
  "3: Parse Error: Unexpected \"class_name\" in class body."),
  ("class_name LexicalV\n@warning_ignore_start(\"unused_variable\")\nextends Node\n",
  "3: Parse Error: Unexpected \"extends\" in class body.")].zipIdx) (.script (11063 + c.2) c.1.1) => "refused" saying c.1.2
asked InnerHead : (c ∈ ["class A extends Node:\n\tpass\n", "class A:\n\textends Node\n",
  "class A:\n\textends Node; var a = 1\n"].zipIdx) (.script (10350 + c.2) c.1) => "compiles"
asked InnerHeadWrong : (c ∈ [("class A extends Node:\n\textends Node\n", "2: Parse Error: Cannot use \"extends\" more than once in the same class."),
  ("class A:\n\tvar a = 1\n\textends Node\n", "3: Parse Error: Unexpected \"extends\" in class body.")].zipIdx) (.script (10360 + c.2) c.1.1)
    => "refused" saying c.1.2
asked InnerHeadText : "class A:\n\t\"a\"\n\textends Node\n" => "refused" saying "3: Parse Error: Unexpected \"extends\" in class body."
asked InnerHeadNote : "class A:\n\t@warning_ignore(\"unused_variable\")\n\textends Node\n"
    => "refused" saying "3: Parse Error: Unexpected \"extends\" in class body."
asked InnerHeadRegion : "class A:\n\t@warning_ignore_start(\"unused_variable\")\n\textends Node\n"
    => "refused" saying "3: Parse Error: Unexpected \"extends\" in class body."
/-- A script of the class that `path` names in this file: `K` is 12 in `Inner`, 18 in the class within it, and not known in the file. -/
def based (path : String) : String :=
  "static func f():\n\tFileAccess.open(\"res://base.gd\", FileAccess.WRITE).store_string(\"class Inner:\\n\\tconst K = 12\\n\\tclass Deep:\\n\\t\\tconst K = 18\\n\")\n" ++
  "\tvar s := GDScript.new()\n\ts.source_code = 'extends \"res://base.gd\"" ++ path ++ "\\nfunc k(): return K\\n'\n\treturn s.new().k() if s.reload() == OK else 0\n"
asked BasePath : (c ∈ [(".Inner", "12", ""), (".Inner.Deep", "18", ""),
  ("", "0", "2: Parse Error: Identifier \"K\" not declared in the current scope.")].zipIdx) (.script (11065 + c.2) (based c.1.1)) => c.1.2.1 saying c.1.2.2
asked FileAnnotations : (c ∈ ["@tool\n@icon(\"res://a.png\")\n@static_unload\nextends Node\n", "@tool extends Node\n",
  "@tool()\nextends Node\n"].zipIdx) (.script (10370 + c.2) c.1) => "compiles"
asked FileAnnotationLate : (c ∈ [("extends Node\n@tool\nvar a = 1\n",
  "2: Parse Error: Annotation \"@tool\" must be at the top of the script, before \"extends\" and \"class_name\"."),
  ("extends Node\n@icon(\"res://a.png\")\nvar a = 1\n", "2: Parse Error: Annotation \"@icon\" must be at the top of the script, before \"extends\" and \"class_name\"."), ("extends Node\n@static_unload\nvar a = 1\n", "2: Parse Error: Annotation \"@static_unload\" must be at the top of the script, before \"extends\" and \"class_name\"."), ("class_name LexicalJ\n@tool\nextends Node\n", "2: Parse Error: Annotation \"@tool\" must be at the top of the script, before \"extends\" and \"class_name\".")].zipIdx) (.script (11068 + c.2) c.1.1) => "refused" saying c.1.2
/-- These two are also about members, and can stand behind the head for that. -/
asked MemberAnnotationLate : (c ∈ ["extends Node\n@abstract\nclass A:\n\tpass\n", "extends Node\n@warning_ignore(\"unused_variable\")\nvar a = 1\n",
  "class_name LexicalW\n@export var a = 1\n"].zipIdx) (.script (11072 + c.2) c.1) => "compiles"
asked AbstractFile : (c ∈ ["@abstract\nclass_name LexicalK\n", "@abstract extends Node\n"].zipIdx) (.script (10390 + c.2) c.1) => "compiles"
/-- Both belong to the method. -/
asked AbstractTwice : "@abstract @abstract func g()\n" => "refused" saying "1: Parse Error: \"@abstract\" annotation can only be used once per function. | 1: Parse Error: Class \""
/-- Whether `A` is abstract if these lines stand between `@abstract` and it. If it is not, the class of the file is. -/
asked AbstractInner : (c ∈ [("", "true"), ("# x\n", "true"), ("@warning_ignore(\"unused_variable\")\n", "true"),
  ("@warning_ignore_start(\"unused_variable\")\n", "true"), ("\"a\"\n", "true"), ("@export_group(\"a\")\n", "true"),
  ("\"a\"\n@warning_ignore_start(\"unused_variable\")\n@warning_ignore(\"unused_variable\")\n", "true"), ("@tool\n", "false"), ("@static_unload\n", "false"),
  ("\"a\"\n@tool\n", "false")].zipIdx) (.script (11075 + c.2) ("@abstract\n" ++ c.1.1 ++ "class A:\n\tpass\nstatic func f():\n\tvar a: GDScript = A\n\treturn a.is_abstract()\n")) => c.1.2
asked MemberAnnotationHead : (c ∈ [("@export\nextends Node\n", "2: Parse Error: Unexpected \"extends\" in class body."),
  ("@export\nclass_name LexicalL\n", "2: Parse Error: Unexpected \"class_name\" in class body.")].zipIdx) (.script (10400 + c.2) c.1.1) => "refused" saying c.1.2
asked WarningBeforeHead : "@warning_ignore(\"unused_variable\")\nextends Node\n" => "compiles"
asked WarningBeforeHeadOver : (c ∈ ["@tool\n", "\"a\"\n", "@abstract\n", "@warning_ignore(\"unused_parameter\")\n", "@warning_ignore_start(\"unused_parameter\")\n", "class_name LexicalN\n"].zipIdx)
  (.script (10810 + c.2) ("@warning_ignore(\"unused_variable\")\n" ++ c.1 ++ "extends Node\n")) => "compiles"
/-- A file with nothing else. -/
asked WarningAlone : (c ∈ ["@warning_ignore(\"empty_file\")\n# x\n", "@warning_ignore(\"unused_variable\")\n@warning_ignore_start(\"unused_variable\")\n",
  "@warning_ignore(\"unused_variable\")\n\"a\"\n"].zipIdx) (.script (11085 + c.2) c.1) => "compiles"
/-- But behind the head or a member something has to follow. -/
asked WarningLast : (c ∈ ["var a = 1\n@warning_ignore(\"unused_variable\")\n",
  "extends Node\n@warning_ignore(\"unused_variable\")\n"].zipIdx) (.script (11088 + c.2) c.1)
    => "refused" saying "2: Parse Error: Annotation \"@warning_ignore\" does not precede a valid target, so it will have no effect."
asked WarningInHead : "class_name LexicalO\n@warning_ignore(\"unused_variable\")\nextends Node\n"
    => "refused" saying "3: Parse Error: Unexpected \"extends\" in class body."
asked AnnotationLines : (c ∈ ["@export\nvar a: int = 1\n", "@export\n\n# x\n@warning_ignore(\"unused_variable\")\nvar a: int = 1\n", "@export @warning_ignore(\"unused_variable\") var a: int = 1\n"].zipIdx)
  (.script (10410 + c.2) c.1) => "compiles"
asked AnnotationSpace : "@ export var a: int = 1\n" => "refused" saying "1: Parse Error: Expected annotation identifier after \"@\"."
asked AnnotationIndented : "@export\n\tvar a: int = 1\n" => "refused" saying "2: Parse Error: Unexpected \"Indent\" in class body."
/-- With nothing behind it that it could be about. -/
asked AnnotationAlone : (c ∈ ["@export\n", "@export pass\n"].zipIdx) (.script (11090 + c.2) c.1)
    => "refused" saying "1: Parse Error: Annotation \"@export\" does not precede a valid target, so it will have no effect."
asked AnnotationNoArguments : (c ∈ [("@warning_ignore()\nvar a = 1\n",
  "1: Parse Error: Annotation \"@warning_ignore\" requires at least 1 arguments, but 0 were given."),
  ("@warning_ignore var a = 1\n", "1: Parse Error: Annotation \"@warning_ignore\" requires at least 1 arguments, but 0 were given."),
  ("@warning_ignore_start()\nvar a = 1\n", "1: Parse Error: Annotation \"@warning_ignore_start\" requires at least 1 arguments, but 0 were given."),
  ("@warning_ignore_restore()\nvar a = 1\n", "1: Parse Error: Annotation \"@warning_ignore_restore\" requires at least 1 arguments, but 0 were given."),
  ("@export_group()\nvar a = 1\n", "1: Parse Error: Annotation \"@export_group\" requires at least 1 arguments, but 0 were given."),
  ("@warning_ignore_start\nvar a = 1\n", "1: Parse Error: Annotation \"@warning_ignore_start\" requires at least 1 arguments, but 0 were given."),
  ("@warning_ignore_restore\nvar a = 1\n", "1: Parse Error: Annotation \"@warning_ignore_restore\" requires at least 1 arguments, but 0 were given."),
  ("@export_group\nvar a = 1\n", "1: Parse Error: Annotation \"@export_group\" requires at least 1 arguments, but 0 were given."),
  ("@export_category\nvar a = 1\n", "1: Parse Error: Annotation \"@export_category\" requires at least 1 arguments, but 0 were given."),
  ("@export_subgroup\nvar a = 1\n", "1: Parse Error: Annotation \"@export_subgroup\" requires at least 1 arguments, but 0 were given.")].zipIdx)
    (.script (11092 + c.2) c.1.1) => "refused" saying c.1.2
asked AnnotationArguments : "@export_range(0, 1,) var a = 1\n@export_enum(\"A\", \"B\") var b = 1\n" => "compiles"
asked RegionLine : (c ∈ [("@warning_ignore_start(\"unused_variable\") var a = 1\n", "1: Parse Error: Expected newline after a standalone annotation."),
  ("@warning_ignore_start(\"unused_variable\")\n@warning_ignore_restore(\"unused_variable\") var a = 1\n",
  "2: Parse Error: Expected newline after a standalone annotation."),
  ("@export_group(\"A\") var a = 1\n", "1: Parse Error: Expected newline after a standalone annotation."),
  ("@export_group(\"A\"); var a = 1\n", "1: Parse Error: Expected newline after a standalone annotation."),
  ("@export_category(\"A\") var a = 1\n", "1: Parse Error: Expected newline after a standalone annotation."),
  ("@export_subgroup(\"A\") var a = 1\n", "1: Parse Error: Expected newline after a standalone annotation.")].zipIdx) (.script (11102 + c.2) c.1.1)
    => "refused" saying c.1.2
/-- In lines of their own, behind another member in its line, and at the end of the file. -/
asked RegionForms : (c ∈ ["@warning_ignore_start(\"unused_variable\")\nvar a = 1\n@warning_ignore_restore(\"unused_variable\")\n@export_category(\"A\")\n@export_group(\"A\")\n@export_subgroup(\"A\")\nvar b = 1\n", "var a = 1; @export_group(\"A\")\nvar b = 1\n", "var a = 1\n@export_group(\"A\")\n"].zipIdx) (.script (11108 + c.2) c.1) => "compiles"
asked RegionBehindOther : (c ∈ ["@export\n@warning_ignore_start(\"unused_variable\")\nvar a: int\n",
  "@export @export_group(\"A\")\nvar a: int\n"].zipIdx) (.script (10440 + c.2) c.1) => "compiles"

/-- Whether the variable behind these lines has the flag that `@export` gives it. -/
def shows (before : String) : String :=
  before ++ "var a: int = 1\nstatic func f():\n\tfor p in new().get_property_list(): if p.name == \"a\": return p.usage & PROPERTY_USAGE_EDITOR != 0\n"
asked NoteReaches : (c ∈ ["@export\n", "@export\n@export_group(\"A\")\n", "@export\n@warning_ignore_start(\"unused_variable\")\n",
  "@export\n\n# x\n@warning_ignore(\"unused_variable\")\n"].zipIdx) (.script (11111 + c.2) (shows c.1)) => "true"
/-- Over a text and a `pass`. -/
asked NoteReachesOver : (c ∈ ["@export\n\"a\"\n", "@export \"a\"\n", "@export pass\n"].zipIdx) (.script (11115 + c.2) (shows c.1)) => "true"
asked NoteReachesNot : (c ∈ ["", "@export_group(\"A\")\n"].zipIdx) (.script (10850 + c.2) (shows c.1)) => "false"
asked NoteWithoutMember : (c ∈ [("@export\n@export_group(\"A\")\n",
  "2: Parse Error: Annotation \"@export\" does not precede a valid target, so it will have no effect."),
  ("@warning_ignore(\"unused_variable\")\n@warning_ignore_start(\"unused_parameter\")\n",
  "2: Parse Error: Annotation \"@warning_ignore\" does not precede a valid target, so it will have no effect.")].zipIdx)
    (.script (10855 + c.2) ("var b = 1\n" ++ c.1.1)) => "refused" saying c.1.2

/-! ## Members -/

asked Members : ("signal s\nsignal t(a: int)\nenum { A }\nenum E { B = 2, C }\nconst D = 1\nvar e = 1\nstatic var g: int = 1\nfunc h(): pass\nstatic func i() -> int: return 1\n" ++
  "class J:\n\tpass\n\"a text\"\npass\nvar k := 1\n@export_category(\"L\")\n") => "compiles"
asked TextLine : "var x; \"a\"\n" => "compiles"
asked TextLineWrong : (c ∈ ["\"a\"; var y = 1\n", "\"a\";\nvar y = 1\n"].zipIdx) (.script (10450 + c.2) c.1)
    => "refused" saying "1: Parse Error: Expected newline after comment string."
asked TextInClass : "class A:\n\t\"a\"\n" => "compiles"
asked StaticClass : "static class A:\n\tpass\n" => "refused" saying "1: Parse Error: Expected \"func\" or \"var\" after \"static\"."
asked EnumBrace : "enum E\n{ A }\nenum\n{ B }\nenum F\n\n# x\n{ C }\n" => "compiles"
asked EnumBraceDeep : "enum E\n\t{ A }\n" => "refused" saying "2: Parse Error: Expected end of file."
asked EnumEmpty : "enum E {}\n" => "compiles"
asked EnumNone : "enum E { None }\n" => "compiles"
asked EnumNumbers : "enum E { A, B = 5, C }\nstatic func f(): return [E.A, E.B, E.C]\n" => "[0, 5, 6]"

/-- At a member `get` and `set` begin the accessors, also where a class has the name. -/
asked GetMember : (c ∈ [("class get:\n\tpass\nvar x: get = null\n", "3: Parse Error: Expected getter function name after \"=\"."),
  ("class set:\n\tpass\nvar x: set = null\n", "3: Parse Error: Expected setter function name after \"=\".")].zipIdx) (.script (11118 + c.2) c.1.1)
    => "refused" saying c.1.2
/-- Without a `=` as well. -/
asked GetMemberAlone : (c ∈ ["class get:\n\tpass\nvar x: get\n",
  "class set:\n\tpass\nvar x: set\n"].zipIdx) (.script (11120 + c.2) c.1)
    => "refused" saying "3: Parse Error: Property with inline code must go to an indented block."
asked GetMemberAccessor : "class get:\n\tpass\nfunc h(): return null\nvar x: get = h\n" => "compiles"
/-- With another name it is a type. -/
asked GetMemberOther : "class got:\n\tpass\nvar x: got\nvar y: got = null\n" => "compiles"
/-- Where nothing can have accessors, they are types. -/
asked GetElsewhere : "class get:\n\tpass\nclass set:\n\tpass\nconst c: get = null\nfunc g(x: get = null, y: set = null): pass\nstatic func f():\n\tvar x: get = null\n\tvar y: set\n\treturn [x, y]\n" => "[<null>, <null>]"

asked BodyMissing : "func g()\nvar a = 1\n"
    => "refused" saying "1: Parse Error: A function must either have a \":\" followed by a body, or be marked as \"@abstract\"."
asked BodyAbstract : "@abstract class A:\n\t@abstract func g()\n\t@abstract func h(a: int) -> int\n" => "compiles"
asked BodyAbstractWrong : (c ∈ [("@abstract class A:\n\t@abstract func g(): pass\n", "2: Parse Error: An abstract function cannot have a body."),
  ("@abstract class A:\n\t@abstract static func g()\n", "2: Parse Error: \"@abstract\" annotation cannot be applied to static functions. | 2: Parse Error: A function must either have a \":\" followed by a body, or be marked as \"@abstract\".")].zipIdx) (.script (10460 + c.2) c.1.1) => "refused" saying c.1.2
/-- A body of a text alone. -/
asked BodyText : "static func g():\n\t'a'\nstatic func h(): 'a'\nstatic func f():\n\treturn [g(), h()]\n" => "[<null>, <null>]"
asked BodyRegion : "func g():\n\t@warning_ignore_start(\"unused_variable\")\nvar a = 1\n"
    => "refused" saying "1: Parse Error: A function must either have a \":\" followed by a body, or be marked as \"@abstract\"."
asked BodyRegionPass : "func g():\n\t@warning_ignore_start(\"unused_variable\")\n\tpass\nvar a = 1\n" => "compiles"
asked AbstractDefault : "@abstract class A:\n\t@abstract func g(a = 1)\n" => "compiles"
/-- What a call without the argument gets. -/
asked AbstractDefaultUsed : "@abstract class A:\n\t@abstract func g(a = 1)\n\tfunc h(): return g()\nclass B extends A:\n\tfunc g(a = 2): return a\nstatic func f(): return B.new().h()\n" => "2"

asked Inferred : "const B := 2\nvar d : = 4\nvar e: = 5\nfunc g(c := 3): return c\nstatic func f():\n\tvar a := 1\n\tvar n := new()\n\treturn [a, B, n.d, n.e, n.g()]\n" => "[1, 2, 4, 5, 3]"
/-- The variable has the type of its first value then. -/
asked InferredHolds : (c ∈ [["var a := 1", "a = 'x'"], ["var a : = 1",
  "a = 'x'"]].zipIdx) (.script (11122 + c.2) (run c.1))
    => "refused" saying "3: Parse Error: Cannot assign a value of type \"String\" as \"int\". | 3: Parse Error: Value of type \"String\" cannot be assigned to a variable of type \"int\"."
/-- And with `=` alone it has none. -/
asked InferredNot : (run ["var a = 1", "a = 'x'", "return a"]) => "x"
asked InferredTyped : (c ∈ [("var a: int := 1\n", "1: Parse Error: Expected \"get\" or \"set\" for property declaration."),
  ("const A: int := 1\n", "1: Parse Error: Expected initializer after constant name."),
  ("func g(a: int := 1): pass\n", "1: Parse Error: Expected closing \")\" after function parameters.")].zipIdx) (.script (10470 + c.2) c.1.1)
    => "refused" saying c.1.2
asked ConstEmpty : "const A\n" => "refused" saying "1: Parse Error: Expected initializer after constant name."
asked ParamsOrder : "func g(a, b: int, c = 1, d := 2, ...e): pass\nfunc h(...a: Array): pass\n" => "compiles"
asked ParamsWrong : (c ∈ [("a = 1, b", "1: Parse Error: Cannot have mandatory parameters after optional parameters."),
  ("...a, b", "1: Parse Error: Cannot have parameters after the rest parameter."), ("...a = []", "1: Parse Error: The rest parameter cannot have a default value."),
  ("a b", "1: Parse Error: Expected closing \")\" after function parameters.")].zipIdx) (.script (10480 + c.2) ("func g(" ++ c.1.1 ++ "): pass\n"))
    => "refused" saying c.1.2
asked RestTyped : (c ∈ ["func g(...a: Array[int]): pass\n", "var a = func(...b: Array[int]): pass\n"].zipIdx) (.script (11124 + c.2) c.1)
    => "refused" saying "1: Parse Error: Typed arrays are currently not supported for the rest parameter."
/-- It takes a value of any type. -/
asked ParamColonAlone : "static func g(a :, b : ): return [a, b]\nstatic func f(): return [g(1, 'x'), g(null, 2.5)]\n" => "[[1, \"x\"], [<null>, 2.5]]"
asked ParenBelow : "func g # x\n(a): return a\n" => "compiles"
asked ParenDeep : "func g\n\t(a): return a\n" => "refused" saying "2: Parse Error: Expected end of file."
asked SignalForms : "signal a\nsignal b()\nsignal c(d: int, e: String,)\n" => "compiles"
asked SignalUntyped : "signal a(b, c)\n" => "compiles"
asked SignalDefault : (c ∈ ["signal a(b = 1)\n", "signal a(b: int = 1)\n"].zipIdx) (.script (11126 + c.2) c.1)
    => "refused" saying "1: Parse Error: Signal parameters cannot have a default value."
asked TypeForms : "class A:\n\tclass B:\n\t\tpass\nvar a: A.B\nvar b: Array[int]\nvar c: Dictionary[int, String]\nfunc g() -> void: pass\n" => "compiles"
asked TypeInner : "class A:\n\tclass B:\n\t\tpass\nvar a: Array[A.B]\nvar b: Dictionary[A, A.B]\n" => "compiles"
asked TypeNested : (c ∈ ["var a: Array[Array[int]]\n", "var a: Dictionary[int, Array[int]]\n"].zipIdx) (.script (11128 + c.2) c.1)
    => "refused" saying "1: Parse Error: Nested typed collections are not supported."
/-- Forms of types that Godot has not. -/
asked TypeFunction : (c ∈ [("var a: func(int) -> int\n", "1: Parse Error: Expected end of statement after variable declaration, found \"func\" instead."),
  ("var a: Array[func(int)]\n", "1: Parse Error: Expected type for collection after \"[\"."),
  ("var a: (int)\n", "1: Parse Error: Expected end of statement after variable declaration, found \"(\" instead."),
  ("var a: int?\n", "1: Parse Error: Expected end of statement after variable declaration, found \"?\" instead.")].zipIdx) (.script (11130 + c.2) c.1.1)
    => "refused" saying c.1.2

/-! ## Statements -/

asked Statements : (run ["var a = 1", "const B = 2", "a += B", "assert(a == 3)", "assert(true, 'x',)", "pass", "'a text'", "1 + 2", "for i: int in 3:", "\tif i == 1: continue", "\tif i == 2: break",
  "\ta += 1", "while true: break", "return a"]) => "4"
asked StatementsWrong : (c ∈ [(["var a = 1", "a = a = 2"], "3: Parse Error: Assignment is not allowed inside an expression."),
  (["var a = 1", "return (a = 2)"], "3: Parse Error: Assignment is not allowed inside an expression."),
  (["assert true"], "2: Parse Error: Expected \"(\" after \"assert\"."), (["assert()"], "2: Parse Error: Expected expression to assert."),
  (["assert(true, 'x', 1)"], "2: Parse Error: Expected \")\" after assert expression."),
  (["for i, j in 3: pass"], "2: Parse Error: Expected \"in\" or \":\" after \"for\" variable name."),
  (["for i in 3: pass", "else: pass"], "3: Parse Error: Expected statement, found \"else\" instead."),
  (["while false: pass", "else: pass"], "3: Parse Error: Expected statement, found \"else\" instead."),
  (["if false: pass", "else: pass", "elif true: pass"], "4: Parse Error: Expected statement, found \"elif\" instead."),
  (["var a = 1, b = 2"], "2: Parse Error: Expected end of statement after variable declaration, found \",\" instead."),
  (["static var a = 1"], "2: Parse Error: Expected statement, found \"static\" instead."),
  (["var a = 1", "a++"], "3: Parse Error: Expected expression after \"+\" operator.")].zipIdx) (.script (10500 + c.2) (run c.1.1)) => "refused" saying c.1.2
asked ReturnBare : (run ["return", "1"]) => "<null>"
asked Breakpoint : "func g():\n\tbreakpoint\n\tif true: breakpoint; pass\n" => "compiles"
asked BreakpointValue : "func g():\n\t(breakpoint)\n" => "refused" saying "2: Parse Error: Expected grouping expression."
asked AssignmentGrouped : (run ["var a = 1", "(a) = 2", "return a"]) => "2"
asked Assignments : (run ["var a = 7", "a **= 2", "a <<= 1", "a >>= 1", "a &= 63", "a |= 64", "a ^= 1", "a %= 100", "a -= 1", "a *= 2", "a /= 2", "a += 1",
  "return a"]) => "12"
asked StatementAnnotation : (run ["@warning_ignore(\"unused_variable\")", "var a = 1", "@warning_ignore(\"unused_variable\") var b = 2", "return a + b"]) => "3"
asked StatementAnnotationWrong : (run ["@export var a = 1", "return a"]) => "refused" saying "2: Parse Error: Annotation \"@export\" is not allowed in this level."

/-- A statement with a warning that is an error, as projects have it by themselves. -/
asked NoteNeeded : (c ∈ [(["var v: Variant = 1", "var k := v", "return k"],
  "3: Parse Error: The variable type is being inferred from a Variant value, so it will be typed as Variant. (Warning treated as error.)"),
  (["var v: Variant = 1", "@warning_ignore_start(\"unused_variable\")", "var k := v", "return k"],
  "4: Parse Error: The variable type is being inferred from a Variant value, so it will be typed as Variant. (Warning treated as error.)")].zipIdx)
    (.script (11134 + c.2) (run c.1.1)) => "refused" saying c.1.2
/-- `@warning_ignore` takes it away, also with lines for warnings between them. -/
asked NoteReachesStatement : (c ∈ [["var v: Variant = 1", "@warning_ignore(\"inference_on_variant\")", "var k := v", "return k"],
  ["var v: Variant = 1", "@warning_ignore(\"inference_on_variant\")", "@warning_ignore_start(\"unused_variable\")", "@warning_ignore_restore(\"unused_variable\")",
  "var k := v", "return k"], ["var v: Variant = 1", "@warning_ignore(\"inference_on_variant\") var k := v",
  "return k"]].zipIdx) (.script (11136 + c.2) (run c.1)) => "1"
/-- And only for the first statement behind it. -/
asked NoteReachesNext : (c ∈ [(["var v: Variant = 1", "@warning_ignore(\"inference_on_variant\")", "pass", "var k := v", "return k"],
  "5: Parse Error: The variable type is being inferred from a Variant value, so it will be typed as Variant. (Warning treated as error.)"),
  (["var v: Variant = 1", "if true:", "\t@warning_ignore(\"inference_on_variant\")", "\tpass", "var k := v", "return k"],
  "6: Parse Error: The variable type is being inferred from a Variant value, so it will be typed as Variant. (Warning treated as error.)")].zipIdx)
    (.script (11139 + c.2) (run c.1.1)) => "refused" saying c.1.2
/-- With nothing behind it in its block or in its line, it is about the next statement outside. -/
asked NoteReachesOut : (c ∈ [["var v: Variant = 1", "if true:", "\tpass", "\t@warning_ignore(\"inference_on_variant\")", "var k := v", "return k"],
  ["var v: Variant = 1", "if false: @warning_ignore(\"inference_on_variant\")", "var k := v", "return k"]].zipIdx) (.script (11141 + c.2) (run c.1)) => "1"
/-- Above a line with a body in it, it is about the whole line. -/
asked NoteAboveLine : (c ∈ [run ["var v: Variant = 1", "@warning_ignore(\"inference_on_variant\")", "if true: var k := v", "return 1"],
  run ["var v: Variant = 1", "@warning_ignore(\"inference_on_variant\")", "for i in 1: var k := v", "return 1"],
  run ["var v: Variant = 1", "@warning_ignore(\"inference_on_variant\")", "while v != 1: var k := v", "return 1"],
  run ["var v: Variant = 1", "match v:", "\t@warning_ignore(\"inference_on_variant\")", "\t_: var k := v", "return 1"],
  run ["var v: Variant = 1", "@warning_ignore(\"inference_on_variant\")", "var g = func(): var k := v", "return 1"],
  "@warning_ignore(\"inference_on_variant\")\nstatic func g(v: Variant): var k := v\nstatic func f():\n\treturn 1\n",
  "@warning_ignore(\"inference_on_variant\")\nclass A: func g(v: Variant): var k := v\nstatic func f():\n\treturn 1\n"].zipIdx) (.script (11143 + c.2) c.1) => "1"
/-- And not about a block below it. -/
asked NoteAboveBlock : (c ∈ [(run ["var v: Variant = 1", "@warning_ignore(\"inference_on_variant\")", "if true:", "\tvar k := v", "return 1"],
  "5: Parse Error: The variable type is being inferred from a Variant value, so it will be typed as Variant. (Warning treated as error.)"),
  (run ["var v: Variant = 1", "@warning_ignore(\"inference_on_variant\")", "match v:", "\t_: var k := v", "return 1"],
  "5: Parse Error: The variable type is being inferred from a Variant value, so it will be typed as Variant. (Warning treated as error.)"),
  (run ["var v: Variant = 1", "match v:", "\t@warning_ignore(\"inference_on_variant\")", "\t_:", "\t\tvar k := v", "return 1"],
  "6: Parse Error: The variable type is being inferred from a Variant value, so it will be typed as Variant. (Warning treated as error.)"),
  ("@warning_ignore(\"inference_on_variant\")\nfunc g(v: Variant):\n\tvar k := v\n",
  "3: Parse Error: The variable type is being inferred from a Variant value, so it will be typed as Variant. (Warning treated as error.)"),
  ("@warning_ignore(\"inference_on_variant\")\nclass A:\n\tfunc g(v: Variant): var k := v\n",
  "3: Parse Error: The variable type is being inferred from a Variant value, so it will be typed as Variant. (Warning treated as error.)"),
  ("var v: Variant = 1\n@warning_ignore(\"inference_on_variant\")\nvar x:\n\tget: var k := v; return k\n",
  "4: Parse Error: The variable type is being inferred from a Variant value, so it will be typed as Variant. (Warning treated as error.)")].zipIdx)
    (.script (11150 + c.2) c.1.1) => "refused" saying c.1.2
/-- Nor about the next line of the `if`. -/
asked NoteAboveElse : (c ∈ [["var v: Variant = 1", "@warning_ignore(\"inference_on_variant\")", "if false: pass", "elif true: var k := v", "return 1"],
  ["var v: Variant = 1", "@warning_ignore(\"inference_on_variant\")", "if false: pass", "else: var k := v",
  "return 1"]].zipIdx) (.script (11156 + c.2) (run c.1))
    => "refused" saying "5: Parse Error: The variable type is being inferred from a Variant value, so it will be typed as Variant. (Warning treated as error.)"
/-- But of any other statement, and of the value of a variable, a lambda is a part with its block. -/
asked NoteAboveLambda : (c ∈ [run ["var v: Variant = 1", "@warning_ignore(\"inference_on_variant\")", "var g = func():", "\tvar k := v", "return 1"],
  run ["var v: Variant = 1", "@warning_ignore(\"inference_on_variant\")", "print_verbose(func():", "\tvar k := v", ")", "return 1"],
  "static var v: Variant = 1\n@warning_ignore(\"inference_on_variant\")\nvar x = func():\n\tvar k := v\nstatic func f():\n\treturn 1\n"].zipIdx)
    (.script (11158 + c.2) c.1) => "1"
/-- A region goes to its end, and without one to the end of the file. -/
asked NoteRegion : (c ∈ ["@warning_ignore_start(\"inference_on_variant\")\nfunc g(v: Variant):\n\tvar k := v\n@warning_ignore_restore(\"inference_on_variant\")\n",
  "@warning_ignore_start(\"inference_on_variant\")\nfunc g(v: Variant):\n\tvar k := v\n"].zipIdx) (.script (11161 + c.2) c.1) => "compiles"
asked NoteRegionOver : "@warning_ignore_start(\"inference_on_variant\")\nvar x = 1\n@warning_ignore_restore(\"inference_on_variant\")\nfunc g(v: Variant):\n\tvar k := v\n" => "refused" saying "5: Parse Error: The variable type is being inferred from a Variant value, so it will be typed as Variant. (Warning treated as error.)"
/-- Begun twice, or ended without a begin. -/
asked NoteRegionTwice : (c ∈ [("@warning_ignore_start(\"inference_on_variant\")\n@warning_ignore_start(\"inference_on_variant\")\nvar x = 1\n",
  "2: Parse Error: Warning \"INFERENCE_ON_VARIANT\" is already being ignored by \"@warning_ignore_start\" at line 1."),
  ("@warning_ignore_restore(\"inference_on_variant\")\nvar x = 1\n",
  "1: Parse Error: Warning \"INFERENCE_ON_VARIANT\" is not being ignored by \"@warning_ignore_start\".")].zipIdx) (.script (11163 + c.2) c.1.1)
    => "refused" saying c.1.2
/-- Nothing is said where there is no warning. -/
asked NoteUnused : "@warning_ignore(\"unused_variable\")\nvar x = 1\n" => "compiles"
/-- An error stays one. -/
asked NoteOfError : (run ["@warning_ignore(\"inference_on_variant\")", "var k: int = \"a\"",
  "return k"]) => "refused" saying "3: Parse Error: Cannot assign a value of type \"String\" as \"int\". | 3: Parse Error: Cannot assign a value of type String to variable \"k\" with specified type int."
/-- Before the end of the function. -/
asked NoteAtEnd : (c ∈ [(["pass", "@warning_ignore(\"unused_variable\")"],
  "3: Parse Error: Annotation \"@warning_ignore\" does not precede a valid target, so it will have no effect."),
  (["if true:", "\tpass", "\t@warning_ignore(\"unused_variable\")"],
  "4: Parse Error: Annotation \"@warning_ignore\" does not precede a valid target, so it will have no effect.")].zipIdx) (.script (11165 + c.2) (run c.1.1))
    => "refused" saying c.1.2
/-- Behind the `:` in the same line the annotation is the whole body, and the statement behind it always runs, once. In a line of its own the statement stands in the block. -/
asked NoteInLine : (c ∈ [(["if false: @warning_ignore(\"unused_variable\") return 1", "return 2"], "1"),
  (["if true: pass", "elif true: @warning_ignore(\"unused_variable\") return 1", "return 2"], "1"),
  (["if true: pass", "else: @warning_ignore(\"unused_variable\") return 1", "return 2"], "1"),
  (["while false: @warning_ignore(\"unused_variable\") return 1", "return 2"], "1"),
  (["var n = 0", "for i in 3: @warning_ignore(\"unused_variable\") n += 1", "return n"], "1"),
  (["var n = 0", "for i in 3:", "\t@warning_ignore(\"unused_variable\") n += 1", "return n"], "3")].zipIdx) (.script (11167 + c.2) (run c.1.1)) => c.1.2
/-- In a function, a lambda and an accessor it leaves no body. -/
asked NoteInLineOther : (c ∈ [("func g(): @warning_ignore(\"unused_variable\") pass\n",
  "1: Parse Error: Annotation \"@warning_ignore\" does not precede a valid target, so it will have no effect."),
  ("var a = func(): @warning_ignore(\"unused_variable\") pass\n",
  "1: Parse Error: Annotation \"@warning_ignore\" does not precede a valid target, so it will have no effect."),
  ("var a:\n\tget: @warning_ignore(\"unused_variable\") return 1\n",
  "2: Parse Error: Expected end of indented block for property.")].zipIdx) (.script (11173 + c.2) c.1.1) => "refused" saying c.1.2
/-- And in a branch of `match` the statement cannot follow either. -/
asked NoteInLineBranch : (c ∈ [(["match 1:", "\t1: @warning_ignore(\"unused_variable\") return 1", "\t_: return 3", "return 2"], "refused",
  "3: Parse Error: Expected expression for match pattern."), (["match 1:", "\t2: @warning_ignore(\"unused_variable\")", "\t_: return 3", "return 2"], "3",
  "")].zipIdx) (.script (11176 + c.2) (run c.1.1)) => c.1.2.1 saying c.1.2.2
/-- Also with a name, as a function within another one is written elsewhere. -/
asked LambdaAlone : (c ∈ [["func(): pass"], ["(func(): pass)"], ["func g(): pass"], ["func():", "\tpass"], ["if true: func(): pass"],
  ["var g = func(): func(): pass"]].zipIdx) (.script (11178 + c.2) (run c.1))
    => "refused" saying "2: Parse Error: Standalone lambdas cannot be accessed. Consider assigning it to a variable."
/-- As a part of a statement it is a value. -/
asked LambdaWithin : (run ["(func(): pass).call()", "[func(): pass]", "return 1"]) => "1"

/-! ## Values -/

asked Atoms : ("extends Node\nvar x = 1\nfunc g(): return [1, x, self, (x), $A, [x], {}, func(): pass]\n") => "compiles"
asked SuperForms : "class A:\n\tfunc m(a): return a\nclass B extends A:\n\tfunc m(a): return super(a) + super.m(a)\nstatic func f(): return B.new().m(2)\n" => "4"
asked SuperWrong : (c ∈ [("super", "4: Parse Error: Expected \".\" or \"(\" after \"super\"."), ("super.m", "4: Parse Error: Expected \"(\" after function name."),
  ("(super.m)(a)", "4: Parse Error: Expected \"(\" after function name."),
  ("(super)(a)", "4: Parse Error: Expected \".\" or \"(\" after \"super\".")].zipIdx)
    (.script (10530 + c.2) ("class A:\n\tfunc m(a): return a\nclass B extends A:\n\tfunc m(a): return " ++ c.1.1 ++ "\n")) => "refused" saying c.1.2
asked Dictionaries : (value "[{'a': 1, 2: 3}, {b = 1, 'c' = 2, r\"d\" = 3}, {}]") => "[{ \"a\": 1, 2: 3 }, { &\"b\": 1, &\"c\": 2, &\"d\": 3 }, {  }]"
asked DictionariesWrong : (c ∈ [("{a = 1, 'b': 2}", "2: Parse Error: Expected \"=\" after dictionary key. Mixing dictionary styles is not allowed."),
  ("{'b': 2, a = 1}", "2: Parse Error: Expected \":\" after dictionary key. Mixing dictionary styles is not allowed."),
  ("{if = 1}", "2: Parse Error: Expected expression as dictionary key."),
  ("{&\"a\" = 1}", "2: Parse Error: Expected identifier or string as Lua-style dictionary key (e.g \"{ key = value }\")."),
  ("{1 = 1}", "2: Parse Error: Expected identifier or string as Lua-style dictionary key (e.g \"{ key = value }\").")].zipIdx) (.script (10540 + c.2) (value c.1.1))
    => "refused" saying c.1.2
/-- Parentheses around the key change nothing. A name there is the key and not what it stands for. -/
asked DictionaryParen : (c ∈ [(value "[{('a') = 1}, {(a) = 1}]", "[{ &\"a\": 1 }, { &\"a\": 1 }]"),
  ("const a = 'b'\nstatic func f():\n\treturn [{a = 1}, {(a) = 1}, {a: 1}]\n",
  "[{ &\"a\": 1 }, { &\"a\": 1 }, { \"b\": 1 }]")].zipIdx) (.script (11184 + c.2) c.1.1) => c.1.2
asked DictionaryKeys : (value "[{a = 1} == {'a' = 1}, typeof({a = 1}.keys()[0]), typeof({'a' = 1}.keys()[0]), typeof({'a': 1}.keys()[0])]") => "[true, 21, 21, 4]"
/-- Two constant keys that are one, and how the error names them. -/
asked KeyTwice : (c ∈ [("{1: 1, 1: 2}", "1"), ("{1 + 0: 1, 1: 2}", "1"), ("{abs(-1): 1, 1: 2}", "1"), ("{a = 1, a = 2}", "a"), ("{'a': 1, &'a': 2}", "a"),
  ("{'a' + 'b': 1, 'ab': 2}", "ab"), ("{0.0: 1, -0.0: 2}", "0.0"), ("{NAN: 1, NAN: 2}", "nan"), ("{null: 1, null: 2}", "<null>"),
  ("{Vector2(1, 0): 1, Vector2(1, 0): 2}", "(1.0, 0.0)"), ("{Node.PROCESS_MODE_INHERIT: 1, 0: 2}", "0")].zipIdx) (.script (20330 + c.2) (value c.1.1))
    => "refused" saying ("2: Parse Error: Key \"" ++ c.1.2 ++ "\" was already used in this dictionary (at line 2).")
asked KeyTwiceNamed : ("const C = [1]\nstatic func f():\n\treturn {C: 1, C: 2}\n") => "refused" saying "3: Parse Error: Key \"[1]\" was already used in this dictionary (at line 3)."
asked KeyTwiceList : (value "{[1]: 1, [1]: 2}") => "{ [1]: 2 }"
asked KeyTwiceVariable : (run ["var k := 1", "return {k: 1, 1: 2}"]) => "{ 1: 2 }"
/-- The keys meet in the type of the key, and the first item is gone. -/
asked KeyTwiceRounded : (run ["var d: Dictionary[float, String] = {1: 'a', 1.0: 'b'}", "return d"]) => "{ 1.0: \"b\" }"
asked KeysApart : (value "[{1: 1, 1.0: 2}, {'a': 1, ^'a': 2}, {Vector2(1, 0): 1, Vector2i(1, 0): 2}, {true: 1, 1: 2}]")
  => "[{ 1: 1, 1.0: 2 }, { \"a\": 1, ^\"a\": 2 }, { (1.0, 0.0): 1, (1, 0): 2 }, { true: 1, 1: 2 }]"
asked Paths : ("extends Node\nfunc g(a, b): return [$A, $A/B, $A / B, $\"A\"/B, $%A, %A, %A/B, $A/%B, $/root/A, $ A, %\"A\", $\"../A\", $A.name, $A/B.name, a % b, a %b, $when]\n") => "compiles"
/-- Which node `path` finds in a scene of the script, a child `A` and its child `B`. -/
def found (path : String) : String :=
  "extends Node\nfunc g(): return " ++ path ++ "\nstatic func f():\n\tvar r := new()\n\tvar a := Node.new()\n\tvar b := Node.new()\n\ta.name = 'A'\n\tb.name = 'B'\n\tr.add_child(a)\n\ta.add_child(b)\n" ++
  "\tfor n in [a, b]:\n\t\tn.owner = r\n\t\tn.unique_name_in_owner = true\n\tvar found = r.g()\n\tvar out = {r: 'r', a: 'A', b: 'B'}.get(found, 'none') if found is Node else str(found)\n\tr.free()\n\treturn out\n"
asked PathNodes : (c ∈ ["$A/B", "$A / B", "$\"A\"/B", "$A/\"B\"", "$\"A/B\"", "%B", "$%B", "%A/B", "$%A/B",
  "$A/%B"].zipIdx) (.script (11186 + c.2) (found c.1)) => "B"
asked PathNodesOther : (c ∈ [("$A", "A"), ("%A", "A"), ("%\"A\"", "A"), ("$A.name", "A"), ("$A/B.name", "B"),
  ("$\"A/..\"", "r")].zipIdx) (.script (11196 + c.2) (found c.1.1)) => c.1.2
/-- Behind a value or a parenthesis these signs are operators. -/
asked PathOperator : (c ∈ [("($A.get_child_count()) / 2", "0"), ("7 %4", "3"), ("[$A, 7 % 4][1]", "3")].zipIdx) (.script (11202 + c.2) (found c.1.1)) => c.1.2
asked PathsWrong : (c ∈ [("$2", "2: Parse Error: Expected node path as string or identifier after \"$\"."),
  ("$A/", "2: Parse Error: Unexpected \"Newline\" in node path."), ("$../A", "2: Parse Error: Expected node path as string or identifier after \"$\"."),
  ("$&\"A\"", "2: Parse Error: Expected node path as string or identifier after \"$\"."),
  ("$A //B", "2: Parse Error: \"/\" is only valid at the beginning of the path or after a node name."),
  ("$A/2", "2: Parse Error: Expected node path as string or identifier after \"/\"."),
  ("$A % 2", "2: Parse Error: \"%\" is only valid in the beginning of a node name (either after \"$\" or after \"/\")")].zipIdx)
    (.script (10550 + c.2) ("extends Node\nfunc g(): return " ++ c.1.1 ++ "\n")) => "refused" saying c.1.2
asked Calls : ("static func h(a = 1): return a\n" ++ value "[h(2), (h)(3), ((h))(4), 'ab'.length(), ('ab'.length)(), [5][0]]") => "[2, 3, 4, 2, 2, 5]"
asked CallsWrong : (c ∈ ["h()()", "[h][0]()", "'a'()", "(1)(2)", "(func(): return 1)()",
  "x[y]()"].zipIdx) (.script (10560 + c.2) ("static func h(): return h\nstatic func g(x, y): return " ++ c.1 ++ "\n"))
    => "refused" saying "2: Parse Error: Cannot call on an expression. Use \".call()\" if it's a Callable."
/-- A function that is a value is called with `.call()`. -/
asked CallsOfValues : "static func h(): return h2\nstatic func h2(): return 7\nstatic func f():\n\treturn [h().call(), [h2][0].call(), (func(): return 7).call()]\n"
    => "[7, 7, 7]"
/-- Parentheses around a class, and around a call as a statement, also of a function that gives nothing. -/
asked CallsGrouped : "class A:\n\tpass\nstatic func f():\n\t(str(1))\n\t(print_verbose(1))\n\treturn (A).new() is A\n" => "true"
asked CallNamed : (c ∈ [(value "max(1, b = 2)", "2: Parse Error: Assignment is not allowed inside an expression."),
  ("static func g(a): return a\nstatic func f():\n\treturn g(a = 2)\n", "3: Parse Error: Assignment is not allowed inside an expression."),
  ("static func g(a): return a\nstatic func f():\n\treturn g(b = 2)\n",
  "3: Parse Error: Assignment is not allowed inside an expression.")].zipIdx) (.script (11205 + c.2) c.1.1) => "refused" saying c.1.2

/-! ## Patterns -/

def matching (subject pattern : String) : String := "const q = 1\nstatic func f():\n\tmatch " ++ subject ++ ":\n\t\t" ++ pattern ++ ": return 1\n\treturn 0\n"
asked PatternsOfOne : (c ∈ ["_", "var x", "1", "q", "(1)", "(q)", "1, 2", "1 if true else 2", "3 - 2", "1 when true",
  "var x when x == 1"].zipIdx) (.script (11208 + c.2) (matching "1" c.1)) => "1"
asked PatternsOfOneNot : (c ∈ ["2", "2, 3", "1 when false", "var x when x == 2", "[1]", "{1: _}"].zipIdx) (.script (11219 + c.2) (matching "1" c.1)) => "0"
asked PatternsOfList : (c ∈ ["[1, 2]", "[1, ..]", "[..]", "[1, ..,]", "[1, 2,]", "[var x, _]", "[_, 2]",
  "var x"].zipIdx) (.script (11225 + c.2) (matching "[1, 2]" c.1)) => "1"
asked PatternsOfListNot : (c ∈ ["[1]", "[2, ..]", "[1, 2, 3]", "[_]", "[1, 2, _, ..]"].zipIdx) (.script (11233 + c.2) (matching "[1, 2]" c.1)) => "0"
asked PatternsOfDictionary : (c ∈ ["{'a': 1}", "{'a'}", "{'a': var x}", "{..}", "{'a': _, }"].zipIdx) (.script (11238 + c.2) (matching "{'a': 1}" c.1)) => "1"
asked PatternsOfDictionaryNot : (c ∈ ["{'a': 2}", "{'b'}", "{'b', ..}", "{}", "{'a', 'b'}"].zipIdx) (.script (11243 + c.2) (matching "{'a': 1}" c.1)) => "0"
asked PatternsNested : (c ∈ ["[{'k': [var x, ..]}]", "[{'k': [1, 2]}]", "[{'k', ..}]"].zipIdx) (.script (11248 + c.2) (matching "[{'k': [1, 2]}]" c.1)) => "1"
asked PatternsWrong : (c ∈ [("_.x", "4: Parse Error: Expected \":\" or \"when\" after \"match\" patterns."),
  ("[1].x", "4: Parse Error: Expected \":\" or \"when\" after \"match\" patterns."),
  ("[1] + [2]", "4: Parse Error: Expected \":\" or \"when\" after \"match\" patterns."),
  ("[1][0]", "4: Parse Error: Expected \":\" or \"when\" after \"match\" patterns."),
  ("{'a': 1}.x", "4: Parse Error: Expected \":\" or \"when\" after \"match\" patterns."),
  ("..", "4: Parse Error: Rest pattern can only be used inside array and dictionary patterns."),
  ("var x: int", "4: Parse Error: Expected end of statement after expression, found \":\" instead."),
  ("var if", "4: Parse Error: Expected bind name after \"var\"."), ("[.., 1]", "4: Parse Error: The \"..\" pattern must be the last element in the pattern array."),
  ("[.., ..]", "4: Parse Error: The \"..\" pattern must be the last element in the pattern array."),
  ("{.., 'a': 1}", "4: Parse Error: The \"..\" pattern must be the last element in the pattern dictionary."),
  ("{.., 'a', ..}", "4: Parse Error: The \"..\" pattern must be the last element in the pattern dictionary."),
  ("{a = 1}", "4: Parse Error: Assignment is not allowed inside an expression."),
  ("1, 2,", "4: Parse Error: Expected expression for match pattern.")].zipIdx) (.script (11251 + c.2) (matching "1" c.1.1)) => "refused" saying c.1.2
/-- What stands behind `..` in a dictionary is counted and not looked at. -/
asked PatternRestFirst : (c ∈ [("{'a': 1}", "1"), ("{'b': 2}", "1"), ("{'a': 1, 'b': 2}", "1"),
  ("{}", "0")].zipIdx) (.script (11265 + c.2) (matching c.1.1 "{.., 'a'}")) => c.1.2
asked PatternRestLast : (c ∈ [("{'a': 1}", "1"), ("{'b': 2}", "0"), ("{'a': 1, 'b': 2}", "1"),
  ("{}", "0")].zipIdx) (.script (11269 + c.2) (matching c.1.1 "{'a', ..}")) => c.1.2
/-- In parentheses what begins with `[` or `{` is a value, and no constant one. -/
asked PatternParen : (c ∈ ["([1])", "({})"].zipIdx) (.script (11273 + c.2) (matching "[1]" c.1))
    => "refused" saying "4: Parse Error: Expression in match pattern must be a constant expression, an identifier, or an attribute access (\"A.B\")."
asked PatternParenDictionary : (c ∈ ["({})"].zipIdx) (.script (11275 + c.2) (matching "{}" c.1))
    => "refused" saying "4: Parse Error: Expression in match pattern must be a constant expression, an identifier, or an attribute access (\"A.B\")."
asked PatternCall : (c ∈ ["Vector2(1, 2)", "(Vector2(1, 2))"].zipIdx) (.script (11276 + c.2) (matching "Vector2(1, 2)" c.1)) => "1"
/-- It is a value, and nothing within it is a pattern. -/
asked PatternCallParts : (c ∈ ["Vector2(var x, 2)"].zipIdx) (.script (11278 + c.2) (matching "Vector2(1, 2)" c.1))
    => "refused" saying "4: Parse Error: Expected expression as the function argument."
/-- Names and what follows a point are read each time. -/
asked PatternNames : (c ∈ ["n", "(n)", "d.a", "n, 3", "n when true"].zipIdx)
    (.script (11279 + c.2) ("static func g(n, d):\n\tmatch 1:\n\t\t" ++ c.1 ++ ": return true\n\treturn false\nstatic func f(): return [g(1, {a = 1}), g(2, {a = 2})]\n")) => "[true, false]"
/-- Nothing else that is not known before the program runs. -/
asked PatternCallValue : (c ∈ [("n + 0", "3: Parse Error: Expression in match pattern must be a constant expression, an identifier, or an attribute access (\"A.B\")."), ("d['a']", "5: Parse Error: Expression in match pattern must be a constant expression, an identifier, or an attribute access (\"A.B\")."), ("abs(n)", "3: Parse Error: Expression in match pattern must be a constant expression, an identifier, or an attribute access (\"A.B\")."), ("int(n)", "3: Parse Error: Expression in match pattern must be a constant expression, an identifier, or an attribute access (\"A.B\")."), ("d.get('a')", "3: Parse Error: Expression in match pattern must be a constant expression, an identifier, or an attribute access (\"A.B\")."), ("n if true else 2", "3: Parse Error: Expression in match pattern must be a constant expression, an identifier, or an attribute access (\"A.B\")."), ("-n", "3: Parse Error: Expression in match pattern must be a constant expression, an identifier, or an attribute access (\"A.B\").")].zipIdx) (.script (11284 + c.2) ("static func g(n, d):\n\tmatch 1:\n\t\t" ++ c.1.1 ++ ": return true\n\treturn false\nstatic func f(): return [g(1, {a = 1}), g(2, {a = 2})]\n")) => "refused" saying c.1.2
/-- What stands before the point has to be a name as well. -/
asked PatternSelf : (c ∈ ["var x = 1\nfunc g():\n\tmatch 1:\n\t\tself.x: return 1\n",
  "static func h(): return {a = 1}\nfunc g():\n\tmatch 1:\n\t\th().a: return 1\n"].zipIdx) (.script (11291 + c.2) c.1)
    => "refused" saying "4: Parse Error: Expression in match pattern must be a constant expression, an identifier, or an attribute access (\"A.B\")."
asked PatternBindTwo : (c ∈ ["1, var x", "var x, 1"].zipIdx) (.script (11293 + c.2) (matching "1" c.1))
    => "refused" saying "4: Parse Error: Cannot use a variable bind with multiple patterns."
asked MatchBranches : (run ["match 1:", "\t@warning_ignore(\"unreachable_pattern\")", "\t1: return 1", "return 2"]) => "1"
asked MatchPass : (run ["match 1:", "\tpass", "return 2"]) => "2"
asked MatchPassAmong : (run ["match 1:", "\tpass", "\t1: return 1", "\tpass", "return 2"]) => "1"
asked MatchOther : (c ∈ [("@export", "3: Parse Error: Annotation \"@export\" is not allowed in this level."),
  ("@warning_ignore_start(\"unused_variable\")", "3: Parse Error: Annotation \"@warning_ignore_start\" is not allowed in this level."),
  ("pass;", "3: Parse Error: Expected newline after \"pass\".")].zipIdx) (.script (10820 + c.2) (run ["match 1:", "\t" ++ c.1.1, "\t2: return 1",
  "return 2"])) => "refused" saying c.1.2
asked MatchNoteLast : (run ["match 1:", "\t1: pass", "\t@warning_ignore(\"unused_variable\")",
  "return 2"]) => "refused" saying "4: Parse Error: Annotation \"@warning_ignore\" does not precede a valid target, so it will have no effect."
asked PatternWhenName : (run ["var when = 1", "match 1:", "\twhen: return 5"]) => "5"

end Basis.Lexical
