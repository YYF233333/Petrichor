import Basis.Syntax

/- The claims of 01, but for §1.4.1 (S14.lean). The function lean/Grammar states the same clauses. -/

namespace Basis
open Lexical Order

clause "1.1.1" "39401d4ed75d"
| "**编码与换行**" : fact FileLatin
| "允许文件开头" : fact FileBom FileTwoBoms
| "换行符支持" : fact CrLf
| "注释与字符串之外" : fact CrAlone CrInComment

clause "1.1.2" "352b584bf4f1"
| "**注释与文档注释**" : fact Comments
| "以 `##` 起头" : principle "4.231" "Godot takes these as documentation, `###` with the third `#` as its text (docs/engine-facts.md, gdscript_parser.cpp:842-862, 1079-1112). No script can ask for it; `--doctool OUT --gdscript-docs res://` writes it"
| "紧贴在声明" : principle "4.231" "the same lines"
| "第一个成员之前" : principle "4.231" "the same lines"

clause "1.1.3" "63c777dc4319"
| "**显式与隐式续行**" : names

clause "1.1.3a" "f06a25997cae"
| "成对的圆括号" : fact BracketLines
| "内部忽略普通换行" : principle "4.22" "brackets are brackets, also those of a type and of `set(v)`" unlike BracketLinesType
| "（多行 lambda" : fact LambdaBlock

clause "1.1.3b" "b3b8dc0e8bbd"
| "括号外，" : fact SlashThen
| "跳过空行" : fact SlashOver SlashFirst
| "没有下一有效行" : principle "4.22" "Godot does so where the file ends right behind the line; an empty line and a comment mean nothing anywhere else either" unlike SlashLastThen
| "合并后不合语法" : fact SlashWrong
| "括号内也可以" : fact SlashInBrackets
| "例外是紧跟在" : fact LambdaSlashInBrackets

clause "1.1.4" "ad1446e1f0fa"
| "**分号分隔**" : fact Semicolon
| "只有最后一条" : fact SemicolonBeforeIf SemicolonBody
| "行末可选尾随" : fact SemicolonLast
| "连写的几个" : fact SemicolonTwice SemicolonTwiceMembers SemicolonAlone
| "类、结构体" : fact SemicolonMembers
| "同行函数体" : fact SemicolonBody LambdaSemicolon
| "访问器块内的" : fact AccessorForms AccessorSemicolonBetween
| "`,` 只分隔" : fact AccessorForms AccessorCommaBody
| "块内的 `;`" : principle "4.22" "a `;` at the end of a line changes nothing anywhere else" unlike AccessorSemicolon

clause "1.1.5" "dd66f9ae75d0"
| "**嵌套上限**" : principle "7.33" "a source must not end the editor by its depth" unlike Deep
| "最多 256 层" : unreasoned "why 256"
| "一个类型末尾" : unreasoned "why there is a limit of its own, and why 255. `var a: int??` with 256 of them"
| "超出时" : principle "7.33" "nothing else is left where the compiler cannot go on"
| "层数这样数" : names

clause "1.1.5a" "d0d3b0b21c28"
| "最外面的是" : names
| "一个 `if` 的" : worded "each `elif` is one level deeper, as `else: if` is" "if a: b()\nelif c: d()"

clause "1.1.5b" "8d5b981d5a02"
| "表达式后面" : principle "7.33" "a step of the compiler that goes down into the operand goes as deep as there are links, which is what the limit is there for"

clause "1.1.5c" "3d62180eab17"
| "其余左结合" : worded "each operator puts what stands before it one level deeper, as `**` does. Long sums are written, and a step can take the operands of one rank one after another" "a + b - c"
| "条件表达式的" : worded "all of them on one level, as the `elif` of an `if`" "a if b else c if d else e"

clause "1.2.1" "a793ceb0151e"
| "**缩进字符一致性**" : fact BlankLines
| "显式续行和括号内" : fact MixedInBrackets MixedBehindSlash
| "以外层闭括号" : fact LambdaEnds
| "同一源文件的" : fact MixedInFile MixedInLine Spaces

clause "1.2.2" "fc1ef5a464ea"
| "**块进出记号**" : names

clause "1.2.2a" "1ea796310af0"
| "首个有效逻辑行" : fact FirstLine AllLinesDeep

clause "1.2.2b" "1f2596e6653c"
| "逻辑行结束时" : fact BlockByDepth

clause "1.2.2b1" "5c1ae52b6691"
| "宽度增加" : fact IndentAlone

clause "1.2.2b2" "dfc8922706ac"
| "宽度减少" : fact DedentWrong

clause "1.2.2b3" "6a4a89ce2c26"
| "文件末尾" : fact NoBreakAtEnd

clause "1.2.3" "e2d6ab163d78"
| "**单行体与缩进体**" : names

clause "1.2.3a" "75b27d8f5e75"
| "函数与控制流语句" : fact Bodies
| "空体必须" : fact EmptyBody
| "同行体的最后" : fact CompoundInLine CompoundNotLast

clause "1.2.3b" "e81cfdf128d0"
| "同行体以 `if`" : fact ElseOne
| "有两个以上的" : choice two_takers unlike ElseTwo

clause "1.2.3c" "3b52993e3e45"
| "`class`、" : fact ClassInLine ClassFuncInLine
| "`struct`、`interface`" : worded "a block for these two alone" "struct A: var b: int"
| "同一行的这一项" : principle "4.21" "in Godot what stands behind a `;`, `static` or an annotation is not in the class, without a word" unlike ClassLineRest

clause "1.2.3d" "b814393c10a1"
| "`match` 的" : fact MatchInLine
| "以及多行访问器" : fact AccessorsInLine

clause "1.2.4" "340325a78ccc"
| "**Lambda 的同行" : names

clause "1.2.4a" "fae38b053e01"
| "同行 `[async]" : fact LambdaToComma LambdaSemicolon LambdaForms LambdaNotBehind
| "、外层实参分隔逗号" : pending "in Godot the `:` or the `else` of what stands around the lambda ends its body, `{func(): return 1: 2}`; none of 128,556 scripts of 1,636 projects is refused for it. Its statements also need nothing between them, and an `else` can follow in the line: 3 scripts, of 2 projects, write a body over several lines so, each ending in a `\\`" unlike LambdaToColon LambdaToAccessor LambdaNoSeparator
| "外层处于忽略" : fact LambdaLineInBrackets

clause "1.2.4a1" "fb53f7ae5953"
| "函数体里打开的括号" : fact LambdaInnerBrackets

clause "1.2.4a2" "dd1eab35e727"
| "行末的 `\\`" : fact LambdaSlash

clause "1.2.4a3" "8085ef63ec35"
| "函数体末尾的" : fact LambdaBlockBelow

clause "1.2.4a4" "309a05a16964"
| "函数体以 `if`" : fact LambdaElse LambdaElseBare LambdaElseDeeper

clause "1.2.4b" "8fb40c308c9d"
| "多行 `[async]" : fact LambdaBlock

clause "1.2.4c" "5c25c6cc2ac5"
| "当后续行回退" : fact LambdaEnds LambdaBetween

clause "1.2.4d" "8708ca7cdba7"
| "逗号的归属" : fact LambdaMatchComma
| "若逗号分隔外层" : fact LambdaCommaDeep
| "即使末条语句" : principle "4.22" "Godot does so behind an `if` and not behind a branch of `match`, where a comma behind a statement can mean nothing else either" unlike LambdaCommaInMatch

clause "1.2.4e" "088cb4836b43"
| "多行 lambda 在括号内" : principle "4.22" "the lambda has ended, and what follows a value in brackets has its meaning already" unlike LambdaGoesOn

clause "1.2.4f" "1cb1bd180aef"
| "多行 lambda 在括号外" : fact LambdaSetter ValueSetter
| "只有成员变量" : fact LambdaSetter

clause "1.3" "5ecaaf28526a"
| "词法记号" : fact Longest
| "所有记号与" : unreasoned "a demand on the compiler and nothing about sources. How far a node reaches, over a `;` or the blanks behind it, is not said"

clause "1.3.1a" "ea66abc786d0"
| "**标识符**" : fact Names
| "后续可接" : fact Names
| "各种文字的字母" : fact Names NamesGoOn NameLetters
| "箭头" : fact NamesRefused
| "标识符按码点" : fact Names

clause "1.3.1b" "ff3d60816977"
| "**硬保留字**" : fact Reserved
| "但**允许" : fact AfterDot
| "作为成员名**" : principle "4.22" "`true`, `false` and `null` as well: behind a point stands a name and never a value" unlike AfterDotValue
| "或出现在节点" : fact InPath
| "```text" : worded "the list of Godot, which has `void`, `preload`, `yield`, `namespace`, `trait` and `_` too (ReservedMore)" "var trait := 1"

clause "1.3.1c" "49acd998cab3"
| "**特殊保留名**" : names

clause "1.3.1c1" "28139fad06a7"
| "`None`" : principle "7.111" "said there: the empty case of an option is `None`"
| "禁止作为" : principle "4.21" "a declaration would take the value its name, and `return None` would mean something else. Which names code uses `by itself` is not said for the cases of a named enum. 3 of 128,556 scripts, of 2 projects, declare it" unlike NameNone

clause "1.3.1c2" "c5808444a529"
| "`_`" : fact PatternsOfOne

clause "1.3.1d" "b7ad9eecefc2"
| "**上下文关键字**" : fact Contextual
| "```text" : principle "1.3" "Godot has names `async`, `pub`, `struct`, `interface` and `implements` in projects that are to be taken over (Contextual)"
| "*例*" : principle "1.3" "the same"
| "行首 `match e:`" : fact MatchStatement
| "`match(x)` 则" : principle "4.22" "a variable or a method `match` can be declared, so a statement can begin with it" unlike MatchName

clause "1.3.2a" "ec0e030075f3"
| "| 布尔字面量" : fact Values

clause "1.3.2b" "9546ea3a3027"
| "| 空字面量" : fact Values
| "（两者语义等价）" : worded "`null` for a `Variant` only, and `None` for an option only" "var a: int? = null"
| "无独立内在类型" : principle "7.111" "each `T?` has a `None` of its own, so what stands there says which one it is"

clause "1.3.2c" "096dcc880d35"
| "| 整数字面量" : fact WholeNumbers NumbersRefused
| "每个数字后面" : fact WholeNumbers UnderscoreLast NumbersRefused
| "上限为" : principle "4.21" "in Godot a number that does not fit becomes another one: it prints an error and goes on with 9223372036854775807, or with the bits that fit. 1 of 128,556 scripts has one, `-0x8000000000000000`, which is -9223372036854775807 there" unlike LiteralOver LiteralBits
| "只有十进制的" : fact LiteralLeast

clause "1.3.2d" "971135fcfd7a"
| "| 浮点字面量" : fact Floats
| "`_` 的写法" : fact Floats UnderscoreLast NumbersRefused
| "按最近可表示值" : choice nearest_number unlike FloatNearest
| "上溢得" : fact FloatOver

clause "1.3.2e" "cf9c20779054"
| "| 字符串与名称" : fact Texts
| "均允许直接跨行" : fact TextLines
| "引号（单引" : fact Prefixes PrefixesTwo

clause "1.3.2f" "43fce1b08200"
| "**数字与点号边界**" : fact Floats
| "若紧接 `..`" : fact TwoPoints
| "数字字面量后不得" : fact NumberTouch

clause "1.3.2f1" "41451aac285a"
| "带小数点的数" : fact NumberPoint

clause "1.3.2f2" "19c9e669a326"
| "有指数而没有小数点" : unreasoned "no float has a member, so `1e3.y` is an error with or without this rule; it only says which one"

clause "1.3.2g" "d7d6bd4dff45"
| "**字符串转义**" : names

clause "1.3.2g1" "0397db054ebe"
| "普通字符串" : fact Escapes EscapesRefused
| "转义值必须构成" : fact Halves HalfAlone
| "或超界值" : principle "4.21" "there is no character of that number, and Godot makes a text of it" unlike EscapeOver
| "反斜杠紧接 `LF`" : fact SlashLf
| "反斜杠紧接 `CRLF`" : fact SlashCrLf

clause "1.3.2g2" "49fbf113c0aa"
| "原样字符串" : fact Raw RawEnd

clause "1.3.2h" "23d93e343352"
| "**运算符与前缀歧义**" : fact PrefixTouches

clause "1.3.3" "75e604992480"
| "标点与运算符" : fact Longest
| "无法归入" : fact Unknown

clause "1.3.3a" "0fceefd190da"
| "**多字符符号**" : fact Longest Assignments TwoPoints ParamsOrder

clause "1.3.3b" "f388c1b4a39a"
| "**单字符符号**" : fact Atoms Paths
| "? ! ~" : given scope "可空类型 `T?`" unlike Unknown
| "! ~" : fact EachTwo

clause "1.4" "8d0ff3a9057d"
| "句法产生式" : names
| "圆括号实参表" : fact Trailing AnnotationArguments
| "类型参数表" : principle "4.22" "as in every other list in brackets, those of a type too" unlike TrailingType
| "（单个括号" : fact TrailingRefused
| "括号外的逗号" : fact TrailingOutside
| "访问器块内除外" : fact AccessorForms
| "产生式里不写行尾" : fact ElseSameLine ClassInLine Semicolon
| "注解与它的声明" : fact AnnotationLines StatementAnnotation MatchBranches

clause "1.4.2" "84bac4ebcfe4"
| "语句与表达式" : names
| "stmt = " : fact StatementAnnotation RegionForms
| "stmt_line = " : fact Semicolon SemicolonAlone
| "( simple_stmt [ \";\" ] | compound" : pending "a line of `;` alone below another statement or member, which does nothing. 1 of 128,556 scripts has one" unlike SemicolonLine
| "simple_stmt = " : fact Statements StatementsWrong ReturnBare
| "assign_op = " : fact Assignments
| "compound_stmt = " : fact Bodies StatementsWrong
| "\"match\" expr" : fact MatchStatement MatchBranches MatchPass
| "match_branch = " : fact PatternsOfOne
| "suite = " : fact Bodies
| "（语句与 `match`" : fact StatementAnnotation StatementAnnotationWrong MatchBranches MatchOther MatchNoteLast
| "归属它后面的第一条" : pending "`@warning_ignore(...)` with no statement behind it in its block, or behind `if a:` in the same line, where it does nothing. None of 128,556 scripts of 1,636 projects is refused for it" unlike StatementAnnotationLoose
| "与语句之间" : fact StatementAnnotation
| "分支之间可以" : fact MatchPassAmong MatchOther
| "表达式（`expr`" : names

clause "1.4.2a" "b44992fd7d05"
| "**原子项**" : fact Atoms
| "`super(...)`" : fact SuperForms SuperWrong
| "被调方法是泛型" : principle "1.4" "a method with type parameters is called with type arguments"

clause "1.4.2b" "1edd3f099e4d"
| "**字典字面量**" : fact Dictionaries
| "Lua 风格的键" : fact Dictionaries
| "写作标识符或" : pending "`{(\"a\") = 1}`, which is `{\"a\" = 1}`. None of 128,556 scripts of 1,636 projects is refused for it" unlike DictionaryParen
| "（§1.3.2 中类型" : fact DictionariesWrong
| "`{id = v}` 与" : fact Dictionaries
| "类型见" : names
| "**同一字典字面量" : fact DictionariesWrong
| "空字典为" : fact Dictionaries

clause "1.4.2c" "09ecbe287413"
| "**节点路径表达式**" : fact Paths PathsWrong
| "（含关键字）" : fact InPath
| "处于表达式前缀" : fact Paths
| "解析时尽可能" : fact Paths
| "后续合法的" : principle "4.22" "where no name follows, the `/` or `%` is the operator; `$A/2` and `$A % 2` are errors by their types here" unlike PathsWrong

clause "1.4.2d" "b0605883b696"
| "**可调用的写法**" : fact Calls CallsWrong
| "类型实参 `[...]`" : principle "1.4" "a function with type parameters is called with type arguments"
| "函数值用 `.call" : fact CallsWrong
| "括号只用来分组" : fact Calls DictionaryParen
| "例外有两个。" : fact SuperWrong
| "模式里的括号" : fact PatternParen

clause "1.4.2e" "59a4024e4f7f"
| "**调用实参**" : fact Calls Trailing
| "其中 `arg = [id" : worded "no names of arguments" "Hit(damage = 1)" unlike CallNamed
| "所有位置实参" : worded "in any order" "Hit(damage = 1, false)"
| "具名实参仅在" : worded "in every call" "f(n = 1)"

clause "1.4.2f" "03e6796a3d77"
| "**类型实参、类型限定" : names

clause "1.4.2f1" "7d2a0f17c2c5"
| "表达式中紧跟在" : worded "a sign of its own for type arguments" "first::[int]([])"

clause "1.4.2f2" "efca3d316d78"
| "`.try_from(...)`" : worded "a function that takes the type in brackets, so that no type stands where a value does" "try_from[int?](v)"

clause "1.4.2f3" "850f850c3a02"
| "句法解析阶段" : principle "2.41" "what a name is, name resolution says, so the syntax must not say it as well"
| "只能由类型句法" : fact LambdaNoBody
| "括号函数类型不是值" : worded "the type of a function is a value of its own" "var x = (func())"

clause "1.4.2f4" "ef871f751d45"
| "`[...]` 内以" : fact LambdaForms
| "若签名及可选的" : fact LambdaNoBody

clause "1.4.2f5" "9c5250944f9c"
| "同时符合值后缀" : principle "3.32" "names tell, and they are not known yet"

clause "1.4.2f5a" "1fc6fff337c5"
| "紧邻 `[` 的" : principle "3.32" "decided by the name alone, which is known first"

clause "1.4.2f5b" "c1937c33b75f"
| "左端根名命中" : principle "7.111" "a type is no value, so a `?` behind it leaves no function"

clause "1.4.2f5c" "1d28c215e3d5"
| "无类型标注的" : unreasoned "2.3.7 has the reason, if there is one. `const A = B?`"

clause "1.4.2f5d" "9c8b1931fa72"
| "根名命中普通值" : principle "3.32" "decided by the name alone, which is known first"

clause "1.4.2f5e" "155b7d88580f"
| "名字身份一经" : principle "3.34" "a name that is read once is taken in once"

clause "1.5" "3a75b61a23cf"
| "运算符优先级" : fact InOperand
| "下表按优先级" : follows ranks_of_table table_asked

clause "1.5a" "c4964d3844ac"
| "| 1 |" : fact Calls

clause "1.5b" "42f687763d02"
| "| 2 |" : fact AwaitTakesLinks AwaitBeforeOperator
| "后缀 `?`" : worded "`?` binds as tight as `.x`, so that `await` waits for what is behind it" "return await a?.b()"

clause "1.5c" "73002a0ad85b"
| "| 3 |" : fact EachTwo TypeTakesPoint

clause "1.5d" "535eadb8070a"
| "| 4 |" : fact EachTwo PowerFromLeft

clause "1.5e" "4202b1310172"
| "| 5 |" : fact EachTwo InOperand

clause "1.5f" "71476b2cff8f"
| "| 6 |" : fact EachTwo

clause "1.5g" "35b7ce465968"
| "| 7 |" : fact EachTwo

clause "1.5h" "1e8aa664f16d"
| "| 8 |" : fact EachTwo

clause "1.5i" "319ddd8b4649"
| "| 9 |" : fact EachTwo

clause "1.5j" "0e955f1f8dcf"
| "| 10 |" : fact EachTwo

clause "1.5k" "1349c5742994"
| "| 11 |" : fact EachTwo

clause "1.5l" "07410cbebdb1"
| "| 12 |" : fact EachTwo

clause "1.5m" "b31fb474d27e"
| "| 13 |" : fact EachTwo

clause "1.5n" "7946f9c27cbd"
| "| 14 |" : fact EachTwo InOperand

clause "1.5o" "ad6b1b70f491"
| "| 15 |" : fact EachTwo

clause "1.5p" "e85eee77d183"
| "| 16 |" : fact EachTwo

clause "1.5q" "7c97fb3fb011"
| "| 17 |" : fact EachTwo ChoiceInCondition ConditionNoAs

clause "1.5r" "8aff1297161d"
| "| 18 |" : fact EachTwo ConditionNoAs
| "转型结果整体" : fact CastThenChoice CastThenCast CastThenIs CastThenOperator

clause "1.5s" "6f232f22a7e6"
| "| `a == not b == c`" : fact InOperand

clause "1.5t" "ebe4db1d6b14"
| "| `-2 ** 2`" : fact MinusOfVariable
| "GDScript 把紧挨着的" : choice minus_power unlike MinusOfNumber

clause "1.5u" "a8e9712e7a55"
| "| `await not b`" : fact AwaitBeforeOperator

clause "1.5v" "0e966be6f617"
| "| `await f(a?)[j]?`" : fact AwaitTakesLinks
| "`await` 等完下标" : worded "the reading of `?` in 1.5b decides" "return await f(a?)[j]?"

clause "1.5w" "b13d1383a09b"
| "| `await (t?)`" : fact AwaitTakesLinks

clause "1.5x" "9dbb811921c3"
| "| `await t?.x`" : worded "the reading of `?` in 1.5b decides" "return await t?.x"

clause "1.5y" "b9071e4abe1d"
| "| `a if c else b as T`" : fact EachTwo

clause "1.5z" "e3cfc5c89df2"
| "| `x as T == None`" : fact CastThenIs CastThenOperator

clause "1.5za" "e3886ff2f9c8"
| "| `(x as T)?`" : principle "3" "`T?` is a type, so a `?` behind a type cannot say that it means anything else"

clause "1.5zb" "46442227630e"
| "| `(x as T).m()`" : principle "1.4" "`Cache[int].Entry` is a class within another one, so a point behind a type goes on with it, as in Godot but for the containers. 5 of 128,556 scripts, of one project, have `x as Dictionary[A, B].merged(y)`" unlike CastContainer

clause "1.6" "4a8d68c0f2ef"
| "模式句法" : fact PatternsOfOne PatternsOfList PatternsOfDictionary
| "| type_path \"(\"" : worded "no pattern takes a struct apart" "match hit:\n\tHit(damage = 1): pass"
| "| \"[\"" : fact PatternsOfList
| "| \"{\"" : fact PatternsOfDictionary
| "| expr ;" : fact PatternsOfOne
| "pattern_part = " : worded "parts by place only" "match hit:\n\tHit(1, var c): pass"
| "seq_item = " : fact PatternsOfList PatternsOfDictionary

clause "1.6.1" "9b2af30b0a56"
| "优先识别通配符" : fact PatternsOfOne PatternsWrong

clause "1.6.2" "5f8eaab039ab"
| "余项标记 `..`" : fact PatternsWrong PatternsOfList
| "或映射模式列表" : pending "`{.., \"a\"}`, which is `{\"a\", ..}`, as the entries of a dictionary have no order. None of 128,556 scripts of 1,636 projects is refused for it" unlike PatternRestFirst

clause "1.6.3" "8a966a950a80"
| "形如 `type_path(...)`" : worded "a sign of its own takes a struct apart" "match hit:\n\tHit{damage = 1}: pass"
| "否则按值模式" : fact PatternCall

clause "1.6.4" "dc90fa50291d"
| "**值模式的表达式" : fact PatternCallValue PatternCall
| "若需将某个常量" : fact PatternParen

end Basis
