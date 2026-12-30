import Basis.EngineLexical
import Basis.Syntax
import Basis.Infer
import Basis.Able
import Basis.Whole
import Basis.EngineConvert
import Basis.EngineOps

/- The claims of 03 §3.2. -/

namespace Basis
open Godot

clause "3.2.1" "46a061ccf88c"
| "有目标向下传播" : names
| "这样的写法出现在" : principle "A2.4" "the place has one type, so what is written there has one meaning"
| "下列目标来源都是" : names
| "两侧都是新写的时，默认的类型不作" : principle "A6.1" "a literal has its type by itself only as long as nothing else says one, so it is no premise for the other side"
| "这里的**新写**" : names
| "两侧都能独立定型时各自定型" : worded "solve both sides as one group, as the arms of a condition are" "func f() -> void:\n\tprint([1] == [1.0])"
| "只有一侧能独立定型时" : principle "A2.3" "one side can say what the other one is, and nothing can be said the other way"
| "两侧都不能独立定型时" : principle "A6.1" "nothing says what is missing, and nothing is guessed" unlike ComparedLiteral
| "[1] == [1.0]" : names
| "`e as T` 中的 `e`" : principle "A6.1" "the operation does not say which type stands there" unlike CastLiteral
| "所以 `[] as Array[int]`" : principle "A6.1" "nothing says what the items are, and nothing is guessed" unlike CastLiteral InferredEmpty
| "有目标 `T` 时，各写法" : names

clause "3.2.1a" "22c05eff42ce"
| "显式类型标注、" : fact ItemsToPlace
| "这些位置也给已能" : names

clause "3.2.1b" "13a3848e214e"
| "比较中容器字面量的一侧" : principle "A2.4" "the other side says what is written here" unlike ComparedLiteral
| "`match` 值模式中" : names

clause "3.2.1c" "7b1ad259c17e"
| "序列 `+` 的一侧" : principle "A2.4" "the other side says what is written here" unlike AddedLiteral

clause "3.2.1d" "6dc5106560b1"
| "复合赋值 `p op= rhs`" : fact AddedInPlace

clause "3.2.1e" "7d7752cee31d"
| "逐项使用时单项操作" : principle "A2.4" "each item stands in the place that its operation gives it (§3.2.4)" unlike LoopNested CallVNested
| "例如 `fn.callv([a, b])`" : principle "A2.4" "each item is an argument"
| "`for x: T in [...]` 的各项" : names

clause "3.2.1f" "6d24287643f4"
| "**条件表达式**：条件按" : names
| "两臂各接完整目标" : principle "A2.4" "each arm stands in the place itself" unlike ArmsWithout
| "即使目标可空" : principle "A3.2" "the layers of an arm are its own"

clause "3.2.1g" "bc56e2c2e8bf"
| "**空字面量和分支构造**" : names

clause "3.2.1g1" "e4e34ef8cd49"
| "`None` / `null` 给可空目标" : worded "the innermost empty layer, as the empty `int?` is that goes there" "func f() -> int??:\n\treturn None"
| "给 `Variant` 时取" : fact NullToObject NullKinds

clause "3.2.1g2" "2a247849caf3"
| "`Some(e)` 给 `U?` 时" : principle "A3.2" "one `Some` is one layer"
| "目标非可空时" : names
| "`Some(a if c else b)` 等同" : principle "A2.4" "whichever arm runs is what stands inside"

clause "3.2.1g3" "9a981614efeb"
| "`Ok(e)` / `Err(e)` 剥去" : principle "A2.4" "only a `Result` can be meant"
| "建好所选分支" : follows wrap_unique from "A6.1" "A4.1"

clause "3.2.1h" "30ebca3d81ce"
| "**需要内层形状的新建构造**" : principle "A2.4" "only one layer has the form of what is written"
| "建成后从外面补回" : follows wrap_unique from "A6.1" "A4.1"

clause "3.2.1h1" "143a07e9e343"
| "数组与字典字面量分别按目标的元素类型" : fact ItemsToPlace ItemsRefused DictItemsRefused
| "各项。" : principle "A3.6" "an item goes to its place as an assignment does (§3.1.1)" unlike ItemsRounded ItemsLooked ItemsLookedOther ItemsFreed
| "`Packed*Array` 目标给出" : principle "A3.6" "the same" unlike PackedItems
| "裸容器或 `Variant` 目标" : fact ItemsWithin NameKeyBare NameKeyVariant
| "Lua 风格的键（§1.4.2）" : fact NameKeyText NameKeyName NameKeyArgument unlike NameKeyPath
| "只有按 `Variant` 检查时" : fact NameKeyBare NameKeyVariant NameKeyOfVariants TextKeyByName
| "没有目标、键类型要靠推断时" : choice textKeys unlike NameKeyInferred
| "例如 `var d := {a = 1}`" : choice textKeys
| "`var d: Dictionary[StringName, int] = {a = 1}`" : fact NameKeyName NameKeyBare
| "`var d: Dictionary = {\"a\": 1}`" : fact TextKeyBare

clause "3.2.1h2" "1de4b98f39bd"
| "lambda、`bind` 与未定的类型实参" : names
| "新建 lambda 需要签名时" : principle "A2.4" "only one layer has the form of a function"
| "省略形参类型时" : principle "A2.4" "the place says what comes in"
| "有签名函数目标 `G` 给未标" : principle "A2.4" "the place says what has to come out"
| "有显式结果时先按标注" : follows signature_iff from "A6.1"
| "`s.connect` 的同步回调只取" : principle "A3.1" "what a listener takes is one thing, and what it gives another: nobody looks at that"
| "裸 `Callable` 或 `Variant`" : principle "A6.1" "it does not say what comes in"

clause "3.2.1i" "469e533093a5"
| "**整数字面量**" : principle "A2.4" "a number that is written has no type before its place gives it one, as an empty array has none"
| "如 `var x: float = 1`" : fact Lexical.LiteralToFloat
| "，`max(1, 0.5)` 与" : principle "A2.4" "a parameter and an item are such places too"
| "它不经过 §3.1.1" : principle "A3.4" "what a value may become is one question, and what is written another. So the conversion can go and this stays (owner, 12-30)"

clause "3.2.1i1" "89a381d55baf"
| "字面量外面可以有括号" : principle "A3.6" "§1.3.2 has a minus and `2^63` for one number already"
| "所以 `var x: float = -0`" : fact Lexical.LiteralToFloat

clause "3.2.1i2" "9a31c1eea437"
| "没有 `float` 恰好等于" : fact Lexical.LiteralInexact
| "与写成小数相同" : choice nearest_number unlike Lexical.FloatNearest

clause "3.2.1i3" "41a9d7e4789e"
| "其他位置上它是 `int`" : fact Lexical.WholeNumbers
| "运算的操作数也是" : principle "A2.4" "`x * 2` takes both kinds, so the place does not ask for one"
| "`60 * 60` 是运算" : fact Lexical.LiteralsWorkedOut

clause "3.2.1j" "5417ed71881a"
| "**已有值表达式**" : follows conv_meant from "A2.1" "A2.3" "A1.2" "A4.1"

clause "3.2.2a" "a01a21a58af7"
| "`var x = e` 与 `var x := e` 等价" : worded "leave `var x = e` without a type, as GDScript does" "func f() -> void:\n\tvar x = 1\n\tx = \"a\"" unlike UntoldVariable  ToldVariable
| "变量、常量和字段省略类型时" : names
| "无初始化式的 `var`" : principle "A6.1" "there is nothing to go by" unlike UntoldVariable

clause "3.2.2b" "9bd90db3d5e7"
| "覆盖和接口履约先按" : principle "A6.1" "sources that rest on each other are solved together"
| "每个位置单独判断" : principle "A3.1" "one parameter says nothing of another"
| "不同声明给出同型答案" : principle "A2.3" "one answer is left"
| "可省性由声明给出" : principle "A3.1" "whether it may be left out and which type it has vary apart"

clause "3.2.2c" "53bb6baf9e9d"
| "函数或 lambda 省略形参类型时" : worded "take any value where the type is left out, as GDScript does also below a method that has one" "class C:\n\tfunc m(x: int) -> void: pass\nclass D extends C:\n\tfunc m(x) -> void: print(x)" unlike UntoldParameter
| "该形参默认式的无目标类型" : worded "leave `x = 1` without a type, as GDScript does. Only `x := 1` has one there" "func f(x = 1) -> void:\n\tx = \"a\"" unlike DefaultUntold
| "变长尾形参在函数内" : fact RestIsArray
| "高优先级来源尚待定时" : principle "A6.1" "what is not settled yet is waited for"
| "均无依据时须显式标注" : principle "A6.1" "there is nothing to go by"
| "不得从调用点实参反推" : principle "A6.1" "a call is another place, and the next one can differ"
| "变长尾形参标注的类型展开别名后" : fact RestIsArray RestVariant
| "或 `Array[T]`" : principle "A2.3" "each argument has to be a `T`, and that is all it says" unlike RestTyped

clause "3.2.2d" "bfc9a0d2f8ac"
| "具名方法省略 `-> R` 时" : fact InheritedResult
| "确定没有唯一结果类型时才取" : worded "infer it from what is returned, as a closure does" "func one():\n\treturn 1" unlike UntoldResult MixedReturns
| "内联访问器由属性给出" : principle "A2.4" "the property says it"

clause "3.2.2e" "4aded9b69c46"
| "lambda 无结果目标且" : principle "A2.3" "all that can come out stands there"
| "没有可达的有值返回时" : principle "A2.3" "then no value comes out"
| "带名 lambda 的自名" : principle "A6.1" "its type would rest on itself"

clause "3.2.2f" "cc96815f4ffa"
| "裸返回和末端直落均要求" : fact MissingReturn BareReturn NothingLeft
| "禁止混合有值与无值返回" : principle "A6.1" "who calls it has to know whether a value comes" unlike MixedReturns
| "没有可达返回且末端不可达时" : principle "A2.3" "no way leads out without a value" unlike EndlessLoop

clause "3.2.2g" "60794044c063"
| "相互依赖的声明可以" : principle "A6.1" "what rests on each other is solved together"
| "若仍有无法解开的" : principle "A6.1" "what is not settled is not guessed"

clause "3.2.3" "69b3648baf2a"
| "无目标共同类型推断" : worded "leave the items of a literal without a type, as GDScript does" "func f() -> void:\n\tvar xs := [1, 2]\n\txs.append(\"a\")" unlike InferredBare InferredMixed  MixedIgnored
| "（**即使条件为编译期布尔常量" : principle "A3.6" "the type goes by what is written, and not by which arm runs"
| "**一次性收集同组全部来源**" : principle "A6.1" "sources that rest on each other are solved together"
| "按以下 6 步确定唯一" : follows common_one from "A6.1"
| "最终共同类型是最内层为" : principle "A3.6" "layers are counted here as in an assignment (§3.1.1 item 3)"
| "最后将该完整目标" : follows common_fits from "A6.1"

clause "3.2.3.1" "c937da7c1e61"
| "**对齐可空层数**" : principle "A4.1" "no layer is taken away, so the group has as many as the deepest source"
| "若全组均无内层载荷类型" : principle "A6.1" "nothing says what would be in it" unlike InferredEmpty

clause "3.2.3.2" "1665ae08176d"
| "**同构造向内收集**" : principle "A2.3" "one type is what they have in common"
| "全为新建数组/字典字面量时" : principle "A2.3" "what is built has no type yet, so its items are the sources"
| "若组内混有现成" : follows array_fixed dict_fixed from "A6.1"
| "`Result` 分别合并" : principle "A2.3" "each says what the other leaves open"
| "现成的 `Result` 还须" : follows sides_iff from "A3.6"

clause "3.2.3.3" "704ca86fe0af"
| "**标量、枚举与文本合并**" : names
| "这张表单独列出" : principle "A3.4" "what can be assigned does not say what is in common"
| "但这样的两个变换" : pending "a group of a Basis, a Transform2D or a Transform3D with a wider one. Each has one least type that all go to (`unlisted_least`). It waits for real code"

clause "3.2.3.3a" "20ef42ab5c5a"
| "不同无载荷枚举混用" : follows enum_goes from "A2.3"
| "再混有 `float`" : follows common_pair common_is_least from "A2.3"

clause "3.2.3.3b" "e4e92e118a63"
| "整数向量/矩形与对应" : follows common_pair common_is_least from "A2.3"

clause "3.2.3.3c" "8b513140dd15"
| "`String`、`StringName`、`NodePath`" : choice textOfTexts

clause "3.2.3.4" "408ba82fc209"
| "**对象与场景合并**" : principle "A2.3" "the least class above all is what they have in common"
| "以类为上界的类型参数" : follows bound_steps_once from "A6.1"
| "若来源中包含接口" : principle "A2.3" "the least type above all, here among several"
| "（无唯一最窄项时" : principle "A6.1" "which of several is meant is open"

clause "3.2.3.5" "e23d061ad8c4"
| "**只读任务与函数合并**" : follows inside_iff from "A6.1"
| "函数值仅在组内已有" : principle "A4.1" "for another signature another function would be made"

clause "3.2.3.6" "83b18e2fda47"
| "**`Variant` 不兜底**" : worded "take `Variant` where nothing else is in common" "func f() -> void:\n\tvar xs := [1, \"a\"]" unlike InferredBare
| "（层数仍由第 1 步" : names

clause "3.2.4" "2659d4d5e7fa"
| "逐项使用的序列操作数" : principle "A2.3" "each item has an operation of its own, so nothing asks for a type of all"
| "字典的 `in` 与 `has`" : names
| "判等前 `x` 不转换成元素类型" : principle "A3.6" "`x in s` asks for each item what `==` asks" unlike HasByValue ItemsCut ItemsText ItemsNan
| "有一处例外，与 GDScript 相同" : fact ItemsByKind unlike ItemsByLabel
| "`Variant?` 也一样" : principle "A3.6" "an `Option` layer around `Variant` compares the same innermost `Variant` (§3.5.1)"
| "容器的项写明为数时没有" : fact ItemsByType
| "enum E { A, B }" : names
| "n in [1, null]" : principle "A2.2" "an `int` is never empty, so the question shows a mistake (§3.5.1)" unlike ItemsOfNothing
| "e in ints" : names
| "\"%s\" % [null]" : principle "A6.1" "nothing says of which type the empty value is" unlike ItemsOfNothing
| "for x: Variant in" : names
| "for row: Array[float]" : principle "A2.4" "`x` says what each item is" unlike LoopNested

clause "3.2.4a" "73096cdee279"
| "| `x in s`、" : names
clause "3.2.4b" "cffd0be87cbd"
| "| 字典 `s` 的" : names
clause "3.2.4c" "d8312d68c9ce"
| "| `for x in s`、" : names
clause "3.2.4d" "e8ee03056f1a"
| "| `fmt % s` |" : names
clause "3.2.4e" "db6bc6b3427f"
| "| `fn.callv(s)` |" : names
clause "3.2.4f" "522ea98d9b2f"
| "| `Task.any(s)`、" : names

clause "3.2.4g" "378f46840a89"
| "**前两行中已定型的 `s`**" : principle "A2.3" "the type of the container says what each item is"

clause "3.2.4h" "f459a6ced6cc"
| "**`s` 直接写成数组字面量**" : principle "A2.4" "each item stands in its own operation"
| "运行时先按书写顺序" : principle "A3.6" "a literal evaluates its items first, wherever it stands"

clause "3.2.4i" "a05363845271"
| "**`for x: T` 的各项**" : fact LoopItems LoopView unlike LoopNested
| "先赋值转换" : principle "A3.6" "an item goes to its place as an assignment does" unlike LoopItems
| "例如 `for row: Array[float]" : principle "A2.4" "`x` says what each item is" unlike LoopNested

clause "3.2.4j" "3d05211cbb77"
| "**例外：不写 `: T`" : worded "give `x` in each round the type of that item, as GDScript does" "func f() -> void:\n\tfor x in [1, \"a\"]:\n\t\tprint(x)" unlike LoopItemsPlain
| "没有共同类型时报编译错误" : principle "A6.1" "`x` would have no one type"

end Basis
