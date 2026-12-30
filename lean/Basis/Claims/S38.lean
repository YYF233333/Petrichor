import Basis.Exhaust
import Basis.EngineMatch
import Basis.Upcast

/- The claims of 03 §3.8. -/

namespace Basis
open Godot

clause "3.8.1" "9c151841111b"
| "**模式绑定与类型规则**" : names

clause "3.8.1a" "6fc0adf445c3"
| "同一分支的逗号备选模式" : worded "refuse a variable in one of several patterns, as GDScript does" "func f(r: Result[int, int]) -> int:\n\tmatch r:\n\t\tOk(var n), Err(var n): return n" unlike MatchBindOr
| "（单个候选模式内同一变量名" : principle "A6.1" "which of the two is meant is open"
| "同名绑定携带的附加调用证据" : names
| "绑定变量在 `when` 守卫" : fact MatchGuard
| "且 **`when guard` 的真出口" : principle "A6.1" "whoever is in the body has come through the guard"

clause "3.8.1b" "458828d7fd6f"
| "**严禁隐式拆包 `Option`**" : principle "A3.2" "a layer more or less is another value, and nobody has written one"
| "唯有显式写 `Some(var x)`" : principle "A3.2" "one `Some` is one layer"
| "内建与参数化构造模式" : principle "A2.4" "the value says which type it is"
| "写出的类型实参须" : follows array_fixed from "A6.1"
| "值模式表达式须满足" : principle "A3.6" "a value pattern asks what `==` asks" unlike MatchFloatByInt MatchOther
| "当前匹配位置或模式的最内层类型是 `Variant` 时" : fact MatchKinds MatchVariantPattern
| "或裸字典 `d` 做 `match d.get" : principle "A3.6" "an `Option` layer around `Variant` compares the same innermost `Variant` (§3.5.1, §3.2.4)"
| "用圆括号写成值模式的" : principle "A2.4" "the place says what is written there" unlike MatchBrackets

clause "3.8.1c" "8d5c585251d1"
| "结构体与带载荷枚举模式" : given spelling
| "子模式须写明字段名" : principle "A3.6" "as where the value is made"
| "同一构造模式中每个字段" : principle "A6.1" "which of the two is meant is open"
| "有字段没写时末尾必须有" : worded "leave out fields without a word" "struct Hit:\n\tvar damage: int\n\tvar part: String\nfunc f(h: Hit) -> int:\n\tmatch h:\n\t\tHit(var damage): return damage"

clause "3.8.1d" "66d3ed54e768"
| "**序列与字典模式（含 `Variant` 主体）**" : fact MatchArray MatchTyped MatchWithin
| "与 `Packed*Array`（或动态" : principle "A2.3" "a packed array has a length and items, and that is what the pattern asks for" unlike MatchPacked
| "上无 `..` 要求长度恰为" : fact MatchArray
| "字典模式 `{k: subpat" : fact MatchDictionary MatchKeyVariable unlike MatchKeyOther
| "孤立键 `k_only`" : fact MatchDictionary MatchFreedItem unlike MatchKeyOther
| "无 `..` 要求字典大小" : fact MatchDictionary
| "**按同键去重后的不同键数**" : principle "A6.1" "a dictionary has a key once, so the pattern asks for one entry" unlike MatchKeyTwice
| "有 `..` 要求包含" : fact MatchDictionary

clause "3.8.2" "58f3a4b40903"
| "**穷尽性硬约束与失配直落口**" : names

clause "3.8.2a" "dc80e52da23c"
| "对 **用户封闭枚举" : worded "let what no branch takes fall through, as GDScript does" "enum Way { LEFT, RIGHT }\nfunc f(w: Way) -> void:\n\tmatch w:\n\t\tWay.LEFT: print(1)" unlike MatchMissing

clause "3.8.2b" "344870da9673"
| "对 **引擎开放枚举**" : worded "the same as for any number: what no branch takes falls through" "func f(k: Key) -> void:\n\tmatch k:\n\t\tKEY_A: print(1)" unlike MatchEngineEnum

clause "3.8.2c" "9978d4f4fa96"
| "其余类型（**含 `bool`" : fact MatchNone
| "**一旦某无守卫分支前缀" : follows Match.covered_derived from "A6.1" "A2.3" unlike MatchTruthValues MatchEnumCases
| "则该前缀之后的分支" : follows Match.covered_sound from "A6.1"

clause "3.8.3" "06fb5d757643"
| "**整行矩阵穷尽性算法**" : follows Match.covered_derived from "A6.1" "A2.3"

clause "3.8.3a" "e12d3c896e19"
| "**带 `when` 守卫的分支**" : principle "A6.1" "whether a guard holds is known when it runs"
| "以及**非常量动态值模式**" : principle "A6.1" "what it is equal to is known when it runs"
| "无守卫的编译期已知常量" : principle "A6.1" "it takes what is equal to it, and no more"

clause "3.8.3b" "cfd620a7fdd6"
| "每个提供覆盖证据的候选" : follows Match.covered_derived from "A6.1" "A2.3"
| "`_` 与 `var x` 均视作通配" : fact MatchElse
| "当前列静态已知为对应序列" : principle "A6.1" "each array has some length" unlike MatchOpenAll
| "对动态 `Variant` 列" : principle "A6.1" "what is in it may be something else"

clause "3.8.3c" "155505909f9c"
| "**规模上限**" : principle "A1.2" "a question that could take for ever gets the answer that is on the safe side"
| "某处没有任何模式写出" : names
| "超过上限时，只有" : follows Match.covered_sound from "A6.1"
| "此时必须穷尽的类型" : names

clause "3.8.3d" "7fb6682e3d85"
| "**停止条件**" : follows Match.covered_derived Match.decided from "A6.1" "A2.3"

clause "3.8.3e" "6c3ff05ace9c"
| "对 `bool` 枚举真假两值" : follows Match.covered_derived from "A6.1" "A2.3"
| "按不同整数值枚举" : principle "A6.1" "two names for one number are one value"
| "对带载荷枚举、" : follows Match.covered_derived from "A6.1" "A2.3"

clause "3.8.3f" "8d08b2019b50"
| "其他域只保留所选列" : follows Match.covered_derived from "A6.1" "A2.3"
| "每步消去一个具体构造" : follows Match.decided from "A6.1"

clause "3.8.3g" "0872ad8a5035"
| "例如对含两个 `bool` 字段" : follows Match.crossed from "A6.1"
| "对 `enum Chain" : follows Match.chain from "A6.1" "A2.3"

end Basis
