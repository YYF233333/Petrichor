import Basis.Upcast
import Basis.Convert
import Basis.Stands
import Basis.EngineTypes

/- The claims of 02 §2.6. -/

namespace Basis
open Godot

clause "2.6.1a" "bba3ea551175"
| "**无值结果**" : fact VoidNoParam VoidNoVariable VoidNoElement
| "以及 `Task[void]`" : principle "4.22" "an async function without a result has a task too, and its end can be looked at"

clause "2.6.1b" "c7a86da6813e"
| "**宿主通用域**" : fact IntoVariant VariantKeepsKind
| "不具备任意成员" : principle "7.233" "a member of our own classes is found by its name only where `@reflect` says so, and `pub` does not imply that (2.25)" unlike VariantMember
| "点号访问" : worded "find what the engine declares by its name when the program runs, and stop with an error if there is none" "func f(v: Variant) -> Variant:\n\treturn v.x" unlike VariantMember VariantNoMember
| "或隐式拆箱能力" : follows no_value_need from "3" unlike OutOfVariant

clause "2.6.1c" "0fa00dddc060"
| "**原生标量与数学值**" : fact Takes
| "`int`（有符号" : fact IntWraps
| "`float`（IEEE" : fact FloatIs64
| "`String`、" : fact Takes

clause "2.6.1d" "939f7500df9f"
| "**对象与场景引用**" : fact BelowBase DefaultBase
| "接口、" : principle "1.4" "interfaces are among what the community asked for"
| "`PackedScene[T]`（" : unreasoned "README, scope item 4, asks that what a scene makes is checked; the check could stand at `instantiate` as well. `@export var enemy: PackedScene[Enemy]`"
| "`T` 为非可空" : fact SceneMakesNode SceneRoot
| "及裸 `PackedScene`" : fact SceneIsResource
| "弱引用通过" : fact WeakRefs

clause "2.6.1e" "64ce0917e210"
| "**用户复合值**" : principle "4.13" "README, scope items 3 and 4: value semantics, and structs that are exported"
| "无载荷 `enum`" : fact EnumNumbers
| "带载荷 `enum`" : unreasoned "7.221 names it among the types and says not why it is one. `enum Shape { Dot, Circle(r: float) }`"

clause "2.6.1f" "27cc9c988370"
| "**内建代数类型**" : names

clause "2.6.1f1" "85b397aedf5d"
| "可空类型 `T?`" : principle "7.111" "said there, with any number of layers"

clause "2.6.1f2" "bafaaa585581"
| "结果类型 `Result" : unreasoned "7.221 names it among the types and says not why it is one. `func f() -> Result[int, String]`"

clause "2.6.1f3" "13e370ca8935"
| "任务终局 `Settled" : unreasoned "7.41 gives a task an end, and not a type for it. A `Result` with the reason as its error would do. `match await t.settled():`"
| "［当 `R = void`" : worded "`Finished()` with empty parentheses" "match await t.settled():\n\tFinished: pass\n\tCancelled(var why): pass"

clause "2.6.1f4" "09d3070fc55d"
| "内建错误与原因" : worded "`ConversionError` with the path of the bad part as a field of its own" "match int.try_from(v):\n\tErr(var e): print(e.message)"
| "`CancelReason`（" : worded "an open enum, so that a later reason breaks no `match`" "match why:\n\tCancelReason.REQUESTED: pass\n\tCancelReason.OWNER_FREED: pass\n\tCancelReason.AWAITED_FREED: pass"

clause "2.6.1g" "a28996159744"
| "**容器类型**" : names

clause "2.6.1g1" "15edc07658de"
| "参数化语言容器" : fact ArrayFixed DictFixed
| "其中语言字典" : names

clause "2.6.1g2" "439c89b5dae2"
| "裸原生容器视图" : fact Takes ArrayShared
| "裸字典保持" : principle "7.21" "it is the engine's container, shared and not made over"

clause "2.6.1g3" "80290a52edd2"
| "紧凑数组" : fact Takes

clause "2.6.1h" "a305b4ea607a"
| "**可调用、信号与并发句柄**" : unreasoned "a bare Callable promises nothing of its arguments. That a call through a value has to be checked before the program runs is what makes this type needed, and no principle says it. `func f(cb: func(int) -> String)`"
| "有签名的信号类型、" : unreasoned "the same for what a signal brings. `hit.connect(func(n: int): pass)`"
| "多参信号等待产生的只读记录类型" : unreasoned "why a record and no struct or array. `var got := await pair` for `signal pair(a: int, b: String)`"
| "协程任务句柄" : principle "7.42" "`t.detach()` stands there, so there is a `t`"
| "有签名的信号类型可从" : worded "a spelling `signal(int)` for the type" "func f(s: signal(int)) -> void: pass"
| "裸 `Signal` 不提供" : principle "3" "nothing says which signature it has"

clause "2.6.2" "ab6c08c458e7"
| "同型、名义子类型与保值上转" : principle "7.13" "what can be assigned, what keeps its value and what is common are three relations"

clause "2.6.2.1" "05f197d9554c"
| "**同型（Type Equality）**" : follows same_derived from "3"

clause "2.6.2.1a" "49cd17ecc0b8"
| "函数类型同型仅比较" : follows same_derived signature_iff from "3"
| "（不比较形参名" : follows same_derived from "3"

clause "2.6.2.1b" "f0b706a62132"
| "信号同型仅比较参数" : follows signal_fixed same_derived from "3"
| "（形参名表另行" : worded "the names are part of the type, so two signals with other names do not go into one array" "signal left(a: int, b: int)\nsignal right(x: int, y: int)\nfunc f(on: bool) -> void:\n\tvar s := left if on else right"

clause "2.6.2.1c" "fe3ddea79f31"
| "多参信号等待产生的只读记录" : pending "`var r := await left if on else await right` for two signals of one type with other names: the common record would have the names that `await (left if on else right)` gives it"

clause "2.6.2.2" "755bef9c9be1"
| "**名义子类型" : follows below_derived from "3" "4.22"
| "成员结构巧合" : fact NotBySameMembers

clause "2.6.2.2a" "ae42f2658c87"
| "类的 `extends` 链" : fact BelowBase
| "（含省略时的默认基类）" : fact DefaultBase
| "类的 `implements` 声明" : principle "1.4" "what an interface is for"
| "核验同组声明的履约" : principle "3.33" "declarations that rest on each other are solved together"
| "全部履约要求都须通过" : principle "3.35" "looking for facts does not change what is there, so no edge is dropped"

clause "2.6.2.2b" "c658de804928"
| "任何接口 `I ≤ Object`" : worded "an interface that a struct can meet too, which is then below nothing" "interface I: pass\nfunc f(i: I) -> Object:\n\treturn i"

clause "2.6.2.2c" "2bf30c18dc86"
| "场景根协变" : follows below_derived from "3" "4.22"
| "且任意 `PackedScene[S]" : fact SceneIsResource

clause "2.6.2.2d" "d65471e9966e"
| "开放类型参数可使用" : follows below_derived from "3"
| "除上述显式继承" : follows array_fixed dict_fixed from "3"

clause "2.6.2.3" "488501e597cd"
| "**保值上转" : follows keeps_derived from "3" "4.22"
| "上转不改变运行时值" : fact UpKeepsObject
| "或对象探活" : fact UpDoesNotLook

clause "2.6.2.3a" "15a0eb89a175"
| "若 `S ≤ T`" : follows keeps_derived below_derived from "3" "4.22"

clause "2.6.2.3b" "788b90cd6674"
| "同层协变构造" : follows keeps_derived inside_iff from "3" "4.22"

clause "2.6.2.3c" "0e3ca2ce65fa"
| "函数签名替换" : follows keeps_derived signature_iff from "3" "4.22"

clause "2.6.2.3d" "5924462815f0"
| "`void` 仅满足" : follows void_alone from "3"
| "可写参数化容器 `Array[T]`" : follows keeps_derived array_fixed dict_fixed from "3"
| "及其他参数化类型" : pending "a record and a struct are values: nobody writes into one through another name. `func f(p: Pair[Node2D, int]) -> Pair[Node, int]: return p` would give the same pair. For a record `record_could` proves it. For a struct it goes only where no field has the type in an array or as a parameter"

clause "2.6.3.1" "49e4c797f119"
| "**函数签名覆盖判据" : follows signature_iff from "3" "4.22"
| "> **关键约束**" : follows signature_iff from "3"
| "方法接替方法时" : names
| "所以 `func() -> int`" : principle "7.13" "a function value can only be called, and a function that wraps it would be another one (7.131)"
| "`async func f() -> int`" : fact OverPairs
| "`func show(x: float)`" : follows signature_iff from "3"
| "`async func make() -> Node2D`" : follows signature_iff inside_iff from "3" "4.22"

clause "2.6.3.1a" "2c82a7d10de2"
| "**同步性一致**" : follows signature_iff from "3"

clause "2.6.3.1b" "53434f3b17bb"
| "**实参个数覆盖**" : fact OverMoreOptional OverMoreRequired OverLessOptional OverMoreRest
| "`F` 可在末尾" : fact OverOwnDefault OverMoreOptional

clause "2.6.3.1c" "f5c7ba49f3c3"
| "**参数逆变、结果协变" : fact OverResultDown OverResultUp OverParamUp OverParamDown
| "（含固定前缀" : follows signature_iff from "3"
| "且返回/完成类型" : follows signature_iff from "3" "4.22"

clause "2.6.3.1d" "0f50486e2fd2"
| "**泛型方法覆盖**" : follows generic_stands from "3"
| "个数必须相同" : worded "the override may have fewer, and leaves out what it does not use" "class C:\n\tfunc m[T](x: T) -> void: pass\nclass D extends C:\n\tfunc m(x: Variant) -> void: pass"
| "必须能在 `G`" : follows generic_stands from "3"

clause "2.6.3.2" "c3cdf906a2f0"
| "**类方法覆盖规则**" : names

clause "2.6.3.2a" "3b5be8ee0e14"
| "实例方法（以及" : fact OverParamUp OverOwnDefault
| "静态方法可按同名" : fact StaticByClass StaticFitsResult StaticFitsParams StaticVariant
| "两种不能互相覆盖" : fact OverByStatic StaticByInstance
| "字段、属性、信号" : fact OverField OverSignal
| "及引擎非虚原生方法" : fact OverNative

clause "2.6.3.2b" "9431a6408327"
| "若同一方法" : principle "3.1" "each one by itself does not give all of them together"

clause "2.6.3.2c" "d88bd2115e29"
| "覆盖引擎虚函数时，还必须为同步函数" : principle "7.221" "an async function has no form at the host"
| "能接收宿主传入" : fact OverHookMore OverHookNarrow
| "并交出符合宿主协议" : fact OverHookResult
| "例如 `_iter_get" : principle "4.22" "whatever it gives is what the loop takes"

clause "2.6.3.2d" "b86a51998463"
| "**宿主看到同一个值的赋值**" : follows stands_derived from "4.231" "3"
| "实现接口方法或" : principle "4.22" "an interface is asked for as a class above is"
| "充当具名访问器时" : fact OverSetter
| "也就是两边都有原生表示" : pending "`func m(x: Hit?)` over `func m(x: Hit)` for a struct `Hit`: the entry could put the layer around it as well, and there is no value at the host to go by"
| "并且跨界载体的种类相同" : follows enters_kind from "4.231"
| "或者目标是 `Variant`" : follows enters_variant from "4.231"
| "例如 `func g(x: Variant)" : fact OverPairs OverEnum OverArray
| "`int` 和 `float`、" : fact OverPairs
| "经 `G` 调用时" : fact OverParamVariant OverResultVariant OverEnum OverArray OverHook
| "所以 `Task[int]`" : principle "7.13" "said there of `Task[int]` and `Task[float]`"

clause "2.6.3.2e" "ac1e1854fde3"
| "**静态方法的选取**" : fact StaticByClass
| "写在值后面时" : fact StaticByObject
| "取作函数值也一样" : fact StaticAsValue
| "对象须有效" : fact StaticOfFreed
| "里的裸名等同 `self.make()`" : fact StaticByObject
| "（含其中的闭包）" : worded "in a closure, go by the class that it is written in" "class C:\n\tstatic func make() -> int: return 1\n\tfunc later() -> func() -> int:\n\t\treturn func(): return make()" unlike StaticInClosure
| "静态方法里的裸名" : fact StaticByClass

clause "2.6.3.3" "5048e79c40d7"
| "**基类直接调用" : names

clause "2.6.3.3a" "cec4079e2cb4"
| "`super` 仅允许" : fact SuperBySource SuperInLambda
| "静态方法、内联访问器" : fact SuperInStatic
| "`struct` 方法内禁用" : principle "4.21" "a struct has no base, so there is nothing that it could mean"
| "且**禁止将 `super`" : fact SuperNoValue SuperNoField

clause "2.6.3.3b" "4e3a7e1b21e0"
| "查找起点静态固定" : fact SuperBySource
| "沿继承链向上" : fact SuperBySource SuperToStatic
| "静态方法中只能" : fact SuperNoInstance
| "（基类 `_init`" : unreasoned "GDScript takes `super._init()` in any method (SuperInit). That an object is not initialized twice is said nowhere as a principle. `func reset(): super._init()`"
| "核验当前位置的" : principle "7.231" "`pub` holds for what stands in the source"
| "目标若为无函数体" : fact SuperHook SuperAbstract

clause "2.6.3.3c" "cc1f631609f6"
| "运行期以当前同一接收者" : fact SuperBySource SuperStaysVirtual

clause "2.6.3.4" "2d8de1623f66"
| "**接口属性与信号履约**" : names

clause "2.6.3.4a" "f164ee9c18e2"
| "类实现接口成员" : principle "7.231" "who has the interface may use the member, and `pub` says who may"
| "（可来自本类声明" : principle "4.22" "an inherited member is a member"

clause "2.6.3.4b" "7d0daa9d72ba"
| "`@readonly var x: T`" : follows property_derived from "3" "4.22"
| "可写 `var x: T`" : follows property_derived from "3" "4.22"
| "脚本声明的属性读写同型" : follows property_derived from "3"
| "引擎属性的读写类型" : names

clause "2.6.3.4c" "756af3c8ab50"
| "`signal s(...)`" : follows property_derived signal_fixed from "3"

end Basis
