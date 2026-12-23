import Basis.Able
import Basis.Convert
import Basis.EngineAble
import Basis.EngineOps
import Basis.EngineConvert

/- The claims of 03 §3.6.1 and §3.6.2. -/

namespace Basis
open Godot

clause "3.6.1" "1e43be4c71f0"
| "递归类型的能力不动点" : follows has_largest from "3" "4.22"
| "形参位置按绑定声明" : principle "2.1" "the parameters of two declarations vary apart, whatever they are called"
| "| 能力 | 直接要求 |" : names
| "例如 `enum Chain[X]" : follows chain_ordered from "4.22"
| "若将尾部换成" : follows grow_never from "3"

clause "3.6.1a" "b463cef22a61"
| "| 类型默认值 |" : principle "2.31" "a variable that says `Node` holds one, and one of an enum has one of its cases (§2.2)" unlike NoDefaultRead
| "结构体只查每个字段" : principle "4.22" "`S()` has a meaning as soon as each field says its own, whatever the type of the field has"

clause "3.6.1b" "9253004d0928"
| "| 同型值排序 |" : names
| "结构体、记录和带载荷" : worded "none of the three has an order" "struct P:\n\tvar x: int\nfunc f(a: P, b: P) -> bool:\n\treturn a < b"
| "序列检查元素" : principle "4.22" "items that have an order give their sequence one" unlike OrderTyped OrderPacked OrderPackedText
| "选项与结果检查各载荷" : worded "neither has an order" "func f(a: int?, b: int?) -> bool:\n\treturn a < b"
| "无载荷分支不添要求" : principle "4.2" "there is nothing in it to ask of"
| "`Task` 等没有顺序" : principle "4.2" "nothing says which of two tasks comes first"

clause "3.6.1c" "22fb1af2ab49"
| "| 宿主原生表示 `native` |" : names
| "`U?` 要求 `native(U)`" : follows nullable_crosses from "7.131"
| "参数化容器要求各子位置" : principle "7.21" "the host has the same container, and its label has no room for what else `T` allows (`NullAmongInts`, `NullInDictionary`)"
| "字典还要求 `keyDomain(K)`" : names
| "结构体、带载荷枚举和" : worded "cross as the dictionary that `Variant(p)` gives" "struct P:\n\tvar x: int\nfunc f(p: P) -> Variant:\n\treturn p"

clause "3.6.1d" "c85c79ca92b7"
| "| 显式数据编解码 `data` |" : names
| "选项、数组、字典检查" : principle "3" "all that is in it is encoded"
| "结构体、带载荷枚举、" : principle "3" "the same"
| "包括当前未选中的分支" : principle "3" "the type does not say which case a value is"
| "同步函数和有签名信号" : principle "7.22" "they cross as they are, and nothing else is written of them"

clause "3.6.1e" "925f69c3d16f"
| "| 共享键域 `keyDomain` |" : names
| "实存条目与语言键须" : principle "7.21" "the host has the same dictionary, so both have to find the same entries"  unlike VariantKeyed
| "共享不得破坏冻结保护" : principle "3" "a key that changes in place is not found again"  unlike KeyChanged
| "复合键还须检查" : principle "3" "one key in it that the two sides compare otherwise is enough"

clause "3.6.1.1" "6fce173e6c6d"
| "先按最外层形状" : follows two_can_be_empty from "7.111"
| "在可编码类型中，只有" : follows two_can_be_empty from "7.111"
| "形参尚未代入时" : follows open_proves_nothing from "3"

clause "3.6.1.2" "c41c87cddab5"
| "**从空要求集出发**" : follows has_largest from "4.22"
| "若 `F` 对能力 `P`" : follows checked_once from "3"
| "各项要求取并" : principle "3.1" "each by itself does not give all of them together"
| "对固定协议" : follows capability_decided from "3"

clause "3.6.1.3" "39fe041a316f"
| "调用处须逐项证明" : follows checked_once from "3"
| "每项能力由一项约束" : follows bounds_apart from "3"
| "`Native` 也证明" : follows capability_implies from "3"
| "不从几项约束合起来" : principle "2.2" "neither bound says that `T` has no empty value. It holds of the types that there are (`key_and_order`), and one more type could change that"
| "类型有表示方案仍须" : names

clause "3.6.2" "d13ba9f3ba8d"
| "有限值形状判定" : follows finite_derived from "3"
| "从“假”出发" : follows finite_derived from "3"
| "单纯声明类型" : principle "4.21" "a type without a value does no harm until one is to be made"
| "**但在任何新建完整值" : principle "4.21" "the construction would have no end"
| "必须核验本次实际选中" : follows side_needed from "3"
| "泛型体可以按 `X: Default`" : follows default_builds_nothing from "3"
| "这个实参含有别的类型参数时" : principle "3" "a type that meets one of these bounds has a value that can be made (`Types.Satisfies.builds`), and one that is only ordered need not (`SpecAudit.ord_builds_nothing`)"
| "泛型体内的其他构造点" : principle "3" "the value in hand has been made"

end Basis
