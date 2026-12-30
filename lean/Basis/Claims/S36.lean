import Basis.Able
import Basis.Convert
import Basis.EngineAble
import Basis.EngineOps
import Basis.EngineConvert

/- The claims of 03 §3.6.1 and §3.6.2. -/

namespace Basis
open Godot

clause "3.6.1" "1e43be4c71f0"
| "递归类型的能力不动点" : follows has_largest from "A6.1" "A2.3"
| "形参位置按绑定声明" : principle "A3.1" "the parameters of two declarations vary apart, whatever they are called"
| "| 能力 | 直接要求 |" : names
| "例如 `enum Chain[X]" : follows chain_ordered from "A2.3"
| "若将尾部换成" : follows grow_never from "A6.1"

clause "3.6.1a" "b463cef22a61"
| "| 类型默认值 |" : principle "A3.2" "a variable that says `Node` holds one, and one of an enum has one of its cases (§2.2)" unlike NoDefaultRead
| "结构体只查每个字段" : principle "A2.3" "`S()` has a meaning as soon as each field says its own, whatever the type of the field has"

clause "3.6.1b" "9253004d0928"
| "| 同型值排序 |" : names
| "结构体、记录和带载荷" : worded "none of the three has an order" "struct P:\n\tvar x: int\nfunc f(a: P, b: P) -> bool:\n\treturn a < b"
| "序列检查元素" : principle "A2.3" "items that have an order give their sequence one" unlike OrderTyped OrderPacked OrderPackedText
| "选项与结果检查各载荷" : worded "neither has an order" "func f(a: int?, b: int?) -> bool:\n\treturn a < b"
| "无载荷分支不添要求" : principle "A2.1" "there is nothing in it to ask of"
| "`Task` 等没有顺序" : principle "A2.1" "nothing says which of two tasks comes first"

clause "3.6.1c" "22fb1af2ab49"
| "| 宿主原生表示 `native` |" : names
| "`U?` 要求 `native(U)`" : follows nullable_crosses from "A4.1"
| "参数化容器要求各子位置" : principle "A5.2" "宿主能单独读写任一层的元素、键和值，内层也须有原生表示。"
| "且能原样共享" : worded "按 §6.1.1e 的另一方案，单层可空位置没有合用的对象标签时改用通用标签，入口和读取时再验。所选约定使 int? 有原生表示而 Array[int?] 没有。" "@reflect func f() -> void:\n\tvar xs: Array[int?] = [1, None]\n\tvar a := Array(xs)\n\ta.append(3)\n\tprint(xs.size(), \" \", a.size())"
| "字典还要求 `keyDomain(K)`" : names
| "结构体、带载荷枚举和" : worded "对具备 data 的结构体、带载荷枚举和 Result，自动交出 Variant(x) 编出的字典。§6.1.1 把生成字段表或分支表留给显式编码。" "struct P:\n\tvar x: int\n@reflect func f() -> void:\n\tvar p := P(x = 1)\n\tvar d := Dictionary.try_from(Variant(p)).unwrap()\n\td[\"x\"] = 2\n\tprint(p.x, \" \", d[\"x\"])"

clause "3.6.1d" "c85c79ca92b7"
| "| 显式数据编解码 `data` |" : names
| "选项、数组、字典检查" : principle "A6.1" "all that is in it is encoded"
| "结构体、带载荷枚举、" : principle "A6.1" "the same"
| "包括当前未选中的分支" : principle "A6.1" "the type does not say which case a value is"
| "同步函数和有签名信号" : principle "A5.2" "they cross as they are, and nothing else is written of them"

clause "3.6.1e" "925f69c3d16f"
| "| 共享键域 `keyDomain` |" : names
| "实存条目与语言键须" : principle "A5.3" "the host has the same dictionary, so both have to find the same entries"  unlike VariantKeyed
| "共享不得破坏冻结保护" : principle "A6.1" "a key that changes in place is not found again"  unlike KeyChanged
| "复合键还须检查" : principle "A6.1" "one key in it that the two sides compare otherwise is enough"

clause "3.6.1.1" "6fce173e6c6d"
| "先按最外层形状" : follows two_can_be_empty from "A3.2"
| "在可编码类型中，只有" : follows two_can_be_empty from "A3.2"
| "形参尚未代入时" : follows open_proves_nothing from "A6.1"

clause "3.6.1.2" "c41c87cddab5"
| "**从空要求集出发**" : follows has_largest from "A2.3"
| "若 `F` 对能力 `P`" : follows checked_once from "A6.1"
| "各项要求取并" : principle "A6.1" "each by itself does not give all of them together"
| "对固定协议" : follows capability_decided from "A6.1"

clause "3.6.1.3" "39fe041a316f"
| "调用处须逐项证明" : follows checked_once from "A6.1"
| "每项能力由一项约束" : follows bounds_apart from "A6.1"
| "`Native` 也证明" : follows capability_implies from "A6.1"
| "不从几项约束合起来" : principle "A3.1" "neither bound says that `T` has no empty value. It holds of the types that there are (`key_and_order`), and one more type could change that"
| "类型有表示方案仍须" : names

clause "3.6.2" "d13ba9f3ba8d"
| "有限值形状判定" : follows finite_derived from "A6.1"
| "从“假”出发" : follows finite_derived from "A6.1"
| "单纯声明类型" : principle "A2.2" "a type without a value does no harm until one is to be made"
| "**但在任何新建完整值" : principle "A2.2" "the construction would have no end"
| "必须核验本次实际选中" : follows side_needed from "A6.1"
| "泛型体可以按 `X: Default`" : follows default_builds_nothing from "A6.1"
| "这个实参含有别的类型参数时" : principle "A6.1" "a type that meets one of these bounds has a value that can be made (`Types.Satisfies.builds`), and one that is only ordered need not (`SpecAudit.ord_builds_nothing`)"
| "泛型体内的其他构造点" : principle "A6.1" "the value in hand has been made"

end Basis
