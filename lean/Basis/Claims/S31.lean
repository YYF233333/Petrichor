import Basis.Convert
import Basis.Construct
import Basis.Whole
import Basis.Stands
import Basis.Test
import Basis.EngineConvert
import Basis.EngineTypes

/- The claims of 03 §3.1. -/

namespace Basis
open Godot

clause "3.1.1" "5ab5d5cd0295"
| "隐式赋值转换（" : follows conv_meant from "A2.1" "A2.3" "A1.2" "A4.1"
| "变量初始化、赋值" : principle "A3.6" "one rule for every place that has a type"
| "（**不搜索多步隐式转换链**" : follows no_chain from "A1.2"
| "静态结果为 `void`" : fact NothingAlone
| "如 `-> void` 调用" : principle "A3.2" "the type says that there is no value, and `null` would be one" unlike AwaitNothing
| "或在结果类型已定为" : fact NothingFromNothing unlike NothingFromAwait
| "**严禁作为变量初值" : fact NothingToVariable NothingToArgument NothingToItem
| "或参与 `common(G)`" : follows void_converts from "A6.1"
| "`return e` 的 `e` 为 `void`" : fact NothingFromNothing
| "函数的结果类型由标注" : fact NothingFromInherited
| "都没有时" : fact NothingToReturn

clause "3.1.1.1" "de4624bf6036"
| "**保值上转**" : follows keeps_derived from "A6.1" "A2.3"
| "直接保留原值" : fact UpKeepsObject UpDoesNotLook
| "不探活对象" : principle "A3.2" "a reference stays what it was when its object is gone" unlike UpLooksAtArgument UpLooksAtField

clause "3.1.1.2" "27602545de23"
| "**拓宽与文本互转**" : names

clause "3.1.1.2a" "96a0fc8da2ee"
| "`int → float`" : follows table_derived from "A1.2" "A4.1"
| "整数向量/整数矩形到" : choice rounds
| "按 IEEE 754" : fact RoundsToEven

clause "3.1.1.2b" "01f2d7e2247b"
| "无载荷枚举 `E → int`" : fact EnumToNumber
| "或 `E → float`" : follows enum_goes from "A3.6"
| "反向从整数到枚举" : follows no_case from "A3.2" unlike NumberToEnum
| "必须显式写 `E(n)`" : given spelling unlike EnumNotCalled

clause "3.1.1.2c" "a0fa8a46001b"
| "`String ↔ StringName`" : follows table_derived from "A1.2" "A4.1"
| "、`String ↔ NodePath`" : choice tidies
| "可隐式按文本互转" : fact TextToText
| "`String` 与 `NodePath` 之间" : choice tidies
| "宿主交来的 `NodePath`" : fact PathOfBytes
| "但 **`StringName`" : follows no_chain from "A1.2"

clause "3.1.1.2d" "c31b75cca30d"
| "`Basis → Transform3D`" : follows table_derived from "A1.2" "A4.1"
| "（原点为零）" : fact TransformWiden
| "不同的值转换后" : assumed Kept
| "反向均禁止隐式转换" : follows table_derived from "A1.2" "A4.1"  unlike BackTaken

clause "3.1.1.2e" "0b0906d1cd06"
| "`bool` 与数之间没有" : choice truthsApart unlike BoolToNumber
| "转成数写 `int(b)`" : fact NumberOfBool
| "转成 `bool` 写" : follows table_derived from "A4.1" unlike BackTaken
| "GDScript 会自动转换" : fact BoolToNumber
| "这里报编译错误" : choice truthsApart unlike BoolToNumber

clause "3.1.1.3" "4aebe2bd4954"
| "**可空层对齐" : names
| "`T?` 的可空层数是" : names
| "`Variant` 自带一层" : follows equal_by_form layer_counts from "A3.6" "A4.1"
| "`Variant` 并不因此成为" : principle "A3.3" "what form a value has does not say what its type can do, and a `Variant` is looked at before it is used"

clause "3.1.1.3a" "72d4fa033139"
| "设源类型有 $n$ 层" : follows no_layer_less from "A4.1"
| "保留源值现有的" : follows inside_unique from "A6.1" "A4.1"
| "仅当 $n$ 层全存在" : follows inside_unique from "A6.1" "A4.1"
| "最后在最外侧补包" : follows wrap_unique from "A6.1" "A4.1"
| "目标的最内层是" : names

clause "3.1.1.3b" "a70a3c54917b"
| "*例*：值为 `None`" : follows wrap_unique from "A6.1" "A4.1"
| "而字面量 `None`" : worded "the literal `None` is the innermost empty layer, as the empty `int?` is" "func f() -> int??:\n\treturn None"
| "值为 `NIL` 的" : follows wrap_unique from "A6.1" "A4.1"
| "值为 `None` 的 `int?` 赋给 `Variant?`" : follows layer_counts from "A3.6" "A4.1"
| "`int??`（$n=2$）赋给" : follows inside_unique from "A6.1" "A4.1"
| "`Variant?`（$n=2$）**不能**" : follows variant_does_not from "A4.1"

clause "3.1.1.3c" "e2d298fb9f8e"
| "目标没有可空层时" : follows no_layer_less no_value_need from "A6.1" "A4.1"
| "交给裸 `Variant`" : names

clause "3.1.1.3d" "b1f8320652de"
| "**开放泛型形参的可空赋值分派**" : follows wrap_unique from "A6.1" "A4.1"
| "当 `X` 受 §6.1.1" : names
| "`X ⇒ Variant?` 对一切" : follows open_needs_no_type from "A6.1"
| "源是 `X?` 或更深" : follows open_needs_the_type from "A6.1"
| "目标须容得下" : follows no_layer_less from "A4.1"
| "`X` 有类或接口上界" : follows below_derived from "A6.1"

clause "3.1.1.4" "2d985483b888"
| "**`Result` 与 `Settled`" : follows sides_unique sides_iff from "A6.1" "A2.3"
| "`Settled[T1] ⇒ Settled[T2]`" : follows sides_unique sides_iff from "A6.1" "A2.3"
| "`Cancelled` 原样保留" : follows sides_unique from "A6.1"
| "运行期仅对实际命中" : follows sides_unique from "A6.1"
| "第 2 点只转换" : principle "A4.1" "said there"
| "要转换就取出来再装" : principle "A3.6" "a value that is taken out is assigned as any other"
| "`Task`、" : principle "A3.4" "said there of a `Task[int]`"
| "函数值与" : principle "A4.1" "another function would be made, and `disconnect` and `==` tell it from the first one"
| "可写参数化容器" : follows array_fixed dict_fixed from "A6.1"

clause "3.1.1.5" "378599fe0d55"
| "**跨界原生目标**" : principle "A5.2" "said there"
| "`T? → Variant` 仅在" : follows nullable_crosses from "A4.1"
| "故 `Variant?` 不可" : follows variant_does_not from "A4.1"
| "交给裸 `Array`、" : fact ArrayToBare ArrayShared FunctionToBare
| "只接受各自对应的" : principle "A4.1" "`Array` of a packed one is another array" unlike Copies
| "例如整数不能" : fact IntToArray
| "含用户结构体的" : principle "A4.1" "each item would have to be encoded, into another array"
| "没有原生表示的 `Array[int?]`" : worded "按 §6.1.1e 的另一方案，以通用标签共享 Array[int?]，每次按 int? 读取时核验。按所选约定这里只能显式编码，改编码数组不改 xs。" "@reflect func f() -> void:\n\tvar xs: Array[int?] = [1, None]\n\tvar a := Array(xs)\n\ta.append(3)\n\tprint(xs.size(), \" \", a.size())"

clause "3.1.2a" "cbcde0cc11d3"
| "`T(e)`：" : fact IntOf
| "`x` 能赋给目标类型时" : follows written_is_assigned from "A3.6"  unlike PathToNumber
| "`b` 为 `bool` 时" : fact NumberOfBool
| "`int(f)` 对浮点" : fact IntOf
| "交付前核验结果有限" : principle "A7.2" "the engine casts it in C++, where this is undefined" unlike IntOfNone
| "`E(n)` 核验封闭枚举" : principle "A3.2" "a value of `E` is one of its cases"
| "原生数学值构造" : fact Constructs
| "类和接口没有这种写法" : follows no_class from "A1.2"
| "`Node(x)` 报编译错误" : fact ClassNotCalled
| "结构体只能按字段名" : worded "by position too, as an engine type" "struct P:\n\tvar x: int\nfunc f() -> P:\n\treturn P(1)"

clause "3.1.2b" "1d4c543d21ef"
| "`int(s)` 与 `float(s)`" : fact IntOf
| "读不出数字时得" : fact IntOf
| "例如 `int(\"abc\")`" : fact IntOf

clause "3.1.2c" "ca74dc936308"
| "`T(v)` 的 `v`" : fact IntOfVariant
| "`T` 为 `int`、" : fact IntOfVariant OfVariant  unlike HandlesOfVariant
| "没有相应构造就报" : fact IntOfNull IntOfVector

clause "3.1.2d" "5d4a26695b45"
| "**换容器种类**" : fact ArrayOfPacked PackedOfArray
| "各项依次放进" : fact ArrayOfPacked PackedOfArray

clause "3.1.2e" "9e159dd82869"
| "**数据编码**" : principle "A5.2" "what has no form at the host does not cross by itself, so it is written" unlike VariantNotCalled
| "编码不换容器种类" : principle "A3.6" "it is the value that the assignment would put there (`PackedInVariant`)"

clause "3.1.2f" "84b6dd825c34"
| "`Array(e)` 属于" : worded "go by what is in it when the program runs, for every `e`" "func f(xs: Array[int?]) -> Array:\n\treturn Array(xs)"
| "因此 `v` 装着" : fact ArrayOfVariant ArrayOfVariantPacked

clause "3.1.2g" "c1e62fbbb9ce"
| "`T.try_from(v)`" : worded "a `T?`, without the reason" "func f(v: Variant) -> void:\n\tprint(int.try_from(v))"

clause "3.1.3" "301b28568b7f"
| "视图测试与安全转型" : pending "`func f(v: Variant) -> bool: return v is int?` would be true for `null` and for an int"
| "或带有类或接口上界" : follows below_derived from "A6.1"
| "后者按本次代入的类型" : principle "A6.1" "the type put in is known where the call is"
| "（`is not` 为" : fact IsNot
| "`is_instance_of(v, T)` 当" : principle "A3.6" "one question, whichever way it is written" unlike InstanceOfName InstanceOfNever
| "当第二参数为运行期" : fact IsInstanceOf InstanceOfScript unlike InstanceOfScriptFreed
| "（单写的泛型类名也算" : names
| "或引擎 `TYPE_*`" : fact IsInstanceOf
| "其中 `TYPE_*`" : fact KindOfFreed EmptyObjectKind
| "检测宿主对象当前" : fact KindOfFreed
| "| 源类型 `S`" : names

clause "3.1.3a" "4fd3839f3632"
| "| `S` 无可空外层" : follows keeps_derived from "A6.1"
| "恒为 `true`" : follows keeps_derived from "A6.1" unlike SureUntilUnscripted
| "（不探活）" : principle "A3.2" "a reference stays what it was when its object is gone" unlike SureOfFreed
| "| 类型为 **`T`**" : follows cast_type from "A6.1"
| "原样保留句柄" : principle "A3.2" "the same" unlike AsOfFreed

clause "3.1.3b" "bfaba1abc82c"
| "| `S` 含一层" : principle "A3.2" "each layer says that there may be nothing. For one layer GDScript does the same (`IsNullFalse`), and it has no more"
| "全非空再测" : follows keeps_derived from "A6.1"
| "| 类型为 **`T?`**" : follows cast_nullable from "A3.2"
| "若 `U ⊑ T`" : follows keeps_derived from "A6.1"

clause "3.1.3c" "1fc972afb70b"
| "| 需动态获取新视图" : fact IsByClass IsByKind unlike AsLeavesLabel
| "| 类型为 **`T?`**" : follows cast_type no_value_need from "A6.1" "A3.2"
| "普通不符（" : principle "A3.2" "what is not there is `None`" unlike IsOnFreed AsOnOther  AsLeavesLabel LabelToVariable

clause "3.1.3.1" "bfeed59e600f"
| "**无视图关系报编译错误**" : pending "Godot refuses it today (`IsNeverValue`, `IsNeverClass`), and two pull requests make it `false` or a warning (godot#125966, godot#83559). Refused, no code changes its meaning whichever way that goes. The lead has decided so, and principle A1.3 will say it"
| "`is` / `as` 不做数值舍入" : principle "A3.1" "to see a value under another type and to make another value vary apart, and `T(x)` is there for the second" unlike AsConverts  TextAs
| "整数转用户枚举" : principle "A3.1" "the same, and `E(n)` makes it" unlike NumberAsEnum  AsLetsBy
| "或容器逐项复制" : principle "A3.1" "the same, and `Array(p)` makes it" unlike AsCopies
| "`Variant` 只能直接" : principle "A3.1" "what is in it is looked at and not made over. The migration has to write `float(v)` for `v as float`" unlike AsInVariant
| "已定型可写容器" : follows array_fixed dict_fixed from "A6.1" unlike AsLeavesLabel  AsLetsBy
| "对对象与接口" : follows bases_derived from "A6.1"
| "允许试探不要求" : principle "A2.3" "what the test means is settled without such a class: it gives false"

clause "3.1.3.1a" "20c8eb6f3044"
| "**基底**" : follows bases_derived from "A6.1"
| "场景根另按" : follows bases_derived below_derived from "A6.1"
| "接口本身不占用" : follows interface_free from "A6.1"

clause "3.1.3.1b" "358fed0dbc3a"
| "**同名要求**" : principle "A6.1" "one object has one member for a name, so both must be content with it. That the text finds every such pair and no other is shown only for bases (`bases_derived`) and for a type below the other (`Types.compatible_of_sub`)"
| "引擎原生类不提同名要求" : fact ScriptOnDerivedIs
| "脚本成员与原生成员" : principle "A6.1" "`b: Button` says that `b.text` is a String" unlike MemberOfScript
| "例如 `class MyCtrl" : follows bases_derived from "A6.1" "A2.3" unlike ScriptOnDerived  AsOnDerivedUp
| "比较时计入继承项" : principle "A6.1" "the object has it, wherever it is declared"
| "种类不同则互斥" : principle "A6.1" "one name is a method or a field"
| "不可覆盖的固定成员" : principle "A6.1" "nothing below can give another"
| "信号须参数同型" : follows signal_fixed from "A6.1"
| "可写属性须同型" : follows property_derived from "A6.1"
| "全为只读属性时" : follows property_derived from "A6.1"

clause "3.1.3.1c" "18b28cbceb4a"
| "**可覆盖方法**" : principle "A6.1" "one method has to serve both"
| "同步性须一致" : follows signature_iff from "A6.1"
| "方法类型参数按" : follows generic_stands from "A6.1"
| "对齐后的类型参数只取" : principle "A6.1" "what only one side promises, the method cannot use for the other"
| "一个实现须能逐一" : follows one_for_all from "A6.1" "A2.3"
| "取覆盖各调用域" : follows accepts_between from "A6.1"
| "每个位置单独判断" : follows one_for_all from "A2.3"
| "不计最外的可空层" : principle "A1.2" "a layer more is an assignment. Where the type inside does not cross there is none, and the test is allowed all the same and never true"
| "参数可取公共保值" : follows one_for_all from "A2.3"
| "结果可取公共保值" : follows one_for_all from "A2.3"
| "`Variant` 和引擎自有类型" : follows one_for_all from "A2.3"
| "检查完各固定前缀后" : follows one_decided from "A6.1"
| "例如 `f()` 和" : follows signature_iff from "A6.1"

clause "3.1.3.1d" "eb901a1c3dcc"
| "**保值上下界**" : follows inside_iff from "A6.1"
| "对象的上界可取" : follows below_derived from "A6.1"
| "求对象下界只查" : principle "A1.2" "where it is not sure, the test is allowed: it can only give false. The text looks at bases and not into members again"
| "同层协变构造逐载荷" : follows inside_iff from "A6.1"
| "不变位置须同型" : follows array_fixed dict_fixed void_alone from "A6.1"
| "普通赋值转换不参与" : principle "A3.4" "a conversion makes another value, and a view is the same one"

clause "3.1.3.1e" "3e30a1e23db7"
| "**函数上下界**" : follows signature_iff from "A6.1"
| "求下界时用上述" : follows signature_iff from "A6.1"
| "求上界时各调用域" : follows signature_iff from "A6.1"
| "例如 `func(int" : follows signature_iff from "A6.1" "A2.3"

clause "3.1.3.2" "64c868e073e3"
| "**原生类与脚本绑定分离**" : fact ScriptOnDerivedIs
| "例如 `class MyCtrl" : follows bases_derived from "A6.1" "A2.3" unlike AsOnDerived  AsOnDerivedUp

clause "3.1.3.2a" "ba90a39965f6"
| "从已持有的脚本/接口引用" : worded "go by the script that the object has now" "func f(x: Damageable) -> bool:\n\treturn x is Enemy" unlike BoundAgain

clause "3.1.3.2b" "9127f19e36b1"
| "从原生对象类型" : principle "A6.3" "nothing is known of the script, so it is looked at now"

clause "3.1.3.3" "79649546e6c2"
| "**裸容器与裸场景取参数化视图**" : names

clause "3.1.3.3a" "72c278da3176"
| "**已有访问资格**" : names
| "`is` / `as` 写出的" : principle "A6.3" "who asks cannot vouch"
| "已有保值上转依据" : follows keeps_derived from "A6.1"

clause "3.1.3.3b" "9145f1473129"
| "交给裸 `Array`" : fact LabelStays
| "即使只赋给语言内" : principle "A6.2" "through the bare name others can write what the label allows"
| "不得凭存储身份" : principle "A3.3" "the same storage is not the same type"

clause "3.1.3.3c" "f525ebd0820b"
| "从裸 `Array` /" : principle "A6.1" "a view with a type promises what is in it" unlike AsLeavesLabel
| "或由实际原生定型" : fact LabelNeeded LabelShows LabelExact
| "两种情形均须当场" : principle "A6.3" "what is in it now is known only by looking"

clause "3.1.3.3d" "40071c7456c2"
| "按 §6.1.2 的定型规则" : principle "A6.3" "the label is the proof, and it has to say what is claimed"
| "底层还须能无损承接" : follows array_fixed from "A6.1"  unlike AsLetsBy
| "例如整数标签" : fact LabelOfEnum  unlike AsLetsBy
| "仅凭外层的数组标签" : fact LabelOneLevel

clause "3.1.3.3e" "7a0d2dc837d0"
| "例如从 `v: Variant`" : fact LabelExact
| "`Node` 标签证明有值时" : fact LabelExact unlike LabelAfterScript
| "非空要求与对象存活" : principle "A6.1" "the label says nothing of either" unlike LabelHoldsNull  LabelAfterScript
| "若数组含 `NIL`" : follows no_value_need from "A6.1"
| "已取到 `Array[Node]`" : principle "A6.2" "others can write into it, so each read is checked"

clause "3.1.3.3f" "7b617ba52c76"
| "通用标签满足" : follows array_fixed from "A6.1" unlike LabelVariant
| "`Array[int?]` 与" : names
| "不是任何原生容器的视图" : principle "A3.1" "按 §6.1.1e 选定的表示，取得这两种数组要另建容器。as 只取已有视图，不执行 §6.4.1 的解码。"
| "需要时改用" : names

clause "3.1.3.3g" "28fe3d90efcb"
| "从裸 `PackedScene`" : principle "A6.3" "looked at now, for what stands in the scene now"
| "空场景无根节点" : follows no_value_need from "A6.1"

clause "3.1.3.3h" "a6618b1be6bd"
| "裸 `Callable` 与" : principle "A6.1" "nothing says which signature it has"
| "取得有签名的同步" : principle "A6.3" "only what was handed over with a signature has one"
| "仅凭参数个数" : principle "A6.1" "one call that went well says nothing of the next"
| "目标签名有没有可能" : principle "A1.2" "the test is allowed and gives false"
| "取得有签名的信号视图" : principle "A6.3" "the source and its declaration are the proof"
| "新取脚本信号还须" : principle "A3.5" "the source is asked for the signal by its name"

end Basis
