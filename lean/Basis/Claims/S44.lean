import Basis.Keys
import Basis.Syntax
import Basis.Convert
import Basis.EngineOps
import Basis.EngineConvert
import Basis.EngineTypes
import Basis.EngineAble
import Basis.EngineKeys

namespace Basis
open Godot

clause "4.4.1a" "35984d50de1b"
| "`int` 为 64 位补码" : fact IntWraps IntEdges Bits
| "`MIN_INT / -1`" : fact IntEdges
| "除数为 `0`" : fact DividedByZero RemainderByZero
| "或移位量" : principle "A7.2" "只有 0 到 63 位的移位有定义，不能借用机器恰好截掉的高位。" unlike ShiftBeyond

clause "4.4.1b" "5df4bcde7d57"
| "整数幂 `a ** b`" : principle "A3.6" "非负整数次幂是同一乘法的重复，§4.4.1a 每乘一次都只留低 64 位。3 ** 34 应为 16677181699666569。" unlike IntPowers
| "（`0 ** 0 == 1`）" : fact IntPowers
| "`b < 0` 时若" : principle "A7.2" "零没有倒数，不能把无穷转成整数（6b1d992 core/variant/variant_op.h:87-96）。" unlike IntPowerZero
| "`a == 1`" : fact IntPowers
| "`a == -1`" : principle "A4.1" "指数的奇偶决定符号，转为浮点数会把 -9007199254740993 变成偶数。" unlike IntPowers
| "其余 `|a| > 1`" : fact IntPowers

clause "4.4.1c" "eaaadec21bec"
| "整数向量对 64 位" : fact VectorDivZero VectorModZero
| "否则对每个" : principle "A4.1" "保留完整除数。6b1d992 core/variant/variant_op.h:135-153,265-276 和 core/math/vector2i.h:203-204,216-217 先验零再截断，Vector2i(1,2) 对 4294967296 做 / 和 % 分别单跑均 SIGABRT。" unlike VectorByBig
| "求向零商与余数" : fact VectorByInt IntArithmetic
| "结果取低 32 位" : fact VectorSmallest NarrowInts

clause "4.4.1d" "afec5f12aba2"
| "**窄位宽容器与向量分量存储**" : fact NarrowInts
| "向 `PackedInt32Array`" : fact NarrowInts
| "向宿主 API" : principle "A4.1" "§6.2 的形参声明收 int 时，宿主窄槽装不下就不能把另一个数交过去。"
| "向 `PackedFloat32Array`" : fact NarrowFloats RoundsToEven

clause "4.4.1e" "6dbd3645456b"
| "**浮点运算**" : fact FloatIs64
| "浮点字面量" : choice nearest_number unlike Lexical.FloatNearest Lexical.FloatZeros Lexical.FloatExponent
| "整数转浮点" : fact RoundsToEven
| "基本浮点运算" : fact FloatMath
| "和写入低精度分量" : fact NarrowFloats
| "**浮点除零" : fact FloatByZero
| "浮点幂和其余" : fact FloatMath MixedArithmetic
| "常量求值与运行期" : principle "A3.6" "能否提前知道操作数不改变运算的含义。"

clause "4.4.2" "0f08f09def0a"
| "值相等（`==`）" : names
| "对同一次求值" : fact CompareOnce
| "`!=` 恒为" : fact Unordered VariantsRounded
| "`a > b`" : fact OrderFour Unordered
| "`a <= b`" : principle "A3.6" "等号或小于号都不成立时不能算小于等于，尤其是含 NAN 的序列。" unlike Unordered
| "`a >= b`" : principle "A3.6" "对调已取到的两个值，沿用同一非严格比较。" unlike Unordered
| "对任何 `Dictionary[K, V]`" : principle "A3.6" "写键和以键找项都向同一 K 交付，适用 §3.1.1，不额外截断 1.5。" unlike TypedKeys
| "三种比较域" : names
| "数组和字典判等时" : fact ArraysEqual LabelsEqual
| "装在 `Variant`" : fact KeyLabels KindsWithin

clause "4.4.2a" "ab1bbbe20c1a"
| "| 直接 `int`" : principle "A4.1" "舍入后会把相邻的两个整数都当成同一个浮点数。" unlike NumbersEqual
| "按精确数学值比较（遇" : principle "A4.1" "严格大小也不能在比较前丢掉整数低位。" unlike NumberOrder
| "遇 `NaN`" : fact Unordered
| "若字典键类型" : principle "A3.6" "转成 K 再查，整数键不接受浮点数的隐式截断。" unlike TypedKeys

clause "4.4.2b" "18506c64748c"
| "| `Variant`" : follows wrap_unique equal_by_form from "A3.6" "A4.1"
| "比较原生种类与值" : fact VariantsEqual
| "`==` 两侧的值都是数" : principle "A4.1" "取出的整数同样保有全部位。" unlike VariantsRounded
| "`Variant(1) == Variant(1.0)`" : fact VariantsEqual JsonNumbers
| "`String`/`StringName` 同文相等" : fact VariantsEqual
| "其余异种不等" : principle "A2.3" "两种互不相干的值不可能是同一个，已有确定答案。" unlike VariantsApart VariantBool VariantVectors
| "这两个值里面的每一层" : fact KindsWithin ArraysEqual
| "其中的 `Variant` 仍分种类" : unreasoned "var a: Array = [\"a\"]\nvar b: Array = [&\"a\"]\nprint(a == b)\n逐层分种类得假，§4.4.2e 与 h 逐项 == 得真，未说同文例外是否也穿透。" unlike DictionaryTexts
| "装着 `[1]`" : fact KindsWithin
| "`NIL` 与编号为零" : contradicts "var a: Array = [sprite.get(\"texture\")]\nvar b: Array = [null]\nprint(a == b)\n无贴图时按前句分种类得假，按 §3.1.1 第 3 点两者都为空得真，未规定优先级。" unlike NullKeys
| "故裸 `Variant == None`" : fact EmptyObjectKind NullKeys
| "已释放的对象" : principle "A3.2" "对象消失不抹掉旧编号。" unlike FreedEqual
| "动态 `Variant`" : worded "运行时再看两边装着什么，像 GDScript 那样" "func f(v: Variant, w: Variant) -> bool: return v < w" unlike VariantInOperators
| "**不同种不同键**" : fact InDictionary KindsWithin
| "以及 `NIL`" : fact NullKeys
| "（在共享" : principle "A5.3" "§6.1.2 的 Obj? 只有一个 None，不能把两次不同的取值交成一项。" unlike NullKeys
| "例外是 `String`" : fact InDictionary UnicodeOrder

clause "4.4.2c" "9e4140bdff97"
| "| 浮点 `+0.0`" : fact NotANumber Unordered
| "`false`" : fact Unordered
| "同键" : fact NanKeys FirstKey

clause "4.4.2d" "effee499035c"
| "| 浮点 `NaN`" : fact NotANumber Unordered
| "含 `NaN` 元素" : principle "A3.6" "逐项 == 要比较 NAN 本身，共用数组身份不能略去这一项。" unlike SameContainer
| "与任何值比较" : fact Unordered
| "**同种浮点类型" : fact NanKeys
| "（可正常存入" : fact NanKeys

clause "4.4.2e" "4219dfa46993"
| "| `String`" : fact TextsEqual UnicodeOrder
| "码点字典序" : principle "A3.6" "同一段文字只有一个顺序，不能随是否驻留或驻留地址而变（6b1d992 core/string/string_name.h:107-118）。" unlike TextsMixedOrder TextsMixedOther
| "同文同键" : fact InDictionary UnicodeOrder

clause "4.4.2f" "670b75da64d3"
| "| `Option`" : principle "A3.2" "空字面量问的是外层是否有值，Some(None) 有值。"
| "两个已有值" : follows wrap_unique from "A4.1" "A6.1"
| "仅同层同型" : worded "排序也像判等那样补齐层数" "func f(x: int?, y: int??) -> bool: return x < y"
| "**`None < Some(x)`**" : worded "所有有值的项在空项前" "func f(x: int?, y: int?) -> bool: return x < y"
| "同层同型逐层" : principle "A3.2" "每个 Some 都是值的一部分，载荷按自己的同键规则。"

clause "4.4.2g" "ebc5eb5125d9"
| "| 对象、任务" : fact ObjectsEqual FreedBesideAlive
| "（两个不同已释放" : principle "A3.2" "释放不把两个身份合为一个，也不产生空标签。" unlike FreedEqual
| "任务按任务身份" : principle "A3.6" "§4.2.1 复制任务句柄只保留所指任务，§4.4.2g 对这类句柄统一按身份判等。任务无序沿用 §3.6.1b。"
| "脚本信号按" : principle "A3.6" "§4.2.2 的绑定是脚本信号所指实例的一部分，换绑后不能接到新实例。" unlike SignalAgain
| "原生信号按" : fact SignalsEqual HandleKeys
| "宿主的 `Signal`" : principle "A6.3" "宿主只记对象和名字，能认领该脚本信号的只可能是当前有效绑定。" unlike SignalAgain
| "且声明标有" : principle "A3.5" "未授权的信号不能按宿主名字认领。"
| "函数按 §4.2.3" : names
| "不可排序" : fact ObjectsNoOrder SignalNoOrder FunctionNoOrder
| "纯语言字典" : principle "A3.6" "先转成固定的 K 后比较稳定身份，不能混用跨视图的相等或连接目标。§4.2.3 使两次 bind 即使参数相同也有不同身份。" unlike HandleKeys BoundEqual
| "原样共享字典" : names

clause "4.4.2h" "450b41b93322"
| "| 结构体、枚举" : principle "A3.6" "同一值构造的各部分逐项相等才给出相等的值（§4.2.1）。"
| "枚举按分支与载荷" : unreasoned "var a: Result[int,int] = Ok(1)\nvar d := {a: 1}\nprint(d.has(Err(1)))\n分支和载荷适用于枚举。§2.6.1 另列的 Result、Settled 和多参信号记录没有在判等与同键两栏说明按何种结构递归。"
| "序列按下标" : fact ArraysEqual KindsWithin NotANumber unlike SameContainer
| "**字典（含两张裸" : fact DictionariesEqual LabelsEqual
| "按语言同键" : principle "A3.6" "每个条目都要恰好配一次。裸表可有两个顺序相反的内表作键，按语言同键相同，必须连同对应的值一起配。" unlike TableKeys
| "（不委托宿主" : principle "A6.1" "截断以下仍可能有不同项，原生哈希不同也可能是同键。" unlike DeepEqual TableKeys
| "结构体/记录按" : worded "按字段名排序后比较各字段" "struct P:\n\tvar y: int\n\tvar x: int\nfunc f(a: P, b: P) -> bool: return a < b"
| "带载荷枚举先按" : worded "先按分支名，再按各字段名比较" "enum E { Z(n: int), A(n: int) }\nfunc f() -> bool: return E.Z(n = 0) < E.A(n = 0)"
| "`Result` 按" : worded "Err 在 Ok 前" "func f(x: Result[int,int], y: Result[int,int]) -> bool: return x < y"
| "序列按下标" : fact ArrayOrder
| "**严格由从头起" : unreasoned "var a: Array[float] = [NAN, 0.0]\nvar b: Array[float] = [NAN, 1.0]\nprint(a < b)\n按首个 != 停在 NAN 得假。4.8 跳过两向都不小于对方的项得真。标量的 == 和 < 没有规定字典序用哪一个决定继续，未见偏离的依据。" unlike OrderNan
| "共同前缀" : fact ArrayOrder
| "结构体、枚举、序列、字典在" : unreasoned "var v := Vector2(NAN, 1)\nvar d := {v: 1}\nprint(d.has(v))\n本列没列原生数学值。分量按浮点同键可查回（4.8 的 KeyComponents），照向量 == 则连自反性也没有。"
| "**每一层子项" : principle "A3.6" "键的每一部分也要能认出自己的副本，改用值相等会使 [NAN] 无法查回。只把字典键按同键比较也会漏掉字典值里的 NAN。" unlike NestedKeys RawCopyKey CompareTextKeys

clause "4.4.3" "372f56a9376c"
| "有环容器图" : names
| "当容器通过引用" : principle "A7.2" "有限图即使有环也不能耗尽调用栈。"
| "或按固定深度" : principle "A6.1" "未看的下一层可能正是区别所在。" unlike DeepEqual CircleEqual

clause "4.4.3.1" "a77769aede3b"
| "**相等与同键" : worded "遇环时还要求两边共享方式完全相同，按有根图同构判定" "var a: Array = []\na.append(a)\nvar b: Array = [a]\nprint(a == b)"
| "（按容器身份" : fact SharedChildren
| "初始将所有" : principle "A3.6" "§4.4.2b、h 只让同种、同分支、同长度的两个容器相等，不合的一对不可能在任何相容配对里。"
| "每轮同步剔除" : unreasoned "var a: Array = [\"a\"]\nvar b: Array = [&\"a\"]\na.append(a)\nb.append(b)\nvar d: Dictionary[Array, int] = {}\nd[a] = 1\nprint(d.has(b))\n节点按容器身份建，没有写明其余子项和不是容器的根怎样比。按 §4.4.2 的同键比得真。若把它们也当节点按种类筛就得假，而把两个文本换成 1 和 2 时，叶子没有子项可失配，反而得真。" unlike TypedTextKeys CycleTextKeys
| "（其中字典节点对" : principle "A3.6" "沿用 §4.4.2h。键总用同键表，值随外层模式，每项恰用一次。" unlike TableKeys
| "直至不动点" : principle "A6.1" "有限候选只减不增，一轮不再减少后，余下各对都有仍在表内的子项配对，没有相容集合的成员能首先被删。"
| "根对仍在表中则判定相等" : follows Keys.value_largest from "A3.6"
| "/同键" : follows Keys.largest Keys.equivalence from "A3.6"
| "（注：上述候选表" : principle "A6.1" "给定各模式的局部判据后，所有相容关系的并仍相容，且包含每一个相容关系，因此最大者唯一。只有同键模式要求叶子已按等价类归一。"
| "实现方可选用" : principle "A3.3" "只规定答案与安全要求，不要求物理地建表。"

clause "4.4.3.2" "25522bd74fae"
| "**有环排序**" : principle "A3.6" "相等时没有决定小于的项。"
| "否则沿首个" : principle "A3.6" "§4.4.2h 每一步只选第一个不等处，相同左节点遇到不同右节点仍可能分出大小。"
| "若在找到" : principle "A7.2" "同一未决有序对会沿同一路径无限重复。6b1d992 core/variant/array.cpp:162-177、core/variant/variant.cpp:896-904，单跑 a=[a]、b=[b,0] 的 a < b 得 SIGSEGV。"
| "触发 `ProgramError`" : worded "没有决定大小的叶子时两向 < 都答假" "enum T { Branch(kids: Array[T]), Leaf }\nfunc f(a: Array[T], b: Array[T]) -> bool:\n\ta.append(T.Branch(kids = a))\n\tb.append(T.Branch(kids = b))\n\tb.append(T.Leaf)\n\treturn a < b"

clause "4.4.3.3" "aadb438b4a67"
| "**同键哈希**" : follows Keys.same_hash from "A6.1" "A7.2"
| "哈希结果不得依赖" : principle "A3.6" "§4.4.3.1 忽略的差别不能用于排除同键，哪怕换过枚举顺序也一样。" unlike TableKeys
| "哈希碰撞后" : fact HashCollision

clause "4.4.4.1" "0e8d675ca74d"
| "**参数化语言字典" : names

clause "4.4.4.1a" "6879d2120fd4"
| "所有带类型参数的" : principle "A3.6" "§2.6.1 的参数化表在 K 为 Variant 时仍是同一构造，不能依当前键决定采用哪套规则。" unlike VariantKeyed NestedKeys KeyChanged

clause "4.4.4.1b" "24d0be3dd384"
| "裸 `Dictionary`" : fact TableKeys NestedKeys ReleasedKeys
| "（但由本语言" : unreasoned "var k: Array = [NAN]\nvar d: Dictionary = {k: 1}\nprint(d.has(k))\n§4.4.4.2a 换成副本后原生查找对原实参答假，连未改动的 k 也不能找回刚插入的项。§4.4.4.2b 的同键更新在裸表不能按语言同键理解。未说明是否接受此后果（4.8 的 RawCopyKey）。"
| "从外来键位" : principle "A6.2" "外方仍可改原键，只能保护交出的快照，不能给原键添只读限制。" unlike KeysOut

clause "4.4.4.2" "cd8e7e5f4eac"
| "**插入冻结规则**" : names

clause "4.4.4.2a" "35784035dfc9"
| "每次向字典插入" : principle "A6.3" "键参与查找的内容须在表中一直有效。字段或 Variant 里只要还藏一条可写别名，改它就能使存入时的哈希失效（6b1d992 core/templates/hash_map.h:120,142-144,203-208）。" unlike KeyChanged KeysOut
| "并标记为永久冻结" : unreasoned "var d: Dictionary = {[1]: 1}\nvar k := d.keys()[0]\nif k is Array: k.append(2)\n冻结后交出只读键会报 ProgramError。存入隔离的原件，每次交出可写深副本也能保住查找，且修改副本成功。A6.3 未决定这两种方式。4.8 交出可写原件。" unlike KeysOut
| "（保留键图内部" : principle "A3.6" "和 §4.5.1 的深复制相同，重复到达的容器只复制一次。"
| "**原样保留" : fact KeyKindDeep FirstKey
| "同键归一化" : principle "A3.1" "只有查找需要把两个零合并，键的倒数仍能观察符号。"
| "按身份判键" : principle "A3.6" "复制对象会得到另一个身份，连原实参也找不到。"
| "**调用方手里" : principle "A2.531" "把数组用作键没有交出修改原数组的权利。"
| "（后续修改" : principle "A6.3" "否则已存的哈希不再能用。" unlike KeyChanged
| "经 `keys()`" : principle "A3.6" "每个出口都交付同一保护，不能从 find_key、迭代或复制拿回可写别名。" unlike KeysOut
| "取得的所有键子图" : unreasoned "var d := {PackedInt32Array([1]): 1}\nvar p := d.keys()[0]\np.append(2)\n根就是紧凑数组时，此句说只读，§4.4.4.2c 只明说从内部读出给独立副本。须说明根也可交可写副本，且不得再指向原件。" unlike PackedRoot

clause "4.4.4.2b" "fa8b2157c9b7"
| "对已存在的同键" : fact FirstKey
| "`has`、`get`" : fact FirstKey
| "不复制" : principle "A3.6" "只拿来查的键不留在表里，§4.2.1 仍传同一容器，额外深复制还会触发引用回调。"

clause "4.4.4.2c" "07e1eedff241"
| "任何试图修改" : principle "A7.2" "只读是写入的前提，静默继续会交付没有完成的操作。" unlike ReadOnlyWrite
| "从冻结键或" : principle "A6.3" "Packed 数组本身按 §4.2.1 共享且没有只读开关，穿过值字段也要断开引用。" unlike PackedInVariant ReadOnlyPackedCopies CopyPackedFields
| "彻底切断" : contradicts "var d: Dictionary = {PackedInt32Array([1]): 1}\nvar e := Expression.new()\ne.parse(\"x.keys()[0]\", PackedStringArray([\"x\"]))\nvar p := e.execute([d])\nif p is PackedInt32Array: p.append(2)\n§6.1.1 裸表原样共享，宿主能直接交出键的可写别名。把含紧凑数组的只读数组交出去并求 x[0] 也一样。" unlike PackedThroughKeys PackedThroughHost
| "直接写它的元素" : principle "A7.1" "直接修改指向原位置，副本要交回才能提交，不能只改临时值。"
| "所以报 `ProgramError`" : principle "A7.2" "交回的目标禁止写入。"
| "（注：普通容器" : fact ReadOnlyOutside

end Basis
