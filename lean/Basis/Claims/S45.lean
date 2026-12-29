import Basis.EngineContainers
import Basis.EngineAble
import Basis.EngineKeys
import Basis.EngineOps
import Basis.EngineMatch
import Basis.EngineInfer

namespace Basis
open Godot

clause "4.5.1a" "5a94be493047"
| "**下标与单步取值**" : fact ArrayPlaces PackedPlaces TextIndex
| "`get(i)`" : principle "A3.6" "在同一序列上指同一个位置，下标、get、set 用同一个长度和换算。" unlike ArrayPlaces
| "`insert`、`remove_at`" : principle "A3.6" "按位置读写都和 [] 一样，不能只给 insert 和 remove_at 换算而漏掉 set。" unlike ArrayPlaces
| "如 `[1, 2, 3].get" : principle "A3.6" "换算后取末项，再按本条的单参返回协议包装。" unlike ArrayPlaces
| "`Packed*Array` 的这些方法" : principle "A3.6" "元素的存储宽度不改变位置的含义。" unlike PackedPlaces
| "引擎对它们" : fact PackedPlaces
| "仍不在" : principle "A4.1" "按完整的 int 判位置。普通数组的 remove_at(4294967296) 若先截成 32 位就会删掉首项。" unlike WidePositions
| "`0 .. n-1`" : fact IndexBeyond IndexTextBeyond WideIndex WideAccess WidePacked
| "（`insert` 允许" : principle "A4.1" "同样保留完整位置，4294967296 不得和 0 指向同一个空隙。" unlike WidePositions
| "`0 .. n`" : fact ArrayPlaces InsertBeyond
| "内报 `ProgramError`" : principle "A7.2" "实际读写必须有位置，方法不能报错后继续。下文有缺项返回协议的 get 例外。" unlike InsertBeyond WideAccess WidePacked
| "向量、颜色" : fact VectorIndex ColorIndex
| "`String[i]`" : fact TextIndex IndexTextBeyond
| "（只读）" : unreasoned "var s := \"ab\"\ns[0] = \"x\"\nGDScript 得 xb。§3.5.5 也禁止写，未见这一限制要排除的错误含义。" unlike TextWrite
| "字典按键读取" : fact ReadAbsent DotAbsent UpdateAbsent
| "而简单赋值" : fact TablePosition
| "冻结新键" : principle "A3.6" "任何入口新增键都按 §4.4.4 隔离它。" unlike KeysOut
| "插入末尾" : fact TablePosition
| "（命中同键" : fact FirstKey TablePosition
| "单参 `a.get(i)`" : principle "A3.6" "§3.5.2 返回 T?、V? 或 K?，外层只表示位置是否存在。" unlike MissOrNull EmptyEnds
| "命中一律外包" : principle "A3.2" "有这一项与项本身是否为空是两个独立的事实。" unlike EndsPresent
| "（保留 `Some(None)`" : unreasoned "var d: Dictionary = {}\nd[\"k\"] = null\nprint(d.get(\"k\") == null)\n按 §3.5.2、§4.4.2f 是 Some(NIL)，只比外层得 false。GDScript 得 true，迁入时是否保留这种判空写法待定。" unlike MissDirect MissOrNull
| "`Packed*Array.get(i)`" : fact PackedPlaces
| "与 `a[i]` 相同" : principle "A3.6" "返回元素本身，没有代表缺项的额外一层。" unlike PackedPlaces
| "越界报 `ProgramError`" : principle "A7.2" "没有这一项就不能把零冒充为读取结果。" unlike PackedPlaces
| "`front`、`back`" : principle "A7.2" "§3.5.2 交付一个实际元素，空集合没有端点、极值或可选项。" unlike EmptyEnds
| "`pop_at` 遇空" : principle "A7.2" "没有该位置就不能交付 T。对 [1,2] 弹出 4294967296 或 -4294967297 都越界，不得截断后删首项或末项。" unlike EmptyEnds PopPlaces WidePop
| "所有弹出操作" : principle "A7.1" "交付条件也是删除的前提，失败不得先删。"
| "且只能移除" : principle "A7.1" "本次操作只取得所选项的删除目标。"
| "若重入" : unreasoned "func f(a: Array[RefCounted]) -> void:\n\tprint(a.pop_at(0))\n设 a 只持有 x，保住 x 触发的宿主引用回调把 a[0] 换成 y（6b1d992 core/object/ref_counted.cpp:74-87）。不能删 y，但未说交付 x 还是报 ProgramError。此例需宿主回调，未用纯脚本触发。"
| "不得误删" : principle "A6.3" "交权后原下标仍在界内不能证明还是同一项。"

clause "4.5.1b" "b0d65b21ee77"
| "**双参 `get`" : fact TablePosition
| "删除后重插" : fact TablePosition
| "双参 `d.get(k," : fact DefaultsBeforeLookup
| "（命中直接" : fact DefaultsBeforeLookup KeyDefaultNull
| "未命中时前者" : fact DefaultsBeforeLookup
| "后者冻结" : principle "A3.6" "按 §4.4.4 处理新增键。" unlike KeyChanged
| "存入 `default`" : fact DefaultsBeforeLookup

clause "4.5.1c" "1320bc78116f"
| "**单参 `d.get_or_add(k)`**" : fact AddOmitted
| "缺键时，**先保住" : principle "A6.2" "默认式可以改传入的容器，若没有保留查的那个键就会在另一个键上提交。"
| "再生成一次" : principle "A3.6" "§3.5.2 已按类型要求默认值，每个缺位独立初始化一次。" unlike AddOmitted
| "即使默认式" : principle "A6.3" "原实参可能变，表也可能变，须以保住的键图重查。"
| "若重入已插入" : principle "A3.6" "get_or_add 在提交时遇已有项仍只取值，不覆盖。"
| "保留默认式" : principle "A7.1" "默认式的独立副作用不随本次是否插入而回滚。"
| "若仍缺键" : principle "A3.6" "复用双参缺键时的插入和交付规则。"

clause "4.5.1d" "8e1b9ca36fb6"
| "**复制与切片**" : fact PackedConstructor
| "`duplicate()`" : fact DeepItems
| "（元素按 §4.2.1" : principle "A3.6" "一般浅复制共享内层。§4.4.4.2c 的受保护紧凑数组在浅复制、切片或 values 交出时仍须给副本，否则可改动原键。" unlike ReadOnlyPackedCopies CopyPackedFields
| "`duplicate(true)`" : principle "A3.6" "沿 §4.2.1 的值字段追到每个嵌套容器，不能因为多隔了一层结构体就变成浅复制。"
| "保留环与共享关系" : unreasoned "var a := [1]\nvar b := [a,a].duplicate(true)\nb[0].append(2)\nprint(b[1])\n保留共享得 [1,2]，按路径各复制一份得 [1]。4.8 拆开共享，遇环又报错截断。即使要求正确复制环，也未说明为何要保留不同路径间的共享。" unlike DeepItems DuplicateCycle
| "（其中作为字典键" : principle "A3.6" "复制出的表也必须对键兑现 §4.4.4。" unlike DeepKey
| "两者只在资源上不同" : fact DeepItems ResourceCopies
| "`duplicate(true)` 保留" : fact ResourceCopies
| "`duplicate_deep` 的参数" : fact ResourceCopies
| "值为 `0`" : fact ResourceCopies
| "值为 `1` 或 `2`" : fact ResourceCopies
| "作字典键的也复制" : fact ResourceCopies
| "同一个资源" : fact ResourceCopies
| "哪些资源要复制" : principle "A1.2" "沿用宿主的模式与资源属性协议，不另定文件资源或子资源的复制条件（6b1d992 core/io/resource.cpp:297-305,566-603）。"
| "这次复制出的资源" : principle "A5.3" "宿主建出的整个图都要验收，不能只验外层而交付带空槽的内层实例。" unlike ResourceFields
| "例如 `class Needs" : principle "A3.2" "未导出的必填字段在副本缺值时不能交付为 Gradient，原件的字段仍在。" unlike ResourceFields
| "`slice(begin" : fact Slices SliceChildren SliceEmpty
| "在 `step == 0`" : principle "A7.2" "零步长不能向终点推进，不能把错误当作空结果。" unlike Slices
| "负端点先加" : fact Slices
| "随后 `step > 0`" : unreasoned "print([1,2,3].slice(0,-4))\n终点加 3 后是 -1，本条把它夹到 0，首尾相同。4.8 保留 -1 并报方向错误。未说明正步为何另取下界（6b1d992 core/variant/array.cpp:597-607）。" unlike SliceReverseBounds
| "按 `j < end`" : unreasoned "print([1,2,3].slice(2,1))\n起点大于终点，按 j < end 静默给 []。4.8 对方向相反报错后给 []。A1.3 排除直接照搬报错后的结果，未定为何不报 ProgramError。" unlike SliceReverseBounds
| "`step < 0`" : unreasoned "print([1,2,3].slice(2,3,-1))\n终点 3 在本条夹到 2，与起点相同。4.8 保留 3 并报方向错误。未说明负步为何另取上界（6b1d992 core/variant/array.cpp:597-607）。" unlike SliceReverseBounds
| "按 `j > end`" : unreasoned "print([1,2,3].slice(0,2,-1))\n按 j > end 静默给 []，4.8 对方向相反报错后给 []。两端相等或起点已越过推进方向的边界时则不报错，不能一概说空切片有错。" unlike SliceReverseBounds
| "（均不含 `end`" : fact Slices SliceEmpty
| "以**精确数学整数**" : principle "A4.1" "截断会把 4294967296 变成 0，选择另一段。" unlike WideSlice
| "`deep = true`" : principle "A3.6" "所选各项合在一起做一次深复制，与 duplicate(true) 保留相同的共享和环。" unlike SliceChildren

clause "4.5.1e" "4bc3b6676500"
| "**批量写与排序**" : principle "A7.1" "§4.1.2 先求本批的输入与目标。"
| "`reverse`、`shuffle`" : fact JoinAndReverse
| "`sort`、`sort_custom`" : principle "A7.1" "比较回调不应看到本次排序提前写入的部分重排。" unlike SortVisible
| "（`a.append_array(a)`" : fact BatchWrites
| "完成整批" : principle "A7.1" "任何一项校验或比较未完时不得先写入，包括排序回调可见的中间写入。" unlike MergeBadValue MergeBadKey SortVisible
| "比较后再提交" : unreasoned "var a: Array[int] = [3,1,2]\na.sort_custom(func(x: int, y: int) -> bool:\n\tif a.size() == 3: a.append(0)\n\treturn x < y)\nprint(a)\n§4.1.2 第 1 点保留独立副作用，第 4 点只管预检通过以后。未规定比较时改写目标，成功提交是否仍用排好的原段替换全数组。这样做会丢掉追加的 0，等长改成 a[2] = 0 也会丢。4.8 改末项得 [0,1,3]，追加和清空单跑分别得 [3,1,2,0] 和 []（6b1d992 core/variant/array.cpp:755-758、core/templates/vector.h:178-186）。" unlike SortReplace

clause "4.5.1e1" "1a04ab308f49"
| "`resize(n)`" : principle "A7.2" "长度须对完整的 int 验非负。不能只返回错误码后继续，也不能将 -4294967295 截成 1 而删掉末项。" unlike ResizeBelow WideResize
| "`n <= size()`" : fact ResizeValues
| "（即使 `T`" : principle "A2.1" "不增加项就无须生成默认值。"
| "`n > size()`" : principle "A3.2" "每个新槽都要能交付 T，不能让零冒充没有零项的枚举。"
| "并**对每个" : principle "A3.6" "每个新增位置各是一次 §2.2 初始化，按下标先后求值。"
| "（新增容器槽" : fact ResizeValues
| "`fill(x)`" : fact ResizeValues
| "裸数组的新增" : fact ResizeValues
| "没有标签" : fact ResizeValues
| "`Array[int]`" : fact ResizeValues
| "对象数组填空对象" : contradicts "func f(nodes: Array[Node?]) -> void:\n\tvar a: Array = nodes\n\ta.resize(1)\n\tprint(typeof(a[0]) == TYPE_NIL)\n传空数组时 4.8 得 true。6b1d992 core/variant/array.cpp:315-327 跳过 OBJECT 初始化。按引擎填是 NIL，按 §4.4.2b 的空对象则是 TYPE_OBJECT。" unlike ResizeObjectKind

clause "4.5.1e2" "e6b53ffceb8d"
| "**字典 `merge`" : principle "A7.1" "整批先准备，不能让前一项在后一项出错时留下。" unlike MergeBadKey MergeBadValue
| "按源枚举序" : fact MergeOrder
| "`merge(src" : fact MergeOrder
| "`merged` 从" : fact MergeOrder
| "**`assign` 从" : fact MergeOrder MergeConverted
| "即使 `overwrite" : fact MergeBadValue MergeBadKey
| "按目标查键关系" : fact MergeConverted
| "缺键时冻结" : principle "A3.6" "批量插入同样受 §4.4.4 约束。"
| "并追加到末尾" : fact MergeOrder
| "命中时保留" : fact MergeOrder FirstKey
| "仅在 `assign`" : fact MergeConverted MergeOrder
| "整批通过后" : principle "A7.1" "坏项不能使前面的写入生效，也不能交付只含前几项的副本。" unlike MergeBadValue TableDuplicateBad
| "`assign` 替换" : fact MergeOrder
| "`merged` 交付" : fact MergeOrder

clause "4.5.1e3" "9fa6aa442c3e"
| "字典 `.sort()`" : fact SortKeys
| "排序、最值" : principle "A6.1" "按 < 划分等价段须能传递地分组，二分还要求这些段已排好。"
| "若不满足" : principle "A6.1" "如 [0.0,NAN,1.0] 的互不小于不可传递，不能依赖统一排序、极值或插入位置。"
| "只要每次比较" : principle "A7.2" "即使比较器总答真，有限输入也不能使算法越界或失去进展。BadOrder 的三项不能证明任意长度。"
| "排序不保证" : worded "保证稳定且规定比较轨迹" "var a := [2,1,1]\na.sort_custom(func(x,y):\n\tprint(x,y)\n\treturn x < y)"
| "比较失败" : principle "A7.1" "所有比较成功才能提交重排。" unlike SortVisible

clause "4.5.1f" "2c22aae6bc40"
| "**高阶遍历、查找与二分**" : names

clause "4.5.1f1" "6a9db7174816"
| "`map`" : unreasoned "var a := [1,2]\nprint(a.map(func(x: int) -> int:\n\ta.clear()\n\treturn x))\n逐轮只调用一次，4.8 却按初始长度给 [1,null]。§3.5.2 不允许空尾项，未明说结果长度等于实际调用次数。6b1d992 core/variant/array.cpp:650-666，首轮追加 3 单跑 SIGABRT。" unlike MapClear MapTyped MapMutate
| "`filter`、`any`" : unreasoned "var a := [1,2]\nprint(a.any(func(x: int) -> bool:\n\ta.clear()\n\treturn x == 2))\n逐轮得假，快照得真。4.8 的 any 也得假，但 6b1d992 doc/classes/Array.xml:39 不支持迭代时删除，map、filter 的增长另见 godot#125402。未见把这五种遍历都归入逐轮、把谓词查找另列的依据。"
| "（每轮读" : principle "A6.3" "既选定 §4.5.2 的递增下标，回调返回后必须用当时的长度确认该下标仍有项。不能依赖回调前的长度或旧地址。"
| "`filter` 在调谓词前" : principle "A6.3" "回调能替换或删除该项，只有事先取得的值通过了谓词。6b1d992 core/variant/array.cpp:621-647，单跑 [1,2] 首轮清空后答真得 SIGABRT，答假得 []。" unlike FilterChanged
| "谓词返 `true`" : principle "A7.2" "回调后不能再依赖原下标有效，更不能把另一个未通过谓词的值交给调用方。" unlike FilterChanged
| "`any` 首真" : fact AnyAllShort
| "`all` 首假" : fact AnyAllShort
| "`reduce(fn[, init])`" : principle "A3.1" "调用省略形参和显式传入一个值是两件事。"
| "只要显式给出" : principle "A3.2" "None 和 NIL 都可以是 U 的合法初值，不能据此把第一个 T 冒充为 U。" unlike ReduceBegin
| "（空数组返回" : fact ReduceBegin
| "仅省略 `init`" : fact ReduceBegin
| "空数组且省略" : principle "A7.2" "没有首项也没有初值，不能交付承诺的 T。" unlike ReduceBegin

clause "4.5.1f2" "35ae1e2913a2"
| "`find_custom`、`rfind_custom`" : unreasoned "var a := [1,2]\nprint(a.find_custom(func(x):\n\ta[1] = 3\n\treturn x == 3))\n快照得 -1，逐轮读得 1。反向改 a[0] 同理。6b1d992 core/variant/array.cpp:405-420,459-477，反向清空后答假单跑 SIGABRT。A7.2 要求避免失效访问，未决定为何与 any 等分开。" unlike FindReplaced FindAppend FindClear
| "`bsearch`、`bsearch_custom`" : principle "A6.3" "分半排除依赖同一有序输入，不能拿上次比较排除新序列的一半。" unlike BinaryReplaced
| "**收齐起始序列**" : unreasoned "func f(a: Array[RefCounted]) -> void:\n\tvar w := weakref(a[1])\n\tprint(a.find_custom(func(x):\n\t\ta.clear()\n\t\treturn true), w.get_ref() == null)\n两个元素无其他持有时，调用结束放开得 true，简单语句结束放开得 false。§4.3.1 未说内部序列算哪种临时值。" unlike FindRelease
| "普通数组的" : fact FindStarts
| "`rfind`/`rfind_custom` 在空" : fact FindStarts
| "在非空数组上" : fact FindStarts
| "结果仍" : principle "A4.1" "两向均以完整起点判断越界。先截成 32 位会让 4294967296 从第零项开查。" unlike FindWide
| "再从起点" : fact FindStarts
| "对按同一比较" : fact BinaryPlaces
| "`before = false`" : fact BinaryPlaces

clause "4.5.1f3" "ba73fa6f3363"
| "数组 `find`" : fact FindAndErase
| "（删首项" : fact FindAndErase ArrayEraseVoid
| "及字典 `find_key" : fact FindAndErase
| "**按值相等" : principle "A3.6" "§3.2.4 问的是 x == e，不把查询值截成元素类型，也不借用同键的 NAN 归一化。文本与名字用同文相等。" unlike ItemsCut ItemsText ItemsNan FindMixed
| "`==` 匹配" : unreasoned "var s := Sprite2D.new()\nvar v: Variant = s.get(\"texture\")\nprint([null].has(v))\ns.free()\n按 §4.4.2b 空对象与 NIL 相等，得真。4.8 的查找区分两者，得假。§3.2.4 只让异种数沿用引擎的区分，未说明为何空对象不沿用。按值查键也有此差别。" unlike EmptyObjectMatch EmptyObjectFind EmptyObjectTypedFind
| "`Variant` 里的数" : fact ItemsByKind ItemsByType unlike ItemsByLabel
| "字典 `has`" : fact TableFind InDictionary
| "（返 `bool`）" : fact TableFind
| "**按该字典" : principle "A3.6" "查、读和删同一个键须找到同一条目。"

clause "4.5.2" "a89998e801ca"
| "`for` 迭代逐轮协议" : names
| "`for x [: T] in source:`" : fact CountAndRange
| "每轮取出" : fact ArrayLoop IteratorCalls
| "若 `S ⇒ T`" : principle "A3.6" "每项各向同一个声明类型 T 赋值，直接写出的各项也照 §3.2.4 处理。" unlike LoopNested
| "（**其中保值" : fact FreedLoop
| "否则按显式标注" : principle "A6.3" "静态类型未保证下转成功，交付本项前须核实实际对象和绑定。"
| "从 `Variant`" : principle "A3.6" "§6.1.2 的接收转换逐项执行，不能照宿主把 1.5 截成 1。" unlike LoopItems
| "或按静态层数差" : principle "A3.2" "只能剥掉多出的层，内层的空值仍是合法项。"
| "（被剥离的每层" : principle "A6.3" "每一层有值才能继续向内取。"
| "**单项不符" : principle "A7.2" "不能用不合 T 的值进入循环，也不能少执行该项而当作成功。" unlike LoopView
| "仅当本轮正常" : fact IteratorCalls LoopAgain
| "在释放本轮" : principle "A3.6" "按 §4.3.1 第 2 点离开这一轮的作用域，先体内局部再迭代变量，下一次推进在作用域外。" unlike LoopAgain
| "| 迭代源类型" : names

clause "4.5.2a" "64f8b3917275"
| "| `int`" : fact CountAndRange RangeBounds
| "（`n <= 0`" : fact CountAndRange
| "开始时核验" : principle "A3.6" "循环头和一般表达式里的 range 都没有步长零的推进规则。" unlike StepZero
| "（正步" : fact CountAndRange RangeBounds
| "按精确数学整数" : principle "A7.2" "越过终点后不得因回绕重新进入区间。" unlike HugeRange
| "直接在 `for" : fact ArrayRangeHuge
| "（一般表达式" : fact RangeBounds StepZeroValue
| "生成 `Array[int]`" : principle "A3.2" "每一项都是 int，§3.5.3 对结果也给出了这个类型。" unlike CountAndRange

clause "4.5.2b" "44b8e3c0a525"
| "| `String`" : fact TextLoop TextIndex

clause "4.5.2c" "0fadf7891fd5"
| "| `Array`" : fact LoopReplace
| "**每轮读取" : fact LoopReplace ArrayResized
| "（体内删去" : principle "A3.6" "已规定序号逐轮加一。删去前项后，前移到旧序号的项不会再被访问。用 while 显式递增并重读长度也走 1、3（ArrayCounter），不依赖上游不支持的迭代中删除（6b1d992 doc/classes/Array.xml:39）。"
| "体内追加" : fact ArrayResized

clause "4.5.2d" "da48617297bb"
| "| `Dictionary`" : principle "A1.3" "6b1d992 doc/classes/Dictionary.xml:170,242 不支持迭代时删除并建议改为遍历 keys()。先取键序列后再删，轮次不依赖原表能否从已删键找到后继（TableKeysLoop）。" unlike TableLoop TableEraseCurrent
| "依当前枚举序" : principle "A3.6" "§4.5.1b 给出顺序，§4.4.4 规定交出的键须受保护。"
| "游标从 `0`" : principle "A3.6" "对收齐的键序列执行数组迭代协议。"
| "**每轮推进" : principle "A3.6" "依 §4.1.2 第 3 点，每次推进从已收齐的同一段交出键。"
| "（循环体内" : unreasoned "var d := {1:2}\nfor k in d:\n\tprint(k)\n\tif k == 1: d[3] = 4\n快照只打印 1，4.8 直接遍历打印 1、3。上游对删除的告诫未涉及只加键，为何也一律排除新增键待定。" unlike TableAppended
| "也**不会跳过" : principle "A1.3" "按上游建议遍历 keys()，删当前键不会提前结束，删后项也仍交出该键（TableKeysLoop）。" unlike TableEraseCurrent TableLoop
| "体内若自行写" : fact TableChangeValue

clause "4.5.2e" "9bc9f6ac12cd"
| "| 自定义迭代对象" : principle "A3.6" "沿用 §3.7.3 的同步迭代签名，这里没有 await。"
| "每个循环维护" : fact IteratorCalls
| "（初值 `NIL`）" : fact IteratorCalls
| "每轮新建" : unreasoned "var saved: Array = []\nfunc _iter_init(b: Array) -> bool:\n\tsaved = b\n\tb[0] = 1\n\treturn true\nfunc _iter_get(s: Variant) -> int: return 1\nfunc _iter_next(b: Array) -> bool:\n\tprint(b[0])\n\treturn false\nfunc f() -> void:\n\tfor x in self: saved[0] = 2\n新盒打印 1，复用打印 2。4.8 的 Variant 路径每轮给新盒（IteratorDynamic），已知对象却复用。§3.7.3 不接受未取视图的 Variant 作迭代源，未见选择前一条路径的依据。" unlike IteratorCalls IterSaved
| "仅含当前状态" : fact IteratorCalls IteratorDynamic
| "首轮调" : fact IteratorCalls
| "返回后无论真假" : fact IteratorBroken IteratorNextBroken IteratorCalls
| "并取出新状态" : principle "A3.6" "迭代状态是循环持有的值，§4.3.1 也适用于最后一次调用交回的状态。"
| "（否则报" : principle "A7.2" "盒子为空或多项都不能作为单项状态交付。"
| "返回 `true`" : fact IteratorCalls

clause "4.5.3.1" "696c5b9a82c6"
| "**分支与备选短路**" : fact MatchOrder
| "按分支从上到下" : fact MatchOrder
| "同分支逗号" : fact MatchOrder MatchOr
| "单个模式内" : fact MatchOrder MatchPair
| "（值模式表达式" : fact MatchVariable MatchOrder
| "并按" : contradicts "func f(v: Variant) -> void:\n\tmatch v:\n\t\t1: print(1)\n调用 f(1.0) 时 §4.4.2b 的 == 为真，§3.8.1b 明定不同种的数失配。执行条文漏引该例外。" unlike MatchKinds MatchVariantPattern MatchFloatByInt
| "`==` 比较" : unreasoned "var s := Sprite2D.new()\nvar v: Variant = s.get(\"texture\")\nmatch v:\n\tnull: print(1)\ns.free()\n§4.4.2b 的 == 命中，4.8 的 null 模式失配。§3.8.1b 对异种数沿用种类区分，却没有说明为何空对象与 NIL 不沿用。" unlike EmptyObjectMatch
| "序列模式无" : fact MatchArray MatchTyped MatchWithin
| "带 `..` 要求" : fact MatchShapeKinds
| "字典模式无" : fact MatchDictionary
| "按同键去重" : principle "A3.6" "§3.8.1d 只数不同的键，重复试探同一项不增加字典大小。" unlike MatchKeyTwice MatchRepeated
| "且各键存在" : fact MatchDictionary MatchShapeKinds
| "带 `..` 要求所列" : fact MatchDictionary
| "同键在模式内" : principle "A3.6" "与精确长度模式一样，对键去重。" unlike MatchKeyTwice
| "但各子模式" : fact MatchRepeated
| "动态 `Variant` 主体" : principle "A6.3" "只有查明实际种类才有对应的取项协议。§3.8.1d 也接受紧凑数组。" unlike MatchPacked
| "形状不符" : unreasoned "var a := [1,2]\nvar first: int:\n\tget:\n\t\ta.clear()\n\t\treturn 1\nfunc f() -> void:\n\tmatch a:\n\t\t[first,2]: print(1)\n\t\t[]: print(2)\n首次验长成功，取第一项后 getter 清空了数组。下一项已不存在时，是形状失配还是 §4.5.1 的越界错误？若按普通失配，4.8 则中止。" unlike MatchEmptyFrame
| "标签不符或缺键" : fact MatchShapeKinds MatchDictionary
| "字典孤立键" : fact MatchDictionary MatchFreedItem
| "通配符 `_`" : principle "A6.3" "没有交付或使用有型值，§6.1.2 的交付检查不在这里发生。"
| "及 `..` 余项" : principle "A2.1" "未列出的项没有要验证的子模式。"
| "**唯有试探" : principle "A6.3" "实际取得有型值时才依赖该元素的类型契约，交权后尤其要重新核实。"
| "被前序失配" : principle "A2.1" "没有走到的读取不能使试探失败为错误。"
| "即便静态" : fact MatchLast MatchOrder

clause "4.5.3.2" "62ae91638693"
| "**绑定释放与守卫**" : principle "A3.6" "§4.3.1 的临时作用域以试探为界，失败的候选没有传出的绑定。" unlike MatchBindHold
| "立即逆序释放" : principle "A3.6" "按实际建立顺序逆序释放，下一备选有独立的绑定。" unlike MatchBindHold
| "并试下一备选" : fact MatchOr MatchOrder
| "一旦同分支" : principle "A3.6" "按 §3.8.1a 建立同一组名字，守卫与分支体共享此次绑定。" unlike MatchBindOr
| "并求值 `when`" : fact MatchGuard MatchOrder
| "若守卫为 `false`" : principle "A3.6" "守卫失败没有传出的绑定，下一分支开始前按 §4.3.1 释放。" unlike MatchGuardHold
| "并直接跳至" : fact MatchOrder MatchGuardAgain
| "若守卫为 `true`" : fact MatchGuard MatchOrder
| "释放 `match`" : principle "A3.6" "按 §4.3.1 第 1 点，分支体只接手选定的绑定，主体持有到此为止。" unlike MatchSubjectHold

clause "4.5.3.3" "94a9e75c095a"
| "**共享容器匹配" : principle "A6.2" "取项时的引用变化和属性访问都可能让出控制权，未取得独占权。"
| "也不规定" : worded "所有物理读取都严格按子模式书写顺序进行" "var a := [1,2]\nvar first: int:\n\tget:\n\t\ta[1] = 3\n\t\treturn 1\nfunc f() -> void:\n\tmatch a:\n\t\t[first,2]: print(1)"
| "若试探期间" : principle "A6.2" "所有交权点都可使共享内容改变，包括增减强引用的回调。"
| "允许各子模式" : principle "A6.2" "一次取项只说明那一次的值，不能据此断言下一项也来自同一时刻。"
| "（哪怕读到了" : fact MatchShared MatchPair
| "单次试探" : fact MatchShared
| "**某备选失配" : fact MatchAgain MatchGuardAgain
| "严禁跨备选" : principle "A6.3" "上一备选读到的项在交权后可能已被替换，不能用旧值回答新试探。"
| "且**严禁改变" : principle "A3.6" "允许选择物理读取次序不改变 §4.5.3 第 1、2 点的可见求值次序。"

end Basis
