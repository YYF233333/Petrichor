import Basis.Behaviors
import Basis.EngineKeys
import Basis.EngineContainers

namespace Basis.Godot

behavior ArrayPositions "普通数组的负下标从末尾数，insert 和 remove_at 先把位置截到有符号 32 位再换算负数。get 和 set 遇负数报错，和下标一样会检查完整的 64 位位置。"
  shown by ArrayPlaces IndexBeyond InsertBeyond WidePositions WideAccess WideIndex
  open "试了首尾、刚越界和 2 的 32 次方附近的位置。6b1d992 core/variant/array.h:133-134、core/variant/variant_call.cpp:659-666,680,2645-2646,2652-2653。"

behavior PackedPositions "紧凑数组的负下标能读，get、set、insert 和 remove_at 遇负数报错，get 越界时还返回元素的默认值。insert 和 remove_at 对 4294967296 报越界。"
  shown by PackedPlaces WidePacked
  open "只有 PackedInt32Array，get 越界返回 0。未试其他宽位置。"

behavior PartIndex "向量和颜色不能用负下标读分量。"
  shown by VectorIndex ColorIndex
  open "只问了 Vector3 和 Color 的 -1。"

behavior StringPosition "字符串按码点取单字符字符串，能从末尾倒数，也能给下标赋值。"
  shown by TextIndex IndexTextBeyond TextWrite
  open "试了表情符号、组合重音和一次替换，未试替换成多字符。"

behavior MissingEntry "调试构建中，用方括号、点号或复合赋值读缺失的键会中止脚本。"
  shown by ReadAbsent DotAbsent UpdateAbsent
  open "只问了没有类型的字典和调试构建，发布构建可能得 null（6b1d992 modules/gdscript/gdscript_vm.cpp:1078-1102,1118-1135）。"

behavior InsertionOrder "新键排到末尾，覆盖留在原处，删除再插排到末尾。"
  shown by TablePosition FirstKey
  open "试了方括号、点号和 set，没有在写入中重入。"
  upstream "6b1d992 doc/classes/Dictionary.xml:7 写明按插入顺序。"

behavior NoItem "get、find_key 和两端弹出都可能用 null 同时表示命中空值和没有这一项，数组 get 越界还打印错误。"
  shown by MissDirect MissOrNull EndsPresent EmptyEnds
  open "试了无类型的数组和字典，未试标签转换失败。"

behavior AtEnds "空数组取两端、随机项、最值或弹出都给 null，只有 front、back、pick_random 报错。非空时 pop_at 先把位置截到有符号 32 位，再从末尾换算负数，换算后越界才报错且不删。"
  shown by EmptyEnds PopPlaces WidePop
  open "宽位置试了 4294967296 和 -4294967297。未试只读数组或取项时重入。"
  upstream "6b1d992 core/variant/array.h:160、core/variant/array.cpp:366-378,800-887。"

behavior ExplicitDefault "get 和 get_or_add 先求显式默认值再查，命中保留现值，缺键时只有后者插入。"
  shown by DefaultsBeforeLookup KeyDefaultNull
  open "试了默认式写入同键、空值命中与缺键，未问不合标签的默认值。"

behavior MissingDefault "省略默认值的 get_or_add 命中照常返回，缺键时试着插入 null，整数值表报错且不插入。"
  shown by AddOmitted
  open "只试了无类型的表和 Dictionary[int,int]。"

behavior PackedFromSelf "从同种紧凑数组构造的新数组可以独立修改。"
  shown by PackedConstructor
  open "只试了非空整数数组和空字符串数组。"

behavior DuplicateItems "浅复制得到可写外层并共享子容器，深复制会拆开共享、给出可写的容器键，遇自环会报错截断。"
  shown by DeepItems DeepKey DuplicateCycle
  open "环只试了 duplicate(true) 的自指数组。未试外部重入。"

behavior DuplicateResources "duplicate(true) 和模式 0 保留原资源，duplicate_deep 默认及模式 1、2 会复制直接放入的资源，键和值共用一份副本。"
  shown by ResourceCopies
  open "只试了新建的 Gradient。文件资源和资源内的引用见 6b1d992 core/io/resource.cpp:297-305,566-603 和 docs/engine-facts.md。"

behavior DuplicateProperties "复制资源时导出字段可以带过去，普通脚本字段可能变成 null。"
  shown by ResourceFields
  open "只问了一个 Resource 子类的两个 Gradient 字段。"

behavior SliceBounds "切片的三个整数先截到有符号 32 位，步长为零报错。负端点从末尾倒数，末端不取。空数组或起点已越过推进方向的边界时直接给空数组，其余情况调整端点后若方向相反，报错并给空数组。"
  shown by Slices WideSlice SliceEmpty SliceReverseBounds
  open "试了两种方向、相等端点、越界起点和超过 32 位的正参数，未问所有极端负数。"
  upstream "6b1d992 doc/classes/Array.xml:756-758 要求负步长时起点大于终点。core/variant/array.cpp:585-610 对相等端点不报错，检查方向前还可提前返回。"

behavior SliceSharing "浅切片共享子数组，深切片会把两项共用的子数组复制成两份。"
  shown by SliceChildren
  open "只试了相邻两项，不含环。"

behavior BulkArrays "数组追加自己只追加原段一次，append_array 或 assign 遇到不能转的项报错并保留原数组，反转和打乱保留各项重数。"
  shown by BatchWrites JoinAndReverse
  open "只问了一个坏项和一次打乱，未测分布。"

behavior ResizeDefaults "普通数组的 resize 先把长度截到有符号 32 位，截后为负才报负长度错误。缩短保留前段，增长时整数补零，无类型和对象数组补 NIL，数组槽各自新建，fill 则共享同一个值。"
  shown by ResizeValues ResizeObjectKind ResizeBelow WideResize
  open "负长度试了 -1 和 -4294967295。对象只试了 Array[Node]，通过裸视图也读到 TYPE_NIL。"
  upstream "6b1d992 core/variant/array.h:130、core/variant/array.cpp:315-327 跳过对象标签的初始化。"

behavior DictionaryBatch "merge 依源顺序添项，覆盖只改值，merged 从浅副本开始，assign 原地换掉全部内容，转换后重键分别按是否覆盖取值。"
  shown by MergeOrder MergeConverted
  open "只试了同文异种键和转成 float 后相同的数。"
  upstream "6b1d992 doc/classes/Dictionary.xml:445-494 说明覆盖开关和复制。"

behavior MergePartial "merge 也检查本来不覆盖的值，坏项之前的写入留下，merged 可能给部分结果，assign 遇坏值保留原表。"
  shown by MergeBadValue MergeBadKey TableDuplicateBad
  open "只试了裸表合入整数表，assign 和 merged 的坏项是值。"

behavior SortRules "字典按键升序排，数组能按自定次序排。比较回调能看到部分重排，改写末项也能改变排序结果。"
  shown by SortKeys SortVisible BadOrder SortReplace
  open "总答真的比较只试了三个元素。6b1d992 core/variant/array.cpp:755-758、core/templates/vector.h:178-186 在比较前固定了指针和长度。对 [3,1,2] 在比较中追加一次 0 或清空，单跑分别得 [3,1,2,0] 和 []，不能依赖，未放入共用进程。"
  upstream "6b1d992 doc/classes/Dictionary.xml:531 指定按键的 < 排序。"

behavior LiveScan "any、all、map、filter、reduce 会读到后续轮次的变化，清空能提前结束，map 还可能留下未填的 null。"
  shown by EachRound AnyClear QuantifierLength MapClear MapTyped MapMutate FilterClearNo ReduceClear ReduceAppend
  open "6b1d992 core/variant/array.cpp:621-736。单跑 map 在首轮给 [1,2] 追加 3 得 SIGABRT。"
  upstream "docs/engine-facts.md 记有 godot#125402。6b1d992 doc/classes/Array.xml:39 不保证迭代中删除的结果。"

behavior FilterAfter "filter 的谓词答真后重新读原位置，所以留下的可能是替换后的项。"
  shown by FilterChanged FilterClearNo
  open "6b1d992 core/variant/array.cpp:621-647。单跑清空后答真得 SIGABRT，答假给空数组。"

behavior AnyOrAll "any 在第一个真处停止，all 在第一个假处停止，空数组分别给假和真。"
  shown by AnyAllShort
  open "只问了整数数组。"
  upstream "6b1d992 doc/classes/Array.xml:209-210,233-234 写明提早返回。"

behavior FirstAccumulator "reduce 显式给 null 与省略初值一样，非空从首项起，空时给 null，其他初值从第零项开始用。"
  shown by ReduceBegin
  open "未试编号为零的空对象或只含 null 的数组。"

behavior LiveFind "find_custom 和 rfind_custom 会看到未访问位置的改写，正向还能看到追加，正向清空后可以提前结束并释放后项。"
  shown by FindReplaced FindAppend FindClear FindRelease
  open "6b1d992 core/variant/array.cpp:405-420,459-477。反向只在开头取长度，单跑首轮清空并答假得 SIGABRT。"

behavior FirstSearchIndex "正向查找越界给 -1，反向负起点加一次长度，仍越界就从末项找，空数组都给 -1，起点会截到 32 位。"
  shown by FindStarts FindWide
  open "问了两个方向、有无谓词、空数组、两端及 2 的 32 次方。"

behavior BinaryIndex "二分默认给等价段前的位置，before 为假给段后的位置，比较回调能使后面的比较读到改写后的项。"
  shown by BinaryPlaces BinaryReplaced
  open "只做了不改变长度的替换，未在回调中更换缓冲区。"
  upstream "6b1d992 doc/classes/Array.xml:272-322 要求已排序。"

behavior ItemsRemoved "数组 erase 删首个匹配项且无返回值，字典 find_key 给第一个匹配键，带类型的数组和字典也能按值找到 NAN。"
  shown by FindAndErase ArrayEraseVoid FindMixed
  open "只问了整数重复和单个 NAN。"

behavior EmptyObjectSearch "数组逐项查找和删除、字典按值查键都区分空对象与 null。"
  shown by EmptyObjectMatch EmptyObjectFind EmptyObjectTypedFind
  open "空对象取自没有贴图的 Sprite2D。试了裸容器、直接写出的数组和 Dictionary[int, Variant]，未试值类型写 Object。"

behavior KeysFound "字典 has、has_all、in 和 erase 按键匹配，erase 返回是否删到，空键列表满足 has_all。"
  shown by TableFind
  open "试了 NAN、整数与浮点数、字符串与名字，未试外来死键。"

behavior RangeItems "整数循环只求一次来源，按零起计数，range 正反都不含终点，放在表达式里给无类型数组，直接作循环头能立刻进入极长的范围。"
  shown by CountAndRange RangeBounds ArrayRangeHuge
  open "是否分配中间数组另据 6b1d992 modules/gdscript/gdscript_byte_codegen.cpp:1593-1628、gdscript_vm.cpp:3405-3435。"

behavior RangeEdges "零步长在循环头不进入循环，在表达式里报错，循环跨过整数上界可能回绕继续。"
  shown by StepZero StepZeroValue HugeRange
  open "上界只取两轮即跳出，未问下界。"

behavior TextWalk "字符串按码点依次给出单字符字符串。"
  shown by TextLoop TextIndex
  open "试了表情符号和组合重音。"

behavior ArrayWalk "普通和紧凑数组都按递增下标遍历，能看到后项的改写和追加。删去当前项时，实测会跳过前移的下一项。"
  shown by ArrayLoop ArrayResized LoopReplace ArrayCounter
  open "紧凑数组只试了 PackedInt32Array。普通数组另用 while 和显式下标重读长度，删首项也只走到 1 和 3。"
  upstream "6b1d992 doc/classes/Array.xml:39 不支持迭代时删除，未提追加。"

behavior TableWalk "字典迭代能看到新键，按键读取当时的值。实测删后项会跳过它，删当前键会提前结束，改为遍历 keys() 时仍依次走过原来的键。"
  shown by TableLoop TableAppended TableEraseCurrent TableKeysLoop TableChangeValue
  open "只试了整数键，在首轮删当前键或后项、追加新键或覆盖值，没试删除后重插同键。"
  upstream "6b1d992 doc/classes/Dictionary.xml:170,242 不支持迭代时删除，建议先取 keys。"

behavior LoopVariable "已释放的节点仍可经循环变量上转，上一轮的项在调用下一次 _iter_next 时还可能活着。"
  shown by FreedLoop LoopAgain
  open "只试了 Node 到 Object 和返回新 RefCounted 的迭代器。"

behavior LoopBox "自定义循环各自从 NIL 开始，返回假也检查单项盒长度，返回真才取项。改写保存的旧盒会影响已知对象的下一轮，Variant 每次给新盒，下一轮不受这次改写影响。"
  shown by IteratorCalls IteratorDynamic IteratorBroken IteratorNextBroken IterSaved
  open "试了嵌套、保存盒子、初始化清空和推进时多放一项，未问发布构建。"
  upstream "6b1d992 modules/gdscript/gdscript_vm.cpp:3369-3402,3734-3765 的对象路径只在调试构建检查，core/variant/variant_setget.cpp:1382-1395,1616-1629 每次造盒并检查。"

behavior PatternSteps "match 只求一次主体，备选和子模式由左到右短路，首个命中的守卫失败就试下一分支，末分支的取值也会执行。"
  shown by MatchOrder MatchLast
  open "用属性 getter 记录顺序，多个备选不能同时带绑定。"

behavior EmptyObjectPattern "没有贴图时，取到的空对象与 null 比较相等，却不命中 null 模式。"
  shown by EmptyObjectMatch
  open "只试了 Sprite2D.get(\"texture\") 和 null，没有把已释放的对象算作空对象。"
  upstream "6b1d992 modules/gdscript/gdscript_compiler.cpp:1455-1495,1554-1580 的值模式先核对种类，文本另有例外。"

behavior PatternShapes "动态主体按种类和大小试探数组与字典，重复的同文键占两个位置，两个子模式都要满足。"
  shown by MatchShapeKinds MatchRepeated MatchKeyTwice
  open "只问了普通数组、紧凑整数数组和文本键。"

behavior PatternHolds "模式或守卫失败后，候选对象可能活到下一分支，进入分支体时主体里的对象也可能还活着。"
  shown by MatchBindHold MatchGuardHold MatchSubjectHold
  open "只用弱引用检查三个时刻，没有由此推断具体释放指令或次序。"

behavior PatternChanges "匹配期间改写数组或字典能影响后面的子模式，已绑定的值保留，下一备选或分支能看到新内容。"
  shown by MatchShared MatchPair MatchAgain MatchGuardAgain
  open "只试了属性读取和守卫中的同步修改。"

behavior PatternShortened "形状检查通过后，取值期间清空数组会使下一项读取越界并中止。"
  shown by MatchEmptyFrame
  open "只试了两项数组的首个值模式清空主体。"

end Basis.Godot
