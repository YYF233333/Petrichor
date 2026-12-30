import Basis.ReadTime
import Basis.EngineEvaluation
import Basis.EngineContainers

namespace Basis
open Godot

clause "4.3.1.1" "58ecf6a943aa"
| "**临时值期限**" : names

clause "4.3.1.1a" "139023182154"
| "调用接收者、显式实参" : principle "A3.6" "TempParent、TempCalls 中临时对象和实参都留到外层操作结束。即使是自己成员读出的实参，也须保住出现处的值。" unlike TempHeldMember
| "运算符操作数" : principle "A3.6" "§4.1.1 已在出现处取得的值，参与运算的是这一份，不能等后面的调用改变成员后再取。" unlike LateMember
| "及待写回的父值副本" : principle "A6.3" "§4.3.2 只读一次，重建还要用到未改分量，写回前必须保住它们的有效持有。"

clause "4.3.1.1b" "b46131b8fc7e"
| "普通表达式产生的临时值" : unreasoned "class Store:\n\tstatic var xs: Array[Item] = []\nfunc eat(x: Item, y: Item) -> int:\n\tStore.xs.clear()\n\tprint(\"cleared\")\n\treturn 1\nfunc f() -> void:\n\tvar a := [Item.new(\"a\"), Item.new(\"b\")]\n\tprint(\"got \", a.bsearch_custom(Item.new(\"k\"), func(x: Item, y: Item) -> bool:\n\t\ta.clear()\n\t\treturn x.name < y.name))\n\tStore.xs = [Item.new(\"a\"), Item.new(\"b\")]\n\tprint(\"got \", eat.callv(Store.xs))\n\tvar d := {Item.new(\"a\"): 1, Item.new(\"b\"): 2}\n\tfor k in d: d.clear()\n§4.1.2 只规定采集，缺少内部序列的持有单位与期限。作为一个数组放 a、b，作为逐项建立的持有放 b、a。二分起始段和从已有数组取得的实参段，是用完即放还是随简单语句结束才放？字典键快照随循环结束（第 1 点 d），仍缺项间次序。BinaryDrop 没有整段持有，CallvDrop 在外层调用前释放，KeysDrop 显式造了数组，不能替这里决定。"
| "保留到" : worded "最后一次使用后就释放。选简单语句作共同的退出点，避免后续子式复用临时槽就让析构插入同一句其余求值之间（2bf7948b）。" "func one(x: Item) -> int: return 1\nfunc f() -> void: print(one(Item.new(\"a\")) + one(Item.new(\"b\")))" unlike TempReuse EarlyOperand
| "作实参的也一样" : principle "A3.6" "同一语句中的临时值不因充当内层调用的实参而缩短期限。TempCalls、TempParent 中它活过了外层调用，TempReuse 中后一个实参可提前占用它的槽。" unlike TempReuse
| "如 `print(" : fact TempPrint
| "放进新建的数组" : worded "数组或字典完成后，仍由语句另持有每项到语句结束。这里把已装入的值直接移交给成品（d6e5baa5），之后在被调函数清空容器，和先存到变量再清空（TempImplicitOwner）一样能当场释放。" "func eat(xs: Array[Item]) -> void:\n\txs.clear()\n\tprint(\"cleared\")\nfunc f() -> void: eat([Item.new(\"a\")])" unlike ClearLiteral ClearTableLiteral
| "结构体或枚举载荷" : principle "A3.6" "完成构造时各字段与容器项同样移交给新值，未完成构造的各项仍是表达式临时值（d6e5baa5）。"
| "如语句" : fact TempStandalone TempArray
| "从成员、元素或静态变量" : worded "只在调用真正使用时读普通成员。这会使加 getter 改变实参的读值与保活时点。经其他对象、静态变量或下标读到的值见 TempStored。" "var x: Item? = Item.new(\"a\")\nfunc clear() -> int:\n\tx = None\n\treturn 0\nfunc f() -> void: print(x, clear())" unlike TempHeldMember
| "如 `take(h.item" : fact TempStored ReadReuse
| "同一简单语句内" : principle "A3.6" "挂起不结束语句。直接等待见 TempSleep，等待前即使已有内层调用返回，也要移交该句已求的临时值。" unlike SleepReuse
| "无论语句正常结束" : principle "A3.6" "不同出口结束的是同一临时作用域，§5.3.2 停止也移交这批持有，不能遗失或再次释放。"
| "均按建立逆序释放" : principle "A3.6" "沿用第 2 点的逆建立序，正常调用、方法链和失败路径都先退当前表达式，再退较早的局部。方法链以 §4.1.1 的接收者先求为准。" unlike TempChain TempError TempLoss

clause "4.3.1.1c" "91839c394246"
| "`if`/`elif`/`while`" : worded "只在进入命中的块时清空，跳过它时允许留到退栈。这里每段求值一结束就清理，使下一条件也能看到上一次析构的副作用。命中见 TempCondition，ElifMiss 中 elif 判断时尚未释放。" "func one(x: Item) -> int: return 1\nfunc f() -> void:\n\tif one(Item.new(\"c\")) == 9: pass\n\tprint(\"end\")" unlike IfMiss IfElse ElifMiss WhileMiss
| "（不含 `a if c else b`" : fact TempCondition
| "`match` 分支试探" : principle "A3.6" "§4.5.3 各备选独立试探，下一次试探不得沿用上次的临时持有。"
| "`when` 守卫" : principle "A3.6" "守卫也是决定是否进入下一段的条件。命中（TempMatch）、改试下一分支（RoundGuard、WhenElse）和末个守卫失配都在条件结束时清理。" unlike GuardMiss
| "`for` 迭代源" : principle "A3.6" "为循环保住迭代源后，其余临时值的期限和条件一样不取决于能否进入循环体。非空见 TempLoop。" unlike EmptySource
| "每次循环头推进" : principle "A3.6" "和条件一样，推进是这一轮的入口操作，完成后只把本轮绑定和必要的迭代状态带入循环体。"
| "以及各个独立的成员初始化式" : worded "整组初值共用临时作用域。逐个结束使前一个初值的临时值不因下一个初值是否复用槽而改变释放时点（TempInit、InitSlot）。" "class C:\n\tvar a := one(Item.new(\"t\"))\n\tvar b := note()\n\tstatic func one(x: Item) -> int: return 1\n\tstatic func note() -> int:\n\t\tprint(\"b\")\n\t\treturn 1\nfunc f() -> void: C.new()" unlike InitSlot
| "字段默认式" : principle "A3.6" "和成员初值一样，每个字段有独立的初始化操作，交付字段后结束该次求值。"
| "形参默认式" : principle "A3.6" "每个形参也各自交付一次初值。下一默认式能读已绑定的值，上一式的临时持有在此之前结束，与辅助函数的返回类型无关（TypedReturn、BothTyped）。" unlike TempDefault TypedDefault
| "在进入下一分支" : principle "A7.2" "下一段还要用的结果必须在交权释放之前保好，否则最后一个持有可能已归零。"
| "再按逆序释放" : principle "A3.6" "所有这些临时作用域沿用第 1 点的释放次序。"

clause "4.3.1.1d" "07bb5eb1de53"
| "`match` 主体值" : worded "把主体留到分支结束。分支所需部分已由绑定接手，因此与 if 一样进分支前放掉主体。" "match Item.new(\"x\"):\n\t_: print(1)" unlike TempMatch
| "`for` 循环" : worded "让迭代源与状态占用函数槽直到函数退出。按循环定期限，退出后不继续持有已无法访问的对象。§4.5.2 字典的键快照属于迭代状态，项间次序的空缺合记在 §4.3.1.1b。" "for x in [Item.new(\"a\")]: pass\nprint(1)" unlike TempLoop LoopHead KeysDrop

clause "4.3.1.2" "2b8a92cff170"
| "**局部变量与形参" : names

clause "4.3.1.2a" "8ec340d7cf6a"
| "局部变量按" : worded "按第一次写入登记。按声明登记让不同赋值路径上的同一变量有同一顺位，BirthOrder 中先声明后赋的槽也排在前面。" "var a: Item\nvar b := Item.new(\"b\")\na = Item.new(\"a\")"
| "（未赋初值" : principle "A3.2" "空槽有位置却没有值，不能触发一个并未建立的值的析构。"

clause "4.3.1.2b" "2ede018ca491"
| "**变量重赋" : principle "A3.6" "局部槽统一沿用对象换对象的次序。LocalReplacement 在旧值析构时已计入新持有，ObjectReplacement 的回读见新对象。其余类型同样先换再放（§8.2.1 replace、§8.2.3 第 2 点），§4.1.2 第 4 点另限特定成员和静态槽的回读保证。"
| "再当场释放" : fact LocalOrder LocalReplacement
| "且**不改变" : principle "A3.6" "顺位属于第 2 点已登记的声明，覆盖并未执行一次新声明。"
| "给成员、静态变量" : fact ObjectReplacement SlotDrops
| "数组元素和字典条目" : fact SlotDrops
| "*例*" : principle "A3.6" "旧值在覆盖处放掉，随后按声明 a、b 的逆序退场，即先放 v2 再放 v3。" unlike LocalOrder

clause "4.3.1.2c" "8c36be5bed72"
| "`for` 循环的迭代变量" : principle "A3.6" "§3.5.5 每轮都是新绑定，写变量不改下一轮。TempRound 的两次闭包捕获也各自取值。"
| "（建立顺位" : principle "A6.1" "循环体第一条声明就可以读本轮值，它必须先于体内声明就绪。"
| "本轮正常落底" : principle "A1.3" "6b1d992 modules/gdscript/gdscript_compiler.cpp:2104-2116,2141 把逐轮清空列为 TODO。固定每轮为块，落底和 continue 按第 2 点先退体内局部，再退较早的本轮绑定，消除跨轮残留。" unlike RoundDrops RoundTail LoopHead
| "`break`" : principle "A3.6" "跳出也先退本轮块，再退整个循环，先有源后有状态，逆序释放。" unlike RoundDrops TempLoop

clause "4.3.1.2d" "621260989c0e"
| "离开语句块" : worded "最后一次使用就释放，或延长到函数退栈。让词法块定期限，守卫在整块内有效，离块后不滞留。" "if true:\n\tvar guard := Item.new(\"guard\")\n\tprint(1)\nprint(2)" unlike LocalReturn
| "先保住出边" : principle "A7.2" "载荷可能只靠将要退出的绑定保活，必须先移交才能保证结果有效。LocalReturn 的返回值也晚于局部释放。"
| "再从最内层" : principle "A3.6" "一次跳出若干块和逐块退出遵守相同的词法嵌套顺序。" unlike LocalReturn
| "每层块内" : worded "依声明正序释放。选后建先放，使后建的守卫退场时先建的仍持有。" "var a := Item.new(\"a\")\nvar b := Item.new(\"b\")" unlike SameTemp ErrorRelease
| "整个函数退出时" : principle "A3.6" "形参绑定早于正文，和外层块一样最后退。逆序针对参数槽，尾数组是一个槽，它的元素仍按第 4 点释放。" unlike DefaultOrder

clause "4.3.1.2e" "38f821b015d6"
| "**协程挂起" : fact TempSleep AwaitGone
| "异步任务本体" : principle "A3.6" "§5.3.2 明定各终局都移交入口帧与候选结果。挂起帧的停止只清理不恢复，与 AwaitGone 的通知次序相容。"
| "先收齐仍归自己" : worded "先释放入口帧再收子任务，仍在发布前收齐（A8.1）。§5.3.2 选择让子任务清理时入口持有仍在。" "signal s()\nasync func child() -> void:\n\tvar x := Item.new(\"child\")\n\tawait s\n@reflect func f() -> void:\n\tvar y := Item.new(\"parent\")\n\tvar t := child()"
| "再逆序释放" : principle "A3.6" "交给收尾者只换清理人，原帧内剩余临时值、局部和形参按既有顺位退场。"
| "此前已退出" : principle "A7.2" "离块时已解除的持有不能再次释放。"

clause "4.3.1.3" "232b527b7212"
| "**接收者的保活**" : fact SelfCount ListenerHeld
| "从进入起" : worded "恢复以后的每一段同步执行也重新持有，像 GDScript 那样。维护者 12-30 定为到返回或首次挂起为止。" "signal hit()\nsignal tick()\nclass Me extends Item:\n\tstatic var kept: Me? = None\n\tvar n := 1\n\t@reflect async func on_hit() -> void:\n\t\tawait tick\n\t\tMe.kept = None\n\t\tprint(n)\n@reflect func f() -> void:\n\tMe.kept = Me.new(\"me\")\n\thit.connect(func(): Me.kept.unwrap().on_hit().detach())\n\thit.emit()\n\ttick.emit()"
| "经对象引用" : principle "A3.6" "同一个方法从哪里进入都是一次调用，期限不随入口改变。"
| "因此方法" : fact ListenerHeld
| "这份持有早于" : principle "A3.6" "接收者先于形参就绪，与第 2 点的形参和局部变量按同一逆序退场。"
| "它只保活对象" : principle "A3.1" "对象存活与脚本绑定可以各自变化，持有对象推不出绑定仍在。"
| "也不使方法值" : fact ObjectMethod
| "引用计数已归零" : fact PredeleteBorrow
| "`C.new" : principle "A7.2" "分配起至交付前必须有构造者保活对象，不能依赖后来才进入、甚至可能省略的 _init。"
| "将 `self`" : fact SelfCount SelfArg SelfHeld
| "并在对应期限" : principle "A3.6" "作为普通值增持后，期限只由接手的变量、形参、容器或闭包决定。"

clause "4.3.1.4" "407e45350241"
| "**复合值各部分" : worded "按字段正序释放。按声明逆序与同一块的局部一致（059dff70），具名构造的书写次序不改变值的释放顺位。" "struct P:\n\tvar a: Item\n\tvar b: Item\nfunc f() -> void:\n\tvar p := P(a = Item.new(\"a\"), b = Item.new(\"b\"))"
| "例如 `struct P`" : principle "A3.6" "b 是后声明的字段。"
| "对象销毁时" : principle "A3.6" "脚本声明的存储和字段同样按声明逆序，§5.1.1 的每组先基后派生，故退场时先派生后基类（09fc8491）。" unlike ObjectDrops
| "lambda 捕获" : principle "A3.6" "按 §3.3.5 首次引用的次序建立，和其他语言复合值同样反序放手（09fc8491）。" unlike ClosureDrops
| "`bind` 的实参" : principle "A3.6" "§3.3.4 先取得函数再依次保存尾参，按同一逆序先退最右的实参，最后退函数。BoundDrops 也先放尾参。" unlike ClosureDrops
| "数组的各项" : fact ArrayDrops TempArray
| "一个字典条目" : fact EntryDrops TableDrops
| "容器失去" : fact ArrayDrops EntryDrops
| "一次操作去掉" : fact ArrayDrops EntryDrops TableDrops
| "字典的几个条目" : worded "固定逆插入序。4.8 的 TableDrops 观察到后项先放，但宿主版本间变过，6118ed14 因此只固定单个条目内部的顺序。" "var d := {1: Item.new(\"a\"), 2: Item.new(\"b\")}\nd.clear()"

clause "4.3.2.1" "70561adbfe41"
| "**先右后左**" : worded "像 GDScript 那样先沿接收者读到最后一段，再求右边，最后求末下标。先求右边能保住期间对其他分量的更新，也与无链的赋值一致（SimpleMember、AssignOrder）。" "func change(n: Node2D) -> float:\n\tn.position = Vector2(9, 8)\n\treturn 3.0\nfunc f(n: Node2D) -> void:\n\tn.position = Vector2(1, 2)\n\tn.position.x = change(n)\n\tprint(n.position)" unlike ChainOrder SlotOrder CopyRhs GetVector
| "（若 `rhs`" : principle "A3.6" "尚未开始的定位与其他未到达的步骤一样，早返、错误或停止后均不执行。" unlike ChainFail

clause "4.3.2.2" "7a8c9d71a8e5"
| "**左侧分段" : names

clause "4.3.2.2a" "11a4dd3a4f89"
| "从最外层接收者" : fact ChainOrder
| "每个接收者" : principle "A3.6" "每段只定位一次，读改写与单写使用同一套定位表达式，不能为写回再调用有副作用的 getter 或重求下标。"

clause "4.3.2.2b" "8ae015f12110"
| "**共享容器段**" : principle "A3.6" "和普通接收者一样选出现处的容器。共享身份已是独立目标，因此 ReadTime.Receiver 要求后面换掉外层槽也不能改成另一个目标。" unlike MemberReset
| "在求下一段" : follows ReadTime.determined from "A3.6" unlike MemberReset
| "后续直接修改" : fact SharedReplace SharedOrder ShareThroughValue

clause "4.3.2.2c" "dcc6b646caec"
| "**需写回的值副本段**" : choice ReadTime.preserve unlike CopyAxis CopyWait
| "**必须先从外向内" : principle "A3.6" "这些下标仍按第 2 点的源码顺序各求一次。"
| "最后才读取" : follows ReadTime.determined from "A3.6" "A6.2" unlike CopyAxis CopyWait GetVector
| "并按读取时刻" : principle "A6.3" "§4.5.1 的负下标取决于长度，在真正读父值时才有该长度的证据。" unlike CopyWait
| "*例*" : principle "A3.6" "取共享 rows 后才算下标，等待恢复前不读向量。恢复时 -1 指第 1 项，读到 (20, 21)，只改第 0 分量，写回同一位置。" unlike CopyWait

clause "4.3.2.2d" "25667c865e52"
| "**读后写回的位置锁定" : worded "写回时再按当前长度换算负下标，可能把由原末项算出的值写到新增的末项。这里一次读改写只定位一个位置。" "var xs: Array[String] = [\"%s\"]\n# x._to_string() 向 xs 追加 \"new\" 并返回 \"x\"。\nxs[-1] %= x\nprint(xs)" unlike LockIndex
| "写回时若" : principle "A6.3" "锁定逻辑位置不保证它仍存在。LockShort 中格式化清空数组，原位置越界须截住（A7.2）。"
| "读取字典条目" : principle "A3.6" "同样只定位一次。§4.4.4 命中的位置由存入时的冻结键指定，查询实参可在交权后改变，不能重新查它。" unlike LockKey
| "（写回时若" : worded "条目已删就报缺键，或按查询键重插。这里沿用锁定的位置和简单赋值的新增协议。" "var d: Dictionary[Variant, String] = {&\"x\": \"%s\"}\n# v._to_string() 删除 x 后返回 \"gone\"。\nd[\"x\"] %= v\nprint(d.keys()[0] is StringName)" unlike LockKey
| "简单直接覆盖" : fact SlotOrder TablePosition
| "`p op= rhs`" : principle "A3.6" "§3.5.5 的读与普通表达式相同，操作数取得当前已证明的可读类型，按 §3.5.1 运算。"
| "若 `p` 为" : principle "A3.6" "整体结果是一次普通赋值，按 §3.1.1 交付给声明位置，不能再对已转换的值重复包装。"
| "（写回后恢复" : principle "A6.3" "旧值的窄化依据不能证明新值也具备它，§3.7.1 按新的写入更新事实。"
| "仅当写入" : principle "A3.2" "只改内部字段必须保留每一层已知有值的父标签，按读路径反向逐层重建。"
| "（左值可写路径" : names

clause "4.3.2.3" "e3a8448180a8"
| "**接口属性下标写" : principle "A3.6" "按是否需要整体写回分类。属性实际交出的共享值是目标本身，副本只是重建目标的材料。接口、直接访问、下标与修改方法都沿用第 2 点。"
| "**在求值下标" : principle "A6.1" "§3.5.5 的读写权限容许两种提供者，静态接口不足以选定。在第一个下标或实参之前就须知道此时是否要取共享接收者。"
| "（确定策略本身" : principle "A3.6" "用 getter 探查将提前读副本或重复读共享值，违反同一次定位只读一次及第 2 点的时点。"
| "原绑定 `b`" : principle "A6.3" "分流已经要用原实例提供的属性，不能等下标或实参替换了实例才查它（4cae7f34）。"

clause "4.3.2.3a" "4b34caf0f6dd"
| "**共享提供者" : follows ReadTime.determined from "A3.6" unlike SharedOrder SharedArg SharedWait MemberReset
| "先调用一次 getter" : principle "A3.6" "这是第 2 点一次定位中的一次属性读取，不能靠重复读取寻找先前的容器。"
| "取得并保住" : principle "A3.6" "§4.3.1 的已求接收者持续持有到本次操作结束。"
| "再求后续" : principle "A3.6" "目标身份已定，剩余操作数按普通调用或下标规则求值。" unlike SharedArg SharedWait
| "（若后续含" : principle "A7.1" "早返只避开尚未执行的步骤，不能撤回已经执行的 getter。"
| "即便 `await`" : principle "A3.2" "取出的容器是独立于属性槽的共享值，写它只需该容器的证据，后续不再解引用原对象。"
| "直接原地" : fact SharedOrder SharedReplace

clause "4.3.2.3b" "924acffbde2d"
| "**副本提供者" : fact PackedSaved PackedDirect
| "在求 `j()`" : principle "A3.6" "保住定位所需的接收者和绑定；此时要修改的是属性位置，尚不需要作为重建材料的副本。"
| "不调用 getter" : follows ReadTime.determined from "A3.6" "A6.2" unlike GetVector
| "先求完下标/实参" : principle "A3.6" "副本下标和副本修改方法都按第 2 点先求重建所需的输入。"
| "（若提前返回" : principle "A3.6" "尚未到达取副本的时刻，退出时跳过尚未执行的读和写。" unlike CopyOrderError
| "全部就绪后" : principle "A6.3" "下标或实参中可以卸载脚本，分流时见到的原绑定必须在实际使用前重新核验。"
| "（若原 `b`" : principle "A7.2" "§4.2.2 禁止用另一次挂载替代原实例，丢失目标就受控失败。" unlike BindingChange
| "调用 getter" : principle "A3.6" "在选定的读值时点执行一次普通读取，对副本执行同一个下标写或修改方法。"
| "并在正常完成后" : principle "A7.2" "§3.5.5 的目标是属性。6b1d992 scene/2d/line_2d.cpp:125-127 交出副本，只改副本不能交付承诺的属性修改。" unlike PackedDirect PackedOwn PackedAttribute
| "（即便修改方法" : principle "A3.6" "丢弃返回值不改变操作目标，成功修改仍需提交。" unlike PackedDirect PackedMethod

clause "4.3.2.3c" "8ab65a35f7ce"
| "若用户显式" : fact PackedSaved
| "将 `x.points.append`" : fact PackedSaved SharedOrder
| "（取值时" : principle "A3.6" "§4.2.3 捕获方法值时已经取得数组，此后操作的接收者是保存的数组，没有指向属性的写回位置。"

end Basis
