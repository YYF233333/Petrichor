import Basis.EngineEvaluation

namespace Basis.Godot

behavior WrittenSteps "二元加法、数组和字典字面量、下标里的调用按书写顺序各执行一次，等信号恢复后才算右边剩下的部分。"
  shown by EvalPairs EvalOrderAwait
  open "试了整数、下标读和一次真正挂起。方法调用见 CallOrder。"

behavior MemberAtUse "直接读自己的普通成员，后面的调用改掉它时，加法、数组和传参都用新值，有 getter 的左操作数用原值。"
  shown by LateMember PlainArgument TempHeldMember
  open "试了整数与对象。经另一对象读成员见 TempStored。"
  upstream "6b1d992 modules/gdscript/gdscript_compiler.cpp:301-313、modules/gdscript/gdscript_vm.cpp:650-668,714。"

behavior ArgumentsFirst "方法、方法值的 call 和 callv 都先从左到右算实参，再算接收者。"
  shown by CallOrder
  open "试了临时接收者和两个实参，GDScript 没有构造时的具名配置。"
  upstream "6b1d992 modules/gdscript/gdscript_compiler.cpp:618-625,693-696。"

behavior EnterOverride "基类视图调用覆盖方法时进入子类实现，super 从书写处的基类调用，基类里的虚调用仍用当前对象。"
  shown by CallEnter
  open "试了三层继承、放宽到 Variant 的形参及 callv 传入整数和小数。未试接口。"

behavior RestPrefix "子类给变长参数加了可省前缀，传来的参数先填固定位置，再进尾数组。"
  shown by ActualPrefix
  open "试了省略全部、填一项和有余项。"

behavior DefaultAtCall "省略时按声明顺序重算默认式，能读前参和实例，数组字面量每次新建，零个余参也有可写的新数组。"
  shown by FreshDefaults
  open "一个实例调用两次，变长函数分别传零项和两项，未试共享变量作默认值。"
  upstream "6b1d992 modules/gdscript/gdscript_compiler.cpp:2459-2477、modules/gdscript/gdscript_vm.cpp:2782-2785。"

behavior WaitInDefault "方法和 lambda 的默认式都能等信号，恢复后才继续绑定和执行。"
  shown by AwaitDefault DefaultLambda
  open "只试了由调用方当场发信号，不涉及任务归属。"

behavior StaticStart "类静态初值可以在调用方执行前就求好，省略的默认式到调用时才求。"
  shown by ClassTime DepthStatic
  open "只试内部类，_static_init 里看到的栈比静态初值多一层，未试循环初始化。"

behavior QualifiedStatic "通过返回实例的调用读静态变量或调用静态方法，取得实例的代码各执行一次。"
  shown by StaticQualifier TypedStatic
  open "试了有无返回类型标注。静态已知的常量和枚举值会跳过接收者，见 FoldedQualifier。未试失效实例。"

behavior FoldedMember "函数标明返回类时，经它读取类常量、匿名枚举项或具名枚举项可以跳过这次调用，去掉返回类型标注后这三处都会执行调用。"
  shown by FoldedQualifier DynamicQualifier
  open "同一个内部类里的整数常量、匿名项和 N.X，未试继承或跨文件。"
  upstream "6b1d992 modules/gdscript/gdscript_analyzer.cpp:4265-4290,4939-4959 传递常量标记，modules/gdscript/gdscript_compiler.cpp:255-258 直接取折叠值。"

behavior CallvSegment "callv 进入函数后，换掉实参数组的一项不改已绑定的参数，改嵌套数组则彼此可见。"
  shown by CallvItems
  open "实参数组引用自身，返回前拆环。未试采集时重入。"

behavior CallvReleases "callv 的被调函数清空实参数组后，两个对象按形参从左到右的顺序释放，外层调用随后才收到结果。"
  shown by CallvDrop
  open "试了已有数组和两个固定形参，无其他脚本引用。未试变长参数或挂起。"

behavior CallvRejected "callv 少传、多传或给 int 传字符串时不进正文，返回 null，传 1.5 则截成 1。"
  shown by CallvCheck
  open "单个整数形参，按错误种类只试了字符串。"

behavior CallvOverride "通过基类视图取方法值，callv 可将裸数组中的 3.0 原样交给改收 Variant 的覆盖方法，3 则仍是整数。"
  shown by SignedCallv
  open "基类形参为 int，未试多个覆盖层。"

behavior BuildTable "字典字面量每对先键后值，算完各对再依次插入，前面的数组键会带上后续表达式的修改，重复键会换掉旧值。"
  shown by LiteralOrder RepeatedKeys
  open "试了可变键和运行时重键，建表后改键见 KeysOut。"
  upstream "6b1d992 modules/gdscript/gdscript_compiler.cpp:532-572。"

behavior ChosenBranch "and 左边为假或 or 左边为真就停，条件表达式先算条件，只算选中一臂。"
  shown by EvalBranch
  open "真假各一次，未试非布尔条件。"

behavior DebugAssert "调试构建的 assert 先算条件再算消息，条件真也算消息，假时带消息或不带消息都会报错并退出当前函数。"
  shown by DebugSteps DebugNoMessage
  open "只跑了官方调试构建。"
  upstream "6b1d992 modules/gdscript/gdscript_compiler.cpp:2182-2208、modules/gdscript/gdscript_vm.cpp:3873-3898。"

behavior NoDebugger "未接调试器时执行 breakpoint 后继续下一句。"
  shown by DebugSteps
  open "接入调试器时请求暂停，发布构建不生成 assert 和 breakpoint，均只核对源码。"
  upstream "6b1d992 modules/gdscript/gdscript_compiler.cpp:2182-2213、modules/gdscript/gdscript_vm.cpp:3902-3910。"

behavior CheckAtWrite "求下标时缩短数组使位置越界，或把数组改成只读，写入会失败，已有副作用保留，同时只读又越界时先报只读。"
  shown by ResizeIndex SealBeforeWrite SideEffect PlaceFirst ReadOnlyAfterFormat
  open "试了直接写、复合赋值以及格式化回调将目标改成只读。"

behavior SortAfterSeal "比较回调把数组改成只读后，sort_custom 仍排了序。"
  shown by SortSealed
  open "只问两个整数，不在比较中改变长度。没有脚本默认式参与的 resize。"

behavior ReportBeforeDrop "调试构建先把错误交给日志回调，再释放退栈时仍持有的局部变量和临时值，调用方收到返回类型的默认值后继续。"
  shown by ErrorRelease ErrorArrayDrop DispatchError
  open "试了整数除零和建数组时读越界，前者还记录了出错行与栈顶。未试多路径传播或发布构建。"
  upstream "6b1d992 modules/gdscript/gdscript_vm.cpp:3960-3986,4014-4025。"

behavior LoggerReentry "错误日志回调能发信号唤醒等待者，等待者的代码可早于出错函数的局部释放。"
  shown by ReportReenter
  open "只试同步发射，GDScript 没有 Petrichor 的子任务与撤票协议。"

behavior InnerDiagnostic "内部类的编译诊断可只写最内层名字，运行错误还会列出原生基类。"
  shown by CompileType StepType EntryGetter
  open "试了同一脚本的二级内部类和读不存在的成员，后者没调用其他 getter 或 _to_string。未试全局重名。"

behavior ErrorAtCall "默认式失败会跳过后续默认式和正文，普通调用、按名调用、方法值和属性访问出错都不阻止调用方执行下一步。"
  shown by FailDefaults CallErrors RawSet
  open "在调试构建中试了整数除零，返回 int 的函数给 0，按名写属性的 setter 停在出错处。"

behavior ErrorInCallback "一个信号订阅者出错后仍投递下一个，发送方也继续执行。"
  shown by CallbackErrors SignalFailures
  open "试了两个同步订阅者，首个订阅者分别除零和读越界。"

behavior MapAfterError "map 的回调出错后还会处理下一项。"
  shown by CallbackErrors
  open "只试了两个整数，首项除零后填入 int 的默认值。"

behavior MissingCall "找不到目标时，按名 call 和 Callable.call 报错中止，Callable.callv 给 null，调用方继续。"
  shown by DispatchFailure
  open "只试了活对象上不存在的方法，不涉及失效对象。"
  upstream "6b1d992 core/variant/callable.cpp:72-85 只交回结果。"

behavior StackSteps "方法、闭包、访问器、构造、按名调用和信号回调各占一层，形参默认式和 bind 转发不另加层，挂起者恢复时排在唤醒者之上。"
  shown by DepthSteps DepthInit DepthReenter
  open "用 get_stack 比较浅栈，相邻两个成员初值各深一层。超深递归单跑，未试跨线程。"
  upstream "6b1d992 modules/gdscript/gdscript.h:469-490、modules/gdscript/gdscript_function.h:461、modules/gdscript/gdscript_vm.cpp:474-494,4025。"

behavior CopyNumbers "整数和向量放进数组或闭包后与外面独立，修改向量形参只改变返回的副本。"
  shown by PassValues
  open "只试 int 和 Vector2i。"

behavior SharedArrays "带类型数组、字典和紧凑数组传参、返回、捕获和存入数组后仍共享，重赋变量只改变它自己的指向。"
  shown by PassArrays BareCollection
  open "另试了无类型容器及其别名，紧凑数组只试 PackedInt32Array。"
  upstream "6b1d992 doc/classes/PackedInt32Array.xml:9 区分脚本传递与内置属性返回的副本。"

behavior SharedVariant "Variant 里装的向量仍按值复制，数组、紧凑数组和字典仍共享。"
  shown by PassVariant
  open "只试 Vector2i、PackedByteArray 和无类型容器。"

behavior PassedHandles "对象、方法值和信号经参数和数组传回仍指向原目标，能用返回的值连接原信号。"
  shown by PassHandles
  open "试了脚本实例和一次发射，未换脚本。"

behavior ObjectHolds "Object 和 Variant 引用都能保活 RefCounted，强引用环不会自动拆，普通 Object 和 Node 有别名也能被删除。"
  shown by HoldObject HoldCycle
  open "用预删除通知和弱引用观察最后一次释放，环只试自环。"
  upstream "6b1d992 doc/classes/RefCounted.xml:7-9。"

behavior ReplaceInstance "重复设置当前脚本保留实例，卸脚本后脚本属性读失败，原生方法仍能用，重挂同一脚本后旧引用和旧方法值都能访问新实例。"
  shown by BindingChange OffScript SameInstance
  open "原样再设置同一脚本保留成员，先卸再挂则重置。另试了原生视图的 is 和 as。未在执行中卸下当前脚本。"

behavior FreedReceiver "对已删除的节点调用原生方法会报错。"
  shown by GoneMethod
  open "只试调试构建的 get_child_count。"

behavior BorrowAtDelete "引用归零后的预删除通知还能读成员，把 self 存到 Variant 得到空值。"
  shown by PredeleteBorrow
  open "只试同步读和一次保存，没有尝试跨通知访问。"
  upstream "6b1d992 modules/gdscript/gdscript_vm.cpp:617-618、core/object/ref_counted.cpp:74-89。"

behavior SelfReferences "构造和方法执行中 self 已多占一个强引用，另存到变量、容器、形参或闭包还会增持，闭包能在返回后保活实例。"
  shown by SelfCount SelfArg SelfHeld
  open "在 RefCounted 子类上观察引用数，未试扩展回调。"

behavior ListenerLifetime "信号调用 RefCounted 实例方法时，即使方法清掉最后一个外部强引用，仍能继续读成员，返回时才析构。"
  shown by ListenerHeld
  open "试了同步投递，跨 await 的见 ResumedSelf。方法值本身不保活对象，见 ObjectMethod。"
  upstream "6b1d992 modules/gdscript/gdscript_vm.cpp:617-618,4018 为当前帧建立和释放 self，挂起另见 :2608-2624。"

behavior ResumedReceiver "挂起时不替等待中的方法保活对象。恢复后的一段又持有它，段中清掉最后一个外部强引用，仍能继续读成员，返回时才析构。"
  shown by ResumedSelf
  open "只试了等信号，恢复后没有再次挂起。"
  upstream "6b1d992 modules/gdscript/gdscript_vm.cpp:506-515,617-618 恢复时从保存的现场接着走，同样建立 self。"

behavior MethodObject "同对象同方法的两次取值相等，换对象或方法就不同，方法值不保活对象。"
  shown by ObjectMethod
  open "未换脚本，也没有类型实参。"

behavior MethodValue "向量方法保留取值时的向量，数组方法仍改原数组，同一接收值的同一方法取两次可相等。"
  shown by ValueMethod NativeValue
  open "还试了内容相同的不同数组、方向不同的向量和不同方法。未比较环。"

behavior ArrayMethodTarget "重新取 xs.append 可以断开刚建的连接，但发信号追加一项后再取就可能找不到原连接，保存的函数值仍能找到它。"
  shown by DisconnectAgain MethodAfterMutation
  open "两个不同空数组的 append 也比较相等。未试其他修改或哈希碰撞。"
  upstream "6b1d992 core/variant/variant_callable.cpp:35-44,85-90 在取值时记录接收值和方法算出的哈希，比较时只比该哈希。"

behavior MethodClass "继承来的静态方法经两个类取值相等，经实例取得的与经类取得的不同，new 则区分具体类。"
  shown by StaticMethod
  open "只试无类型参数的父子类，未覆盖静态方法。"

behavior FreshFunction "两次创建的 lambda 不等，复制后相等，同一方法或闭包分别 bind 不同实参仍可相等。"
  shown by LambdaBound BindMethod
  open "试了一项相同与不同的实参，以及绑定前后比较。"

behavior SignalTarget "信号连接、查询和断开都看去掉各层 bind 的目标，重复普通连接报错，两个独立闭包各算一个目标。"
  shown by ConnectBound ConnectDuplicate ConnectCopies
  open "试了嵌套绑定、换参数、用原方法断开与重复连接，未试带计数连接。"
  upstream "6b1d992 core/object/object.h:355-361,413-418、core/object/object.cpp:1585-1652,1654-1672,1695-1728。"

behavior TemporarySlots "临时槽用完即可复用，后面的计算覆盖它时会释放原值，未复用又跳过清空指令时原值可以留到函数退出。"
  shown by TempReuse EarlyOperand IfMiss WhileMiss EmptySource InitSlot TypedReturn
  open "用预删除通知记录对象失去最后一个引用的时点。未直接观察槽编号。"
  upstream "6b1d992 modules/gdscript/gdscript_byte_codegen.cpp:98-147,1925-1934 把可能存对象的槽记为待清空并立即归还给池。modules/gdscript/gdscript_compiler.cpp:1896,2009-2034,2127-2148,2277 在块首和语句末生成清空指令，modules/gdscript/gdscript_vm.cpp:4018-4025 退出时清栈。"

behavior TemporaryHolds "两个并列的临时实参可以后建先释放，嵌套调用的临时实参却可能在外层调用前就释放，方法链也不保证按源码逆序释放。"
  shown by TempParent TempCalls TempPrint TempReuse TempChain
  open "单个实参活到打印之后，另造一个实参时先释放前一个。链中依次释放最初的接收者、首个方法的实参、返回的接收者和末个方法的实参。"

behavior LiteralHolds "被调函数清空直接传入的数组或字典字面量后，临时对象仍可活到函数返回，先把数组存进变量再清空则能当场释放。"
  shown by ClearLiteral ClearTableLiteral TempImplicitOwner TempArray TempStandalone
  open "直接传入的数组和字典各有一项，先存入变量的数组有两项。另试了两个对象随未清空的数组从前往后释放。"

behavior ReadAndKeep "从另一对象的成员、静态变量或数组读出的实参可以在下一实参清空来源后仍交给被调函数。"
  shown by TempStored ReadReuse
  open "还试了内层调用返回后再新建一个外层实参。直接读自己的普通成员见 TempHeldMember。"

behavior HoldsAsleep "等信号时尚待交付的实参和局部变量可以继续存活，内层调用用过的临时对象却可能在挂起前就释放，等待者所属实例销毁时不再执行正文。"
  shown by TempSleep SleepReuse AwaitGone
  open "只试一次等待，分别由调用者发信号或释放实例。"
  upstream "6b1d992 modules/gdscript/gdscript_vm.cpp:2608-2624、modules/gdscript/gdscript.cpp:2087-2090。"

behavior ConditionDrops "if、elif 和 while 条件命中时可以在进入正文前释放临时值，条件为假时却可能留到函数退出。"
  shown by TempCondition IfMiss IfElse ElifMiss WhileMiss
  open "试了直接落空、进入 else、继续试 elif 和首轮 break。进入 else 后仍持有。ElifMiss 中判断 elif 时还没释放，进入正文前因槽被复用才释放。同样写法里槽没有被复用时，会留到函数退出。条件表达式另试了外层调用后释放。"

behavior HeaderDrops "守卫命中或循环取到首项时，临时实参可以在进入正文前释放，末个守卫失配或迭代源为空时却可能留到函数退出。"
  shown by TempMatch TempLoop RoundGuard GuardMiss WhenElse EmptySource
  open "末个守卫失配且无后继、空源时都晚于下一句释放。再试守卫或进入兜底分支时临时实参先释放。命中和非空首轮 break 的例子中，match 主体和迭代源本身留到了分支或循环之后。"

behavior DefaultDrops "成员初值和形参默认式的临时实参都可能在下一式之前或之后释放，第二式是否造对象、辅助函数的返回类型都可能改变次序。"
  shown by TempInit InitSlot TempDefault TypedDefault TypedReturn BothTyped
  open "两个形参单独标 int 时仍一起释放，只给 tag 标返回 int 时就逐个释放。成员的第二式改为只记整数后，第一个对象活过了第二式。"
  upstream "6b1d992 modules/gdscript/gdscript_compiler.cpp:2435-2480 连续编译各初值和默认式，退还临时槽。按类型复用见 modules/gdscript/gdscript_byte_codegen.cpp:65-147。"

behavior LocalDrops "覆盖局部变量当场放掉原值，离开普通块时清掉块内变量，函数落底或提前返回时可按声明顺序释放，交出的返回值仍活着。"
  shown by LocalOrder SameTemp LocalReturn BirthOrder
  open "试了重赋、先声明后赋值、嵌套块和内层返回，未试捕获。"

behavior SlotReplaced "实例成员、静态变量、数组项和字典值换成 null 时就释放原来仅由该处持有的对象。"
  shown by SlotDrops
  open "只记录通知，不在通知中读正在拆解的槽。"

behavior ObjectSwap "用一个对象替换另一个对象，旧对象析构时新对象已被增持，回读静态槽得到新对象。"
  shown by LocalReplacement ObjectReplacement
  open "局部变量观察引用计数，静态槽直接回读。没有把对象换对象的次序推广到容器或 Variant 换种类。"
  upstream "6b1d992 core/variant/variant.cpp:1102-1120,2770-2772 先换入对象并增持，再放旧引用。"

behavior RoundHolds "闭包能各自留下当轮的值，循环体局部和迭代变量却可能留到下轮取项或循环结束以后。"
  shown by TempRound RoundDrops RoundTail LoopHead
  open "试了自然落底、continue、break 和自定义迭代器，未试多层跳出。"
  upstream "6b1d992 modules/gdscript/gdscript_compiler.cpp:2104-2116,2141 将逐轮清空列为 TODO。"

behavior FrameDrops "函数退出时默认形参和变长尾数组可早于局部变量释放，实参求值出错时局部变量也可早于临时值释放。"
  shown by DefaultOrder TempError TempLoss
  open "还试了数组构造中途除零，已求的两项从前往后释放。未试取消。"

behavior PartDrops "实例先释放基类成员再释放派生类成员，各层按声明顺序，闭包按首次引用顺序，bind 按实参书写顺序。"
  shown by ObjectDrops ClosureDrops BoundDrops
  open "各试两项，闭包引用顺序与声明相反，绑定闭包还试了尾参与闭包捕获之间的顺序。"

behavior ItemsDropped "数组按从前到后释放各项，字典同一条目先放值再放键。"
  shown by ArrayDrops EntryDrops TableDrops
  open "试了最后一个引用、clear、assign 和数组缩短。两项字典的先后不推到其他版本。"
  upstream "6b1d992 core/os/memory.h:253、core/templates/hash_map.h:250。"

behavior SearchHold "bsearch_custom 首次比较时换掉尚未比较的对象，它可以在回调返回之前就析构。"
  shown by BinaryDrop
  open "只在首轮换掉未比较的首项，未改变数组长度。没有查找结束后释放起始序列的步骤可供比较。"

behavior KeyArrayHolds "遍历 d.keys() 时，首轮清空原表仍能访问第二个键，两个对象键可以留到循环的下一句执行完才按原顺序释放。"
  shown by KeysDrop
  open "只试显式键数组。直接遍历时删除条目不受上游支持，不能据此推断语言内部键快照的释放次序。"
  upstream "6b1d992 doc/classes/Dictionary.xml:170,242 建议改为遍历 keys()。"

behavior WriteSteps "直接给当前实例的成员赋值先算右边，显式接收者先于右边，属性简单覆盖不读旧值，复合赋值调一次 getter 再调 setter。"
  shown by SimpleMember SlotOrder
  open "试了直接成员、访问器和返回当前实例的调用。"

behavior ChainSteps "链式赋值先取接收者和中间值，再算右边和最后的下标，右边失败时前面的定位已发生。"
  shown by ChainOrder AssignOrder ChainFail
  open "试了简单和复合赋值、一层与两层下标。"
  upstream "6b1d992 modules/gdscript/gdscript_compiler.cpp:1073-1166。"

behavior SharedSteps "写嵌套数组先取得共享内层数组，换掉外层槽不影响写入，带访问器的脚本紧凑数组属性也只取不回写。"
  shown by SharedReplace SharedOrder
  open "试了共享数组和带 getter、setter 的 PackedInt32Array。"

behavior DirectMemberStep "下标求值换掉紧凑数组成员时，直接写当前实例的成员会改新数组，经对象变量访问则改旧数组。"
  shown by MemberReset ShareThroughValue
  open "只试了没有访问器的 PackedInt32Array 成员。"

behavior ReceiverSteps "调用紧凑数组的 append 时先算实参，实参直接或在等待期间更换了成员就改新数组，事先取好的方法值已读过属性。"
  shown by SharedOrder SharedArg SharedWait
  open "试了直接成员、访问器和一次信号唤醒。"

behavior CopySteps "改分量时可以在右边或下一层下标前读出父值，期间加长数组会按新长度把旧向量改后写到新末项，挂起恢复也一样。"
  shown by CopyRhs CopyAxis CopyWait GetVector CopyOrderError
  open "试了 Node2D.position、数组末项和带访问器的向量，末下标失败时已调用 getter，未调用 setter。"

behavior WriteAfterFormat "格式化期间加长数组会让负下标写到新末项，清空则写失败，删掉字典条目后按查询键重插。"
  shown by LockIndex LockShort LockKey
  open "试了普通数组、紧凑数组以及用 String 查 StringName 键。"

behavior PackedCopySteps "Line2D.points 的下标写和 append 都不更新属性，保存数组或方法值再修改也不回写。"
  shown by PackedDirect PackedOwn PackedAttribute PackedSaved PackedMethod
  open "试了内外两种访问，以及下标和实参先替换属性的情况。未试其他宿主属性。"
  upstream "6b1d992 doc/classes/PackedInt32Array.xml:9、scene/2d/line_2d.cpp:125-127 说明内置属性交出副本。"

end Basis.Godot
