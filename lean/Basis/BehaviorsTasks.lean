import Basis.EngineTasks

namespace Basis.Godot

behavior AwaitChild "甲等乙的协程时释放甲，乙仍会在收到信号后跑完，甲不再继续。"
  shown by CallerGone
  open "甲是 Node，乙另有引用，乙只等一次。"
  upstream "6b1d992 modules/gdscript/gdscript.cpp:2084-2093、modules/gdscript/gdscript_function.cpp:315-322 按实例清理。"

behavior Background "按名调用和同步信号回调都能留下协程，入口返回后再发信号，两个协程都继续。"
  shown by EntryReturned
  open "只问了同一对象上的同步助手。"

behavior PrefixRuns "默认式和正文立即执行，走到真正要等的信号才让出，跳过等待就同步结束，挂起前除零报错后调用方仍继续。"
  shown by BeforeSleep EntryFault
  open "只在正文除零，错误后的继续不能当成功依据。"
  upstream "6b1d992 modules/gdscript/gdscript_vm.cpp:2591-2612,2640-2655。"

behavior PendingInstance "离树、直接重设同一脚本、排队删除或撤销预删除都不妨碍等待者恢复，卸下再挂回则不恢复。"
  shown by SleepBinding AbortDeletion
  open "排队后当帧就发信号，没等实际删除。"
  upstream "6b1d992 core/object/object.cpp:138-151,1049-1063、modules/gdscript/gdscript.cpp:2084-2093。"

behavior SleepLife "挂起的方法不留住接收者，最后一个外部引用没了就析构，再发信号不恢复。"
  shown by SleepingSelf
  open "用别的对象发信号，没把 self 另存入局部。恢复以后的那一段见 ResumedReceiver。"
  upstream "6b1d992 modules/gdscript/gdscript_vm.cpp:2606-2611。"

behavior SleepLocals "接收者销毁时，挂起帧里的两个局部按声明顺序释放，正文没有恢复。"
  shown by SleepDrops
  open "两个对象只由各自局部持有，不概括为任意槽位次序。"
  upstream "6b1d992 modules/gdscript/gdscript_function.cpp:303-312 按栈槽顺序释放。"

behavior SignalLife "只等信号不留住来源，来源还在时，卸下脚本不妨碍等原生信号，脚本信号也能在同名声明恢复后唤醒旧等待者。"
  shown by WaitSource AwaitReattach NativeWait
  open "脚本信号在卸下前已登记，没问无旧连接时能否新连。"
  upstream "6b1d992 core/object/object.cpp:1059-1076,1273-1296,1599-1621。"

behavior WaitInstall "等来源已释放或从未声明的信号会报连接错误和等待错误，调用方仍继续。"
  shown by WaitDead WaitNoSignal
  open "只问了调试构建，没在安装中途销毁来源。"
  upstream "6b1d992 modules/gdscript/gdscript_vm.cpp:2642-2648。"

behavior OwnCallback "登记前发的信号不补，两次等待有不同的回调，取出第一条直接调用就能恢复它，单独断开它不妨碍第二条。"
  shown by WaitSlots
  open "直调后手动断开，没用失效副本再次调用。"
  upstream "6b1d992 modules/gdscript/gdscript_vm.cpp:2603-2605,2642、modules/gdscript/gdscript_function.cpp:237-266。"

behavior WaitArguments "等 Signal 得到的值按实际投递个数分别是 null、单值或各自可改的数组，等声明为 int 的信号也能收到字符串。"
  shown by WaitShape AwaitWrong
  open "错误类型通过 emit_signal 送入，等待结果放在 Variant。"
  upstream "6b1d992 modules/gdscript/gdscript_function.cpp:237-266、modules/gdscript/gdscript_vm.cpp:2668-2669。"

behavior WaitSequence "没有重入时，同一信号的等待者和普通监听者按登记先后穿插执行，再发一次只剩普通监听者。"
  shown by WaitOrder
  open "只问同步投递和一次等待，嵌套发射和再次等待见 WaitDuringEmit。"

behavior WaitDuringEmit "先到的监听者递归发射同一信号时，单次监听者和等待者都收到外层那一次，等待者再等才收到下一次发射。"
  shown by WaitNested NestedOnce NativeNested
  open "脚本信号问了值和再次等待，Resource.changed 只问了在内层返回后才唤醒。"
  upstream "6b1d992 modules/gdscript/gdscript_vm.cpp:2642 用 CONNECT_ONE_SHOT 登记等待，core/object/object.cpp:1290-1313 为防递归在首个回调前断开。"

behavior SignalsBlocked "屏蔽信号时不投递，等待和单次连接都还在，解除屏蔽后两者都收到下一次发射。"
  shown by BlockListener BlockWait
  open "只在发射前设置屏蔽，没问投递中途改变。"
  upstream "6b1d992 core/object/object.cpp:1256-1259 在拍快照前返回。"

behavior TweenEnds "手动推进到结束只唤醒事先等 finished 的协程，结束后才等的和等待中遇到 kill 的都还挂着。"
  shown by WaitTween
  open "只观察到当帧 custom_step 返回，两个 Tween 都另有引用。"
  upstream "6b1d992 scene/animation/tween.cpp:210-217,325-334,399-410。"

behavior WorkerEmit "工作线程发信号时，主线程登记的等待者和普通回调都在工作线程执行，主线程再发只剩普通回调。"
  shown by WaitWorker
  open "主线程等工作线程结束才再发，没试同时访问。"
  upstream "6b1d992 core/object/object.cpp:1301-1313,1361-1368、modules/gdscript/gdscript_vm.cpp:2642。"

behavior WorkerDrop "工作线程释放树外节点时，主线程挂起的协程所持局部在工作线程析构，再发信号没有恢复。"
  shown by DropWorker
  open "主线程等待工作线程退出，没问同时执行、扩展卸载或禁止重入区。"
  upstream "6b1d992 modules/gdscript/gdscript.cpp:2084-2093、modules/gdscript/gdscript_function.cpp:303-322。"

behavior CountedSlot "同一函数换绑参数再计数连接只调用一次，沿用首次参数、位置和单次标志，普通后加一次计数只需断开一次，两次计数则需两次。"
  shown by CountFirst CountTwice CountOnce
  open "没读内部计数，单次标志试了先有和后加。"
  upstream "6b1d992 core/object/object.cpp:1624-1651,1715-1728。"

behavior ConnectionErrors "已计数的目标再普通连接报错并返回 31，原连接保留，断开未连的目标也报错，两次报错后脚本都继续。"
  shown by CountDuplicate NoConnection
  open "断开时还没有其他连接。"
  upstream "6b1d992 core/object/object.cpp:1625-1631,1704-1713 明列错误。"

behavior SlotChecks "缺参数也能连上，重复计数时即使新标志会多给一个参数也能加一，声明整数的信号能把字符串交给无类型参数。"
  shown by BadFirst BadCount EmitCheck
  open "没向缺参数的连接投递，重复连接保留首笔标志。"
  upstream "6b1d992 core/object/object.cpp:1585-1597,1624-1649,1336-1367。"

behavior OneShotPass "第一个回调里已查不到两条单次连接，可当场重连，递归发射也不会再调原单次连接，计数两次的单次连接到第二次投递前才消失。"
  shown by OnceAgain CountOnce EmitRecur
  open "只问游戏，不含编辑器持久连接。"
  upstream "6b1d992 core/object/object.cpp:1301-1313 为防递归先扣，编辑器提示模式下 PERSIST 例外。"

behavior CallbackLife "计数两次要断开两次才释放绑定的对象，卸下信号源脚本还留着连接，销毁来源则不用等断开。"
  shown by CountRelease SourceDrops
  open "以绑定实参的删除通知观察最后一次放手。"
  upstream "6b1d992 core/object/object.cpp:1715-1728,2402-2417。"

behavior SnapshotLife "单次连接的绑定实参活过最后一个回调，另用助手安装时在发射返回前依次释放，在同一函数安装时第二个还留到函数退出。"
  shown by SnapshotClean SnapshotDrops
  open "观测的是最后一次释放，不能据此判定表内每次减引用的时点。"
  upstream "6b1d992 core/object/object.cpp:1290-1313,1391-1400 快照保有副本。"

behavior ChangedListeners "求实参时新连的目标赶得上本次发射，回调中增删只影响下次，轮到前已释放的接收者跳过，已释放等待者在调试构建还会报恢复错误。"
  shown by EmitChange EmitGone WaitRemoved
  open "报错后第三个目标照常运行，发布构建没跑。"
  upstream "6b1d992 core/object/object.cpp:1290-1296,1328-1331、modules/gdscript/gdscript_function.cpp:274-286。"

behavior SourceDuringEmit "发射途中失去最后一个外部引用的 RefCounted 发送者活到投递结束，无须追加发送者标志，调试构建中途 free 发射节点则报错且没有释放它。"
  shown by EmitSource EmitNoAppend EmitFree
  open "只问同步投递，发布构建不做该锁检查，未实跑。"
  upstream "6b1d992 core/object/object.cpp:867-875,1315-1322,1399-1400,2396-2400 提醒发射中删除可能崩溃。"

behavior ConnectedAsync "协程方法可以带绑定参数连接，用原方法查询、换绑参数断开，已经挂起的那次仍能继续。"
  shown by AsyncListener
  open "只问实例方法，未问宿主自定义桥的哈希。"
  upstream "6b1d992 core/object/object.cpp:1624-1649,1669-1672,1713-1728。"

behavior GamePersistence "游戏中持久标志不妨碍重复投递，兼带单次标志仍只投递一次。"
  shown by PersistGame
  open "没问场景存档或编辑器提示模式。"
  upstream "6b1d992 core/object/object.cpp:1303-1309。"

behavior FailedAwait "等另一个协程，后者恢复时除零报错，等待方仍能收到 null 并继续。"
  shown by AwaitFault
  open "只问没有标明返回类型的协程。"

behavior ConnectElsewhere "实例有主线程挂起的协程时，工作线程仍能连接它的协程方法，来源已经释放时连接报错并返回 3。"
  shown by ConnectWorker ConnectGone
  open "没有同时操作连接表。"
  upstream "6b1d992 core/variant/callable.cpp:541-545、core/object/object.cpp:1585-1651。"

behavior AppendSender "追加发送者和单次标志一起用时，回调只进一次，发送者在信号实参之后、绑定尾参之前。"
  shown by AppendOrder
  open "各一个实参，没问 unbind。"
  upstream "6b1d992 core/object/object.cpp:1336-1358。"

behavior ChildAfterExit "父协程启动孩子后先结束，孩子仍能等到信号并继续执行。"
  shown by ParentReturned
  open "两者在同一实例上，父协程也挂起过，没释放实例。"
  upstream "6b1d992 modules/gdscript/gdscript_vm.cpp:2616-2624 按脚本和实例登记挂起现场。"

behavior FailedChildReturn "按名调用的同步函数启动协程，协程在挂起前除零报错，函数仍向调用者返回 5。"
  shown by ChildFailure
  open "调用方没等这个协程，报错后的结果不作成功依据。"

behavior NotifyBeforeDrop "被等的协程若没有挂起，先释放局部再交出结果，挂起过则先唤醒等待者再释放局部。"
  shown by CompletionDrop
  open "只问一个局部独占的对象和一位等待者。"
  upstream "6b1d992 modules/gdscript/gdscript_vm.cpp:4003-4023 为保留异步调用栈，先发完成信号再清栈。"

behavior CompletionWaiters "同一协程的等待者按登记顺序恢复，第一位完成或另发信号唤醒的等待者先于第二位执行。"
  shown by CompletionOrder WaitChain EmitFromWaiter
  open "用 call 取得协程状态，换过间接等待者和第二位的登记顺序。没有组合器。"
  upstream "6b1d992 modules/gdscript/gdscript_vm.cpp:2584-2599,4003-4012、core/object/object.cpp:1290-1296,1324-1368。"

behavior LateObserver "对已经完成的协程状态再等，拿不到先前的结果，完成信号上多了一条等待连接。"
  shown by CompletionOrder
  open "再发原信号也没恢复，未向这个内部状态手动发送完成信号。"
  upstream "6b1d992 modules/gdscript/gdscript_vm.cpp:2584-2599,2640-2648,4003-4012 按 completed 信号等待。"

behavior InstanceSleepOrder "销毁接收者时，后挂起的协程先释放局部，先启动的协程若再次挂起，也能排在前面释放。"
  shown by ReceiverWaits LastSleep
  open "同一节点上的两个协程，信号源可以是另一对象。"
  upstream "6b1d992 modules/gdscript/gdscript_vm.cpp:2616-2624、core/templates/self_list.h:55-69、modules/gdscript/gdscript.cpp:2084-2093 从表头加入和清理。"

behavior SignalSleepOrder "销毁信号源时，三个等待者的局部按登记逆序释放，等待者来自同一实例或三个实例都一样。"
  shown by SourceWaits
  open "反转了三个实例的启动顺序，只问单一信号，未另存回调副本。"
  upstream "6b1d992 core/object/object.cpp:2402-2417 清除来源的连接，未承诺跨信号的析构顺序。"

behavior LambdaReceiver "释放节点后再发信号，不用自身成员的匿名协程继续执行，用到自身成员的那个没有恢复。"
  shown by LambdaGone
  open "等待的是另一对象的信号，恢复标记放在访问成员之前。没问 RefCounted。"
  upstream "6b1d992 modules/gdscript/gdscript_lambda_callable.cpp:252,281,296-300、modules/gdscript/gdscript_vm.cpp:2616-2624。"

behavior EarlyTimeout "计时器还余 100 秒时手动发 timeout 或直调等待回调，都能提前唤醒等待者。"
  shown by ManualTimeout ManualCallback
  open "没有推进到真实超时，直调后主动断开了这条连接。"
  upstream "6b1d992 modules/gdscript/gdscript_vm.cpp:2642、modules/gdscript/gdscript_function.cpp:237-266 按普通信号恢复，实际计时见 scene/main/scene_tree.cpp:811-817。"

end Basis.Godot
