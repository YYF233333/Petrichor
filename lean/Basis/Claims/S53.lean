import Basis.EngineTasks
import Basis.EngineEvaluation
import Basis.EngineConvert
import Basis.EngineOps
import Basis.Tasks

namespace Basis
open Godot

clause "5.3.1" "c6fe28a36d7c"
| "任务所有者" : names
| "每个未发布" : follows Tasks.forest from "A8.1" "A8.2"

clause "5.3.1a" "0d4f96e7c0ed"
| "**三类所有者" : names

clause "5.3.1a1" "434b636d542e"
| "**临时同步入口" : names
| "每次从宿主" : worded "把回调并入碰巧在栈下的发起者。另开范围使同一个按名入口无论由引擎直接调还是从脚本经宿主绕回，都不借外层的取消权。如果重入调用确实需要把任务交还外层且无法显式交接，再议。" "signal go()\n@reflect func start() -> void:\n\tvar t := later()\nasync func later() -> void:\n\tawait go\n\tprint(1)\n@reflect func f() -> void:\n\tcall(\"start\")\n\tgo.emit()" unlike EntryReturned
| "每次信号" : worded "所有同步订阅者共用一个入口。分开收尾使下一位不能唤醒上一位留下的孩子，也不替前一位承担失败。如果项目依赖监听者间这类配合且不能转交再议。" "signal ping()\nsignal go()\nasync func later() -> void:\n\tawait go\n\tprint(1)\nfunc a() -> void:\n\tvar t := later()\nfunc b() -> void: go.emit()\n@reflect func f() -> void:\n\tping.connect(a)\n\tping.connect(b)\n\tping.emit()" unlike EntryReturned
| "以及首次类初始化" : worded "像助手一样继承触发者。独立入口使取消触发者不会中断供以后调用共用的初始化，代价是未转交的工作只能活到初始化结束。若实际初值必须依赖触发者收尾才能完成再议。" "class C:\n\tstatic func _static_init() -> void:\n\t\tvar t := later()\n\tstatic async func later() -> void:\n\t\tawait Task.delay(0.0)\n\t\tprint(1)\n\tstatic func g() -> void: pass\nasync func run() -> void:\n\tC.g()\n\tawait Task.delay(0.0)\n@reflect func f() -> void: run().detach()"
| "在本次同步入口" : principle "A8.1" "宿主调 start 留下等待 go 的孩子就返回，下一次宿主调用发 go 还能打印，等于入口退出时没有自动取消并收齐。§7.3.2 第 4 点只对后台工作明确补 detach。" unlike EntryReturned
| "普通语言内同步函数" : worded "每层同步助手和访问器返回都收齐。沿用调用者使抽出 start 不缩短任务寿命，getter 返回 Task 后也能由调用者取消。若真实封装必须限制取消权到单次助手调用，再议。" "signal go()\nasync func job() -> void:\n\tawait go\n\tprint(1)\nfunc start() -> void:\n\tvar t := job()\n@reflect func f() -> void:\n\tstart()\n\tgo.emit()"

clause "5.3.1a2" "8e20a72e04c1"
| "**父任务范围" : principle "A8.1" "父任务先启动 wait 再返回，若把 wait 挂到启动父任务的入口，入口下一句发信号还能恢复 wait，父任务已先于孩子退出。ParentReturned 中父协程结束后，孩子仍记下 child goes on。" unlike ParentReturned

clause "5.3.1a3" "5aed6281be02"
| "**实例绑定任务根" : principle "A8.2" "若每个方法各设一个根，start 转出的任务不能再由同一绑定的 stop 以该根身份取消。若按对象跨挂载共用，卸下后重挂还能驱动旧任务。"
| "**节点离开" : fact SleepBinding
| "`queue_free()`" : principle "A8.2" "queue_free 后同帧发 go 仍能送到，不能提前取消（SleepBinding）。"
| "收到可被撤销" : fact AbortDeletion
| "或对已挂载" : fact SleepBinding SameInstance
| "不关闭 `root(b)`" : principle "A8.2" "remove_child、queue_free、cancel_free 取消预删除或重设同一脚本都能在原绑定上再发 go，提前关根会漏掉这一次恢复（6b1d992 core/object/object.cpp:138-151,1049-1052）。"
| "唯有脚本绑定" : principle "A8.2" "先卸下再挂回则有两次绑定，旧根必须在卸下时关闭，否则给新实例发信号能唤起旧实例的工作。销毁也卸下实例（6b1d992 core/object/object.cpp:145-151,1060-1068）。"
| "`root(b)` 与" : worded "根在有任务时强持有宿主。只靠绑定有效期管理后台工作，避免等待自身信号的任务又使宿主永远不销毁。若真实后台服务依赖任务保活且显式持有不能满足，再议。" "class C extends Item:\n\tsignal go()\n\tasync func run() -> void: await go\n\tfunc begin() -> void: run().detach()\n@reflect func f() -> void: C.new(\"c\").begin()"
| "挂起中的" : fact SleepingSelf

clause "5.3.1b" "10395a37df70"
| "**启动即归属" : names
| "调用 `async func` 时" : principle "A7.1" "bad(1 / z) 在 z 为零时没有得到实参。若仍收养，父表留下没有合法输入的孩子。"
| "接收者/深度核验" : principle "A7.1" "取方法后释放节点再调用，或已达上限再进一层，都无法进入这次调用。先收养再验会让失败的调用部分提交。"
| "或静态初始化失败" : worded "先建任务，让类初值失败进入任务。这里把首用许可当进入条件，失败时调用方也到不了 print。若使用者要统一用任务传递静态方法的所有启动失败，再议。" "class C:\n\tstatic var z := 0\n\tstatic var x := 1 / z\n\tstatic async func g() -> void: pass\n@reflect func f() -> void:\n\tvar t := C.g()\n\tprint(1)"
| "求完后**先将" : principle "A8.1" "新任务第一句就可再启动孩子并同步重入取消父任务。若先运行后登记，父亲收尾时找不到这一支。"
| "再立即" : fact BeforeSleep AwaitDefault
| "直到遇到首个真正" : fact BeforeSleep
| "才将 `Task[R]`" : worded "先交句柄，排到本轮结束才执行。保留 GDScript 的同步前缀，例中发射不会错过刚登记的等待。若调用栈成本使真实的长启动链无法使用，再议。" "signal go()\nasync func job() -> void:\n\tawait go\n\tprint(1)\nfunc start() -> void:\n\tvar t := job()\n@reflect func f() -> void:\n\tstart()\n\tgo.emit()"
| "一旦完成收养" : worded "默认式和首次挂起前的错误仍打断调用者。这里以收养为唯一分界，移入或移出一次已经完成的等待不改变谁接错。若实务中前缀检查需要阻止调用者继续，再议。" "async func bad(z: int) -> int: return 1 / z\nasync func parent() -> int:\n\tvar t := bad(0)\n\tprint(\"after\")\n\treturn 5\nasync func show() -> void: print(await parent())\n@reflect func f() -> void: show().detach()"
| "错误也在源头" : worded "每条等待路径分别再报一次。只报一次使两个观察者转述同一次除零时不被误认成三次错误，保留原错供各链追加路径。若多入口诊断确需逐链通知，再议。" "async func bad(z: int) -> int: return 1 / z\nasync func see(t: Task[int]) -> void: print(await t)\n@reflect func f() -> void:\n\tvar t := bad(0)\n\tvar a := see(t)\n\tvar b := see(t)"
| "`u` 从活子任务表" : worded "只要源头已报告，未等的失败就不影响所有者。按任务记账使漏写 await 也不能让 parent 成功交出 5，同时仍可转交其中一笔。若可独立失败的并行作业经常需要共同收尾，再议。" "async func bad(z: int) -> int: return 1 / z\nasync func parent() -> int:\n\tvar t := bad(0)\n\tprint(\"after\")\n\treturn 5\nasync func show() -> void: print(await parent())\n@reflect func f() -> void: show().detach()" unlike ChildFailure
| "**该次异步调用" : principle "A3.6" "既划在收养处，bad(0) 同步失败也交回那次调用的句柄，否则同一除零放在等待前后，调用者只有一边能取到 t 并转交。EntryFault 只显示外层继续。"
| "若在所有者" : worded "已报告的失败不能再转交。现行允许看见句柄后再选谁负责，例中 bad 即刻失败也能独立，parent 仍交出 5。若追查错误时必须保留原入口连带责任，再议。" "async func bad(z: int) -> int: return 1 / z\nasync func parent() -> int:\n\tvar t := bad(0)\n\tt.detach()\n\treturn 5\nasync func show() -> void: print(await parent())\n@reflect func f() -> void: show().detach()"
| "将 `Task` 句柄" : principle "A8.2" "把 t 存入两个对象、从助手返回再覆写局部，都没有指定一次到绑定根的移交。若复制即可改归属，最后一次赋值就能使父任务失去它仍须收齐的孩子。"

clause "5.3.1c" "efbefad5c73c"
| "**显式脱离" : names

clause "5.3.1c1" "dfe72a547cdf"
| "仅当调用点" : worded "也可允许持有者把别人启动的任务交到自己的根。这里把移交权留给仍开放的直接所有者，使退出时要收齐的范围不被旁观者改动。若工程需要显式委托移交，再议。" "signal go()\nasync func other(t: Task[void]) -> void: t.detach()\n@reflect func f() -> void:\n\tvar t := Task.of(go)\n\tvar w := other(t)"
| "（若 `t` 已在" : worded "允许当前根对应实例把任务继续转给另一根。只转一次使第一次接手者可依赖自己的关闭一定终止它。若真实节点换主需要无中断地转走常驻工作，再议。" "signal go()\n@reflect func f() -> void:\n\tvar t := Task.of(go)\n\tt.detach()\n\tt.detach()"
| "且书写位置" : principle "A8.2" "取得转交函数后卸下脚本，再调用它，旧根已经关闭，新挂的同类也无权代收。否则工作没有仍有效的绑定负责。"
| "所属线程一致" : principle "A7.1" "在工作线程把 t 转给仍有主线程任务的根，按本节的单线程选择无法同时驱动两者，必须在摘原边前发现。"
| "将 `t`" : principle "A8.2" "转交 wait 的父任务却留下它正在等待的孩子，原入口一退孩子就停止，未兑现整棵子树移交。转交已发布的失败按上条记账选择，不再产生一条活边。"
| "一次性移交" : principle "A7.1" "先摘后查目标会在目标关闭时丢掉孩子，先接后摘若能重入则两边可能同时清理它。"
| "**书写位置词法" : worded "交给异步方法的接收者。选书写处的实例，静态函数和计时器也有明确去处，且可把几个对象的工作交给同一实例。若跨对象服务普遍需要隐式转给接收者，再议。" "class C extends Node:\n\tsignal go()\n\tasync func run() -> void:\n\t\tawait go\n\t\tprint(1)\n\tfunc start(b: C) -> void: b.run().detach()\n@reflect func f() -> void:\n\tvar a := C.new()\n\tvar b := C.new()\n\ta.start(b)\n\ta.free()\n\tb.go.emit()\n\tb.free()"
| "（任务自身" : principle "A3.1" "甲写 b.work().detach()，work 仍读乙的字段。若转交把隐式接收者也换成甲，甲甚至可能没有那些字段。"
| "对已同步成功" : worded "对成功任务直接忽略 detach。仍换判权记录使同一个程序不因这次恰好没挂起而能再转一次。若通用清理确实需要幂等转交，再议。" "async func done() -> void: pass\n@reflect func f() -> void:\n\tvar t := done()\n\tt.detach()\n\tt.cancel()\n\tt.detach()"
| "越权、错线程" : principle "A7.2" "连续两次 t.detach()，后一笔已无权，静默成功会让调用者以为已接管。根关闭和线程不符同样不能兑现。"

clause "5.3.1d" "9d8862fb8044"
| "**主动取消" : names

clause "5.3.1d1" "d15a73842ea1"
| "**严格权限" : worded "让任意句柄持有者取消，或让所有祖先直接取消。限制到直接所有者和接手根对应的 self，观察者不能停掉别人也在等的工作，祖先仍能经收尾停止整支。若共享作业需要独立授权的取消令牌，再议。" "signal go()\nasync func other(t: Task[void]) -> void: t.cancel()\n@reflect func f() -> void:\n\tvar t := Task.of(go)\n\tvar w := other(t)\n\tprint(\"after\")"
| "违者报" : principle "A7.2" "other(t) 拿到兄弟的句柄仍无权，静默跳过会让它误以为 t 已停。"
| "即使 `t` 已完成" : worded "已完成就直接返回。先核权避免越权错误依赖任务是否抢先完成。若清理代码必须能无条件忽略已结束的外来句柄，再议。" "async func done() -> void: pass\nasync func other(t: Task[void]) -> void: t.cancel()\n@reflect func f() -> void:\n\tvar t := done()\n\tvar w := other(t)"
| "有权者对已" : worded "重复取消报错。选幂等，使收尾者不必预知先前是否已经成功或停止。若重复操作本身是必须报告的生命周期错误，再议。" "signal go()\n@reflect func f() -> void:\n\tvar t := Task.of(go)\n\tt.cancel()\n\tt.cancel()\n\tprint(1)"
| "将 `t.detach`" : worded "取方法时把当时的权限一同交出去。只记词法实例，不让普通函数值替另一任务冒充原所有者，否则例中 other 就能停兄弟。若确有委托取消的用法再议。detach 同理，保存的是目的根身份。" "signal go()\nasync func other(stop: func() -> void) -> void: stop.call()\n@reflect func f() -> void:\n\tvar t := Task.of(go)\n\tvar stop := t.cancel\n\tvar w := other(stop)"
| "调用该函数值时" : principle "A6.3" "取出 stop 后 t 已转到捕获实例的根，原 ctx 已不再拥有它，换到另一任务调用仍可依原 self 获权。相反，若根不符也不是新 ctx 的孩子，旧授权不能放行。"

clause "5.3.2" "103de84fa3c3"
| "两阶段封闭" : names
| "任务终局只有三种" : worded "把程序错误也交成可匹配的第三个 Settled 分支。这里保留失败出口，防止一次除零被当成正常取消或成功吞掉。若语言引入可恢复的故障处理再议。" "async func bad(z: int) -> int: return 1 / z\nasync func see(t: Task[int]) -> void: print(await t)\n@reflect func f() -> void:\n\tvar t := bad(0)\n\tvar a := see(t)\n\tvar b := see(t)"
| "成功 `Finished" : given scope "写明一个任务是完成了还是被取消了，各带结果或原因"
| "（`void`" : principle "A3.6" "Task.of(go) 的 go 没有参数，与 async func g() -> void 同样没有结果值，凭空加一个 NIL 会使原本无值的完成能绑定出值。"
| "取消 `Cancelled" : given scope "各带结果或原因"
| "程序错误失败" : principle "A7.2" "bad(0) 的除零没有合法的 int 交付，把它作为正常完成会让 print(await bad(0)) 用上假值。"
| "任务或独立" : principle "A7.1" "若退出时边撤票边允许孩子的析构发信号，较晚的孩子会在这一批尚未提交完时复活。先使整批不可恢复，再执行会重入的清理。"
| "正常返回" : principle "A8.1" "启动等待 go 的孩子后直接返回、用 ? 早返、除零退出或被取消，都已经退出，任一出口漏收，后来发 go 就能唤醒无主工作。" unlike CallerGone EntryReturned
| "实例绑定根" : principle "A8.2" "把 work 转给节点后 free 节点，若根只注销名字而不处理其孩子，工作就越过了唯一接管它的绑定期。"
| "普通同步助手" : principle "A3.6" "既让 start 沿用调用者，start 一退就封闭会使调用者连下一次启动也做不到。"

clause "5.3.2.1" "3355b239da36"
| "**第一阶段" : names

clause "5.3.2.1a" "5b8604e70e13"
| "封闭本次" : worded "允许清理回调在原范围里续挂工作，等最后没有新增再结束。这里一次确定本批，析构通知、断连回调若从宿主进入各开 sync，里面启动的工作不能阻住旧范围。若有必须让旧范围负责的异步析构再议。" "class Guard:\n\tfunc _notification(n: int) -> void:\n\t\tif n == NOTIFICATION_PREDELETE:\n\t\t\tvar t := later()\n\tasync func later() -> void:\n\t\tawait Task.delay(0.0)\n\t\tprint(1)\n@reflect func f() -> void:\n\tvar g := Guard.new()"
| "锁定候选结果" : worded "发布前的取消都可取代成功候选。选先到者，避免只因析构时重入取消就改掉已经返回的值，错误另算。若有以取消压过已完成工作的协议再议。" "signal go()\nvar kept: Task[int]? = None\nclass Guard:\n\tvar stop: func() -> void\n\tfunc _notification(n: int) -> void:\n\t\tif n == NOTIFICATION_PREDELETE: stop.call()\nasync func run() -> int:\n\tawait go\n\tvar g := Guard.new(stop = kept.unwrap().cancel)\n\treturn 3\nasync func see(t: Task[int]) -> void: print(await t.settled())\n@reflect func f() -> void:\n\tvar t := run()\n\tt.detach()\n\tkept = t\n\tvar w := see(t)\n\tgo.emit()"
| "停止接纳" : worded "也可以允许尚在栈上的任务继续收养，等它退栈时再封闭新增的孩子。例中 s 的删除通知另有 sync，交还后调用 child 的仍是已停止的 run。若到退栈才截止，child 的同步前缀就能把 hp 写成 4。封闭时即停止接纳，避免新增工作逃过本批撤票。若有必须让原范围承担的异步析构，再议。" "signal go()\nclass Stopper:\n\tvar act: func() -> void\n\tfunc _notification(n: int) -> void:\n\t\tif n == NOTIFICATION_PREDELETE: act.call()\nvar s: Stopper? = None\nvar hp := 0\nasync func child() -> void: hp = 4\nasync func run() -> void:\n\tawait go\n\ts = None\n\tvar u := child()\n@reflect func f() -> void:\n\tvar t := run()\n\tt.detach()\n\ts = Stopper.new(act = t.cancel)\n\tgo.emit()\n\tprint(hp)"
| "或转出子任务" : principle "A3.6" "既定 detach 只从开放的直接所有者转出。析构中取消当前任务后若还能把其孩子交给根，就让已锁定的失败责任在收齐途中易主。开放的上级转走一个已在收尾的孩子，是另一条边。"
| "沿 `children`" : principle "A8.1" "甲等待乙的 work 时销毁甲，乙仍活着也须随甲停。若只清甲自己的帧，乙能在后来发信号时继续，甲却已退出。CallerGone 给出 1、2，现行只到 1。§7.3.2 第 4 点没单列这种跨实例等待，第 5 点的时序分歧报告应覆盖它。" unlike CallerGone
| "**一次性原子" : principle "A7.1" "若只撤第一个孩子的票就允许交权，它的清理发 go 会使同批第二个已被决定停止的孩子恢复。逻辑撤票是一笔提交，不要求一条机器指令。"
| "正常或失败" : worded "所有后代只见 REQUESTED。保留导致整支退出的取消原因，使观察孩子的人也能区分释放与主动停止。若这会让观察者误判自己等待的来源已死，再议。" "class P extends Node:\n\tsignal go()\n\tvar child: Task[void]? = None\n\tasync func run() -> void:\n\t\tchild = Task.delay(0.0)\n\t\tawait go\nasync func see(t: Task[void]) -> void: print(await t.settled())\n@reflect func f() -> void:\n\tvar p := P.new()\n\tvar t := p.run()\n\tvar w := see(p.child.unwrap())\n\tp.free()"
| "已封闭的任务" : principle "A3.6" "锁定候选也包括成功和本体失败。若在这一步又容许取消覆盖，Guard 在析构中取消就能把已经交给收尾者的 3 改为取消。若先停止，后来又失去来源，仍按同一条先到约定，另见 §5.3.3。"
| "同次失效" : names
| "**整批封闭" : principle "A6.2" "Logger 的报告回调也能发出孩子等待的信号，和断开、释放时的用户回调一样不能假设无影响。若先报告再撤票，ReportReenter 的 woken 就会插在决定退出与清理之间。" unlike ReportReenter

clause "5.3.2.1b" "9e1ae8b5eea6"
| "**栈上活动帧保护" : principle "A7.2" "run 的同步助手重入 t.cancel()，当场拆 run 会使返回写入失效现场，等待 run 退栈又得等本次 cancel 先返回。后者由调用依赖排除，不是森林无环的推论。"
| "仅记录停止标记" : worded "在下一条语句前就停止。选调用、交权或等待交还后及挂起或正常返回前自检，允许同步助手先执行到自己的检查点。例中 helper 写 4，回到 run 后不写 6。若工程需要语句间的取消屏障再议。" "signal go()\nclass Stopper:\n\tvar act: func() -> void\n\tfunc _notification(n: int) -> void:\n\t\tif n == NOTIFICATION_PREDELETE: act.call()\nvar s: Stopper? = None\nvar hp := 0\nfunc child() -> void: hp = 4\nasync func run() -> void:\n\tawait go\n\ts = None\n\tchild()\n\thp = 6\n@reflect func f() -> void:\n\tvar t := run()\n\tt.detach()\n\ts = Stopper.new(act = t.cancel)\n\tgo.emit()\n\tprint(hp)"
| "**先兑现" : principle "A7.2" "助手在取消后仍可能交还已构造的对象或真实的除零错误。跳过交接会泄漏持有，或使除零因取消被漏报。"
| "若该步本链" : principle "A3.6" "s = None 的析构请求取消，下一步 1 / z 仍会执行。若只对这个错误改用停止优先，就和同一任务的其他错误用了两种终局裁定。"
| "若交还正常结果" : principle "A3.6" "在已选的检查点，helper 即使成功也不能使 run 恢复资格，否则仅多包一层同步调用就能绕过停止。"
| "释放旧值" : worded "每次放手后也自检。选择让释放完成后继续到下一检查点，避免每次块退出放手都要分出停止清理，代价是例中仍写 hp。若真实析构触发取消而紧接的写入造成损害，再议。" "signal go()\nclass Stopper:\n\tvar act: func() -> void\n\tfunc _notification(n: int) -> void:\n\t\tif n == NOTIFICATION_PREDELETE: act.call()\nvar s: Stopper? = None\nvar hp := 0\nasync func run() -> void:\n\tawait go\n\ts = None\n\thp = 1\n@reflect func f() -> void:\n\tvar t := run()\n\tt.detach()\n\ts = Stopper.new(act = t.cancel)\n\tgo.emit()\n\tprint(hp)"
| "到下一次调用" : unreasoned "signal go()\nclass Guard:\n\tvar stop: func() -> void\n\tfunc _notification(n: int) -> void:\n\t\tif n == NOTIFICATION_PREDELETE: stop.call()\nvar guard: Guard? = None\nvar hp := 0\nfunc helper() -> void:\n\thp = 1\n\tprint(\"helper\")\n\thp = 2\nasync func run(n: Node, i: int) -> void:\n\tawait go\n\tguard = None\n\tmatch i:\n\t\t0: print(\"direct\")\n\t\t1: n.set_name(\"changed\")\n\t\t2: helper()\n\t\t_:\n\t\t\tvar u := child()\nasync func child() -> void: hp = 4\n@reflect func f() -> void:\n\tvar n := Node.new()\n\tfor i in 4:\n\t\thp = 0\n\t\tn.name = \"start\"\n\t\tvar t := run(n, i)\n\t\tt.detach()\n\t\tguard = Guard.new(stop = t.cancel)\n\t\tgo.emit()\n\t\tprint(n.name, \" \", hp)\n\tn.free()\n§8.2.3 第 5 点在 call、非释放 ask 或等待交还后自检。这里依次得到 start 0、changed 0、start 1、start 4。直接 print 没输出，set_name 已写入，助手只写到第一处 print 之前。取目标、转换实参本身的请求也可能先交还，缺从源码判断这些停点的规则。直接 ping.emit() 止于取信号，预取 e 再 e.emit() 则投递。detach 若到核权须因封闭拒绝，cancel 仍须核权，两例均未观察到提交。异步调用不得收养，缺的是此处按已有停止退出，还是作为前提违约报错。两者都不应让 child 写 4。"

clause "5.3.2.2" "8f97783b83a7"
| "**第二阶段" : names

clause "5.3.2.2a" "cb08348e12f3"
| "**最终退出时" : principle "A7.2" "return Item.new(…) 时若先丢掉候选结果的唯一持有，等待者会取得已销毁的对象。退出原因和剩余持有同样必须有人接手，已退块的局部不能再交一次。"
| "先收齐" : worded "先释放入口帧再收子任务，也能在发布前收齐。选让孩子释放时父帧的守卫仍在，例中先 drop child。若工程必须靠释放父帧的守卫解除子任务的资源依赖，再议。" "signal s()\nasync func child() -> void:\n\tvar x := Item.new(\"child\")\n\tawait s\n@reflect func f() -> void:\n\tvar y := Item.new(\"parent\")\n\tvar t := child()"
| "再按 §4.3.1" : worded "按声明正序释放。用建立逆序，让后建的守卫仍可使用早建的资源。若互相依赖的清理普遍需要前者先走再议。" "async func run() -> void:\n\tvar a := Item.new(\"a\")\n\tvar b := Item.new(\"b\")\n@reflect func f() -> void:\n\tvar t := run()" unlike SameTemp SleepDrops
| "睡眠帧被取消" : principle "A3.6" "同样的两个局部，仅在末尾加 await go 就不能改变先收孩子再逆序释放的约定。SleepDrops 按槽顺序给 1、2。" unlike SleepDrops
| "既不恢复" : principle "A7.2" "取消 await go 后没有整数可供 print(await go) 使用。若又按旧票摘除一次，下一次登记就可能遭到误断。"

clause "5.3.2.2b" "805a4356d6f5"
| "沿仍在收尾" : unreasoned "class Bell extends Node:\n\tsignal rang()\nclass Other extends Node:\n\tasync func waits(b: Bell, n: String) -> void:\n\t\tvar i := Item.new(n)\n\t\tawait b.rang\n\tfunc start(b: Bell, n: String) -> void:\n\t\twaits(b, n).detach()\n@reflect func f() -> void:\n\tvar b := Bell.new()\n\tvar xs := [Other.new(), Other.new(), Other.new()]\n\tfor i in 3:\n\t\txs[i].start(b, str(i))\n\tb.free()\n\tfor x in xs:\n\t\tx.free()\n§5.3.2 只在同一封闭所有者下规定首项。销毁 b 同时停止不同实例根下的三个等待者，每棵树各有最高收尾祖先，缺的是树与树之间按什么顺序清理。按登记序是 0、1、2，按逆序是 2、1、0。不同根实跑后者，反转启动次序也跟着反转。把三次 start 都交给 xs[0] 则实跑 0、1、2。SourceWaits 两种布局都是后等的先放，不能据此补出多棵树的规则。" unlike SourceWaits
| "自顶向下" : principle "A6.3" "在一棵已选的树内，若 B 的析构使祖先也开始收尾，便须从新的最高收尾祖先重查各层首项。只看 B 的孩子会漏掉旁支较早的 A。"
| "按每层子任务" : worded "后收养者先收也能做到子先于父。这里选同一封闭范围内先收养者先收，不让再次挂起改变同层顺位。例中 x、y 依次启动并转交，关闭根先释放 x。GDScript 先清理最近挂起的帧，ReceiverWaits 先放 y，LastSleep 让 x 再挂一次就先放 x。若清理依赖通常要求反序，再议。" "class W extends Node:\n\tsignal never()\n\tasync func co(n: String) -> void:\n\t\tvar i := Item.new(n)\n\t\tawait never\n\tfunc start(n: String) -> void: co(n).detach()\n@reflect func f() -> void:\n\tvar w := W.new()\n\tw.start(\"x\")\n\tw.start(\"y\")\n\tw.free()" unlike ReceiverWaits
| "收养先后顺序" : unreasoned "class N extends Node:\n\tsignal go()\n\tasync func job(i: int) -> void:\n\t\tvar x := Item.new(str(i))\n\t\tawait go\n\tfunc start() -> void:\n\t\tvar a := job(1)\n\t\tvar b := job(2)\n\t\tb.detach()\n\t\ta.detach()\n@reflect func f() -> void:\n\tvar n := N.new()\n\tn.start()\n\tn.free()\n§5.3.1 称 detach 为移交，没说是否在接手根下重新计算收养顺位。先建 1、2，再转 2、1，保留原顺位先 drop 1，按根接手时刻追加先 drop 2。实跑先 drop 1。两种都能整支移交并在根关闭时收齐。"
| "**最先待收的叶节点" : principle "A8.1" "父亲的第一个孩子还有未收齐的孙辈，就不能先发布孩子。逐层取最早的孩子，Tasks.forest 排除沿活边无限绕回。"
| "推进清理" : follows Tasks.noNewDescendant Tasks.drains
| "（解除外部信号" : principle "A7.2" "取消 Task.of 后若还保留外部连接，永久不发的信号会一直占着登记。睡眠帧不能消费不存在的答复，仍按前项释放。"
| "期间触发的独立" : worded "把析构的错误记到正在收尾的任务。按独立入口隔开，避免最后一个持有恰好在哪一帧释放决定谁失败。若资源协议必须让外层获知清理失败再议。" "class C:\n\tvar z := 0\n\tfunc _notification(n: int) -> void:\n\t\tif n == NOTIFICATION_PREDELETE: print(1 / z)\nasync func work() -> int:\n\tvar c := C.new()\n\treturn 1\nasync func show() -> void: print(await work())\n@reflect func f() -> void: show().detach()"
| "交还后重新定位" : principle "A6.3" "B 的析构可使原来开放的父任务封闭，此前 B 是自己这批的首项，现在可能该先收 A。不能沿用释放前的判定。"
| "（保证栈深度" : principle "A7.2" "每次等一帧再生下一层孩子，就能建立远深于 1024 的链。取消时每层占一层原生调用栈可能溢出。以封闭后禁止接纳、转出为前提，Tasks.noNewDescendant 证明任意步以后没有新的后代进入这棵子树。Tasks.drains 只证给定顺序和有限清理项后逐项推进终能走完，假定活动帧、安装、临界区和每个回调最终交还并继续推进首项，不证栈空间或用户代码进展。"
| "**若首项" : principle "A7.2" "A 仍在栈上或安装中就放帧会使交还无处落脚。另一次清理已取走持有时重入又取会双释。宿主禁止回调时同样不能强行释放。"
| "同一封闭所有者" : principle "A3.6" "已选严格的逐层收养序。若 A 尚未交还就让后面的 B 发布，B 的等待者能在 A 的守卫仍活着时运行，已不是该顺序。"
| "（若后序" : principle "A6.3" "B 已放掉最后建立的局部，其析构取消共同祖先。交还后须按最新首项 A 暂停，不得重放已放的一项或把尚未放的也当作已放。原候选仍在。"

clause "5.3.2.2c" "97c06ef29acf"
| "**失败压过" : names
| "唯有全部" : principle "A8.1" "若父亲 return 5 就发布，仍在栈上的孩子后来才除零，等待者已经见到未收齐的成功。已发布的错误按前述挂账选择保留。"
| "且自身最终帧" : worded "先发布结果再释放帧。这里让等待者恢复时能使用前一任务已经归还的资源。CompletionDrop 中未挂起时也是先 drop b，挂起过则为保留调用栈先给出 has 1 再 drop b。若释放必须依赖等待方先运行，再议。" "signal go()\nasync func work() -> int:\n\tvar i := Item.new(\"b\")\n\tawait go\n\treturn 1\nasync func waits() -> void: print(\"has \", await work())\n@reflect func f() -> void:\n\tvar t := waits()\n\tgo.emit()" unlike CompletionDrop
| "**只要自身" : worded "只报告子错，允许同步入口继续交出 5。这里让仍负有失败责任的所有者也失败，不能因没写 await 而漏掉子错，宿主按名调用收到 NIL。ChildFailure 同样报告除零，却仍返回 5。若共享作业需要在原范围里隔离失败，再议。" "async func fail(z: int) -> int:\n\treturn 1 / z\n@reflect func five() -> int:\n\tvar t := fail(0)\n\treturn 5\n@reflect func f() -> void:\n\tprint(self.call(\"five\"))" unlike ChildFailure
| "最终终局必为失败" : worded "只报告子错或让取消盖过错误。选择让仍负责失败的任务不能成功或作为取消数据交出，例中父任务被取消也不能打印 Cancelled。若项目普遍需要隔离失败而仍留在树内，再议。" "signal go()\nasync func bad(z: int) -> int:\n\tawait go\n\treturn 1 / z\nasync func parent() -> void:\n\tvar t := bad(0)\n\tgo.emit()\n\tawait go\nasync func show(t: Task[void]) -> void: print(await t.settled())\n@reflect func f() -> void:\n\tvar t := parent()\n\tvar w := show(t)\n\tt.cancel()"
| "并传播发生序号" : worded "先取本体错误，再取最早收养的失败孩子。取发生最早的原错使传播不受等待和收齐顺序影响。若较晚的本体错误更适合作为宿主诊断主因，再议。各次源头仍各报一次，脚本不能捕获主错。" "async func bad(z: int) -> int: return 1 / z\nasync func run(z: int) -> int:\n\tvar t := bad(z)\n\treturn 2 / z\n@reflect func f() -> void:\n\tvar t := run(0)"
| "子任务单纯" : worded "把孩子的取消也传回父亲。选只沿显式等待向上传，否则正常返回时自动取消剩余工作就能抹去自己的返回值。若需要任意成员退出都终止全组，再议。" "async func run() -> int:\n\tvar t := Task.delay(0.0)\n\treturn 5\nasync func show() -> void: print(await run())\n@reflect func f() -> void: show().detach()"
| "`root(b)`" : worded "根记住失败并拒收后续任务。选保留源头诊断但不连累下一次按键等独立工作。若实际组件遇错后必须永久停用，再议。" "async func bad(z: int) -> int: return 1 / z\nasync func next() -> void: print(1)\n@reflect func f() -> void:\n\tbad(0).detach()\n\tnext().detach()"

clause "5.3.3a" "9545fe10a46c"
| "`REQUESTED = 0`" : worded "为父亲离开另设一个编号。合为 0，表示没有绑定或来源直接失效，孩子不用区分显式停止和被留下。若清理逻辑确需区分两者再议。三个编号可见，互换也会改变输出。" "signal go()\nasync func see(t: Task[void]) -> void: print(await t.settled())\n@reflect func f() -> void:\n\tvar t := Task.of(go)\n\tvar w := see(t)\n\tt.cancel()"
| "显式 `cancel()`" : given scope "可以等它、取消它"
| "或父所有者" : principle "A8.1" "父任务早返或除零也须停掉仍在等 go 的孩子。未发生释放，按本项约定归入 0。"

clause "5.3.3b" "aadc7f0f9dc4"
| "`OWNER_FREED = 1`" : worded "分别给根关闭和隐式接收者消失编号。两者都终结任务赖以继续的绑定，合为 1。若需要区分工作交给谁和谁的方法失效，再议。" "class N extends Node:\n\tsignal go()\n\tasync func run() -> void:\n\t\tawait go\n\t\tprint(1)\nasync func see(t: Task[void]) -> void: print(await t.settled())\n@reflect func f() -> void:\n\tvar n := N.new()\n\tvar w := see(n.run())\n\tn.free()"
| "直接拥有" : principle "A8.2" "n.start() 把 Task.of 转到 n 的根，free 后若仅因任务没有实例方法体而保留它，就让它越过该绑定。"
| "或正在执行" : worded "对实例方法也可以只在下次用 self 时检查。改为绑定终止就停，避免一个没有后续信号的实例方法永远挂在他人的根下。SleepingSelf 的等待也不恢复。若真实代码需在失去实例后完成纯计算再议。" "class N extends Node:\n\tsignal go()\n\tasync func run() -> void:\n\t\tawait go\n\t\tprint(1)\nasync func see(t: Task[void]) -> void: print(await t.settled())\n@reflect func f() -> void:\n\tvar n := N.new()\n\tvar w := see(n.run())\n\tn.free()"
| "**自身隐式接收者" : worded "捕获 self 的异步 lambda 也可以随所捕获的绑定终止，如 LambdaGone 中只有不依赖节点的闭包恢复。本句只列实例方法，没明说捕获 self 的异步 lambda。按 §3.3.5 的按值捕获和 §3.4.1 对方法与 lambda 的区分，把捕获的 self 与捕获的其他对象一样处理，不另附取消条件。只要任务仍归活的调用者，就能先打印 woke，实际访问失效成员才报 BindingTerminated。若迁入代码依赖节点销毁后闭包绝不再执行，再议。" "class Bell:\n\tsignal go()\nclass Panel extends Node:\n\tvar shown := 0\n\tfunc start(c: Bell) -> Task[void]:\n\t\tvar co := async func() -> void:\n\t\t\tawait c.go\n\t\t\tprint(\"woke\")\n\t\t\tshown += 1\n\t\treturn co.call()\n@reflect func f() -> void:\n\tvar c := Bell.new()\n\tvar p := Panel.new()\n\tvar t := p.start(c)\n\tp.free()\n\tc.go.emit()" unlike LambdaGone

clause "5.3.3c" "0c4fd7e74f7f"
| "`AWAITED_FREED = 2`" : worded "来源消失也报 1，或无期限挂起。单列 2 让观察者知道仅等待条件消失，执行实例可能仍有效。若真实项目只关心是否取消再议。" "class N extends Node:\n\tsignal done()\n\tfunc start() -> Task[void]:\n\t\tvar t := Task.of(done)\n\t\tt.detach()\n\t\treturn t\nasync func watch(t: Task[void]) -> void: print(await t.settled())\n@reflect func f() -> void:\n\tvar n := N.new()\n\tvar w := watch(Task.of(n.done))\n\tn.free()"
| "任务在 `Task.of" : worded "也可以在等待者实际取值时再验来源。认领就固定本次输入，核验中重入销毁来源不会让已收到的值改成取消。若来源必须活到消费结束再议。" "class S extends Node:\n\tsignal go(n: int)\nasync func see(t: Task[int]) -> void: print(await t.settled())\n@reflect func f() -> void:\n\tvar s := S.new()\n\tvar t := Task.of(s.go)\n\ts.go.emit(3)\n\ts.free()\n\tvar w := see(t)"
| "有签名脚本信号" : principle "A6.3" "卸下再挂同名信号，新的参数声明和权限未必相同。原签名只证明旧绑定，不能拿新声明的投递恢复旧票。" unlike AwaitReattach
| "宿主原生信号" : fact NativeWait
| "裸 `Signal`" : fact AwaitReattach
| "中途仅卸载" : fact AwaitReattach

clause "5.3.3d" "3027ffcf2501"
| "**同次事件优先级" : worded "先记来源消失，或由祖先先覆盖全树。先取本人直接失去的执行依据，再取本人直接失去的来源，最后才继承，避免遍历次序改变结果。例中释放父节点，等父节点自己的信号得 1。改等子节点的信号则得 2，因父节点在预删除通知里先删除子节点，稍后才卸下自身脚本（6b1d992 scene/main/node.cpp:282,308-312、core/object/object.cpp:138-151）。一次 free 可有先后两次失效。Tasks.nearest 沿本人到祖先的链找最近直接原因，同层绑定优先。证明以事件边界已知为限，不替宿主决定两个通知是不是同一次失效。若诊断需要保留全部同时原因再议。" "class Bell extends Node:\n\tsignal go()\n\tasync func wait_for(b: Bell) -> void: await b.go\nasync func see(t: Task[void]) -> void: print(await t.settled())\n@reflect func f() -> void:\n\tfor own in [false, true]:\n\t\tvar p := Bell.new()\n\t\tvar c := Bell.new()\n\t\tp.add_child(c)\n\t\tvar w := see(p.wait_for(p if own else c))\n\t\tp.free()"
| "① 直接失去" : follows Tasks.nearest
| "先写入的直接" : worded "也可以让祖先覆盖孩子的直接原因，甚至容许随后发生的失效改写尚未发布的原因。选择同次先记直接失效，沿祖先传下的原因只填空位，保留本人直接丢失的来源。第一次封闭后不再改写。例中先释放来源再关闭根得 2，反过来得 1，后一次操作都没有改掉先前的结果。若诊断必须反映所有并发原因，再议。" "class SignalSource extends Node:\n\tsignal go()\nclass Owner extends Node:\n\tfunc start(s: SignalSource) -> Task[void]:\n\t\tvar t := Task.of(s.go)\n\t\tt.detach()\n\t\treturn t\nasync func see(t: Task[void]) -> void: print(await t.settled())\n@reflect func f() -> void:\n\tfor first in [true, false]:\n\t\tvar n := Owner.new()\n\t\tvar b := SignalSource.new()\n\t\tvar t := n.start(b)\n\t\tif first:\n\t\t\tb.free()\n\t\t\tn.free()\n\t\telse:\n\t\t\tn.free()\n\t\t\tb.free()\n\t\tvar w := see(t)"

clause "5.3.4.1" "1dddcac93cde"
| "**可重复等待" : names
| "任何 `Task" : worded "也可以只让当时已经登记的人同时等到本次完成。GDScript 通过 call 取得协程状态，完成后登记的 late 仍在等下一次 completed。这里把终局留在任务上，所有人都能再取同一结果，例中 late 也打印 7。若一次性资源无法按值重复交付，再议。" "signal go()\nasync func work() -> int:\n\tawait go\n\treturn 7\nasync func wait(t: Task[int], n: String) -> void:\n\tprint(n, \" \", await t)\nasync func outer(t: Task[int]) -> void:\n\tawait wait(t, \"one\")\n\tprint(\"outer one\")\n@reflect func f() -> void:\n\tvar t := work()\n\tvar a := outer(t)\n\tvar b := wait(t, \"two\")\n\tgo.emit()\n\tvar c := wait(t, \"late\")" unlike CompletionOrder
| "已发布终局" : worded "即使已有结果也排入下一帧。选择同步交付使重读不插入新的帧间变更，也与 BeforeSleep 的无挂起路径一致。若长串缓存命中饿死其他工作再议。" "signal go(n: int)\nasync func run() -> void:\n\tvar t := Task.of(go)\n\tgo.emit(1)\n\tprint(await t)\n@reflect func f() -> void: run().detach()" unlike CompletionOrder
| "成功复制" : principle "A3.6" "第二次 await t 仍要取得同一结果。若第一次交出的是唯一持有，丢掉第一份 Item 后第二次会读到已释放对象。按值复制不深拷贝共享对象。"
| "取消以相同" : worded "等待方也会取消，这是范围中明定的。也可一律给等待方 REQUESTED。保留来源原因使插入一层 await 不丢失信息，若项目要区分本人失效和沿等待链传播，再议。" "class S extends Node:\n\tsignal go()\nasync func wait(n: S) -> void: await n.go\nasync func watch(t: Task[void]) -> void: print(await t.settled())\n@reflect func f() -> void:\n\tvar n := S.new()\n\tvar w := watch(wait(n))\n\tn.free()"
| "失败传播原错误" : principle "A7.2" "await bad(0) 承诺交出整数，除零后不能像 AwaitFault 一样把 null 当成正常答复继续执行。迁入时要查依赖出错后仍继续的代码，§7.3.2 未单列。" unlike AwaitFault
| "并追加本次" : worded "只给源头位置。分别追加当前等待位置使两条路径都可追溯，不把另一条的路径并上来。若大量共享等待造成不可接受的诊断开销再议。" "async func bad(z: int) -> int: return 1 / z\nasync func see(t: Task[int]) -> void: print(await t)\n@reflect func f() -> void:\n\tvar t := bad(0)\n\tvar a := see(t)\n\tvar b := see(t)"
| "若 `await` 登记期间" : principle "A7.2" "若安装等待时回调已经交了 7，登记栈仍要接手安装答复。此时把同一个帧交给回调继续运行，原栈回来就会再次接手或释放同一批局部。未假设 Godot 的普通 connect 一定重入。"
| "登记返回后" : principle "A3.6" "安装失败同时收到取消也属于本链操作交还，先认失败，再查停止。否则同一个 connect 错误会因外层用了 await 而被吞掉。"
| "仍有资格" : principle "A3.6" "回到原帧时已有成功答复，与登记前已完成同样可以直接取。若挂回已消费的票，后来不会再有第二次发布。"
| "`t.settled()` 创建" : principle "A8.1" "观察任务由调用者启动。若交给 t，t 退出时恰要取消它，连成功观察都无法兑现。"
| "（先核验" : principle "A7.1" "工作线程对主线程的 t 建立观察，先装再验会把错线程的票留在 t 上。"
| "将 `t` 的成功" : given scope "要看它怎样结束就取它的终局"
| "（`t` 发生" : principle "A7.2" "除零既没有成功值也没有取消原因，settled 不能编造其中一个正常结果。"
| "或观察者自身" : principle "A3.1" "先取消 a = t.settled() 然后让 t 成功。若 a 把自身停止包装成 t 取消，就对仍会成功的 t 给出了假终局。"
| "取消等待者" : worded "同时取消被等者。把观察和所有权分开，取消第一位不会使同等地位的第二位也失去结果。若项目需要最后一位撤销时联动取消生产者，再议。" "signal go()\nasync func show(t: Task[void]) -> void:\n\tawait t\n\tprint(1)\n@reflect func f() -> void:\n\tvar t := Task.of(go)\n\tvar a := show(t)\n\tvar b := show(t)\n\ta.cancel()\n\tgo.emit()"
| "除非被等任务" : principle "A8.1" "await b.work() 同时启动和等待，work 仍是孩子，取消父任务要连它收齐。对已转交的 work 则只撤等待。" unlike CallerGone

clause "5.3.4.2" "321211161287"
| "**`Task.of`" : names

clause "5.3.4.2a" "1495f493637f"
| "这四种操作各自立即" : worded "推迟到第一次 await 才装票。立即登记使 Task.of 能接到调用后等待前的发射，delay 从调用计时，all 和 any 也不漏掉此前的胜负。若需惰性组合以免浪费大量未使用的登记再议。" "signal go(n: int)\nasync func run() -> void:\n\tvar t := Task.of(go)\n\tgo.emit(1)\n\tprint(await t)\n@reflect func f() -> void: run().detach()"
| "成功建立" : principle "A8.1" "入口只创建 Task.of 而不等它，若不归当前入口，入口一退留下的连接就没有收尾者。计时和两个组合任务同样如此。"

clause "5.3.4.2b" "0e050abc280a"
| "调用前输入" : principle "A7.1" "尚未取得有效来源或安装就没有本次等待，不能先交句柄再补装。"
| "信号源在登记前" : principle "A6.3" "取出 n.ready 后 n.free() 再做 Task.of，旧信号值不证明 n 仍活着。WaitDead 报两个错误，调用方仍继续。" unlike WaitDead
| "宿主 `connect`" : principle "A7.2" "Signal(c, \"nope\") 从未声明也没有旧连接，安装遭拒后若仍交句柄，就把根本没有订阅的等待当成有效。" unlike WaitNoSignal
| "`Task.delay` 秒数" : worded "负数按零计时，正无穷当无限等待，NaN 单列。这里限定非负有限时长，避免把计算错误变成意外到期或永不到期。代价是 Task.delay(cooldown - elapsed) 在超出冷却期时立即报错，GDScript 的 create_timer(-1.0) 单跑则在计时处理时到期。若工程常用负的剩余时长表示已经到期或需要无限等待，再议。6b1d992 scene/main/scene_tree.cpp:811-817,1784-1793，非有限数只核源码。" "@reflect func f() -> void:\n\tvar cooldown := 1.0\n\tvar elapsed := 2.0\n\tvar t := Task.delay(cooldown - elapsed)\n\tprint(1)"
| "或主循环" : principle "A6.3" "无 SceneTree 就没有所选服务，工作线程即便能创建主线程计时器，主线程超时也不能合法推进工作线程的挂起帧，已知不相容不能留到投递才发现。"
| "`Task.any([])`" : worded "空比赛永不完成也不捏造胜者。选择当场失败，让缺输入的调用可以定位，若需要不会自行完成的占位任务再议。" "async func run() -> void:\n\tawait Task.all([])\n\tprint(1)\n\tprint(await Task.any([]))\n@reflect func f() -> void: run().detach()"
| "或 `Task.all`" : principle "A7.1" "any([本线程已完成者, 外线程任务]) 若见首项就交付，会漏验第二项。all 先遇失败和 settled 只有一项也须验完整输入。"
| "**当场在调用点" : worded "交付一个已失败的任务。选调用点失败，输入或安装不成立时均未完成收养，后面的 print 不执行。若工程需要把安装错误也按任务统一转交再议。" "@reflect func f() -> void:\n\tvar t := Task.delay(-1.0)\n\tprint(1)"
| "并撤除" : principle "A7.1" "若安装第二张票失败，第一张也得撤除。没有成立的任务身份不能留下一笔未转交的失败账。"

clause "5.3.4.2c" "10e2bcac90a6"
| "`Task.of(s)`" : worded "只在直接 await s 时使用不能分享的专用等待。取同一协议使两个入口的签名、认领和来源失效完全一致，区别在何时建立。若直接等待确有不同的取消需求再议。" "signal go(n: int)\nasync func run() -> void:\n\tvar t := Task.of(go)\n\tgo.emit(1)\n\tprint(await t)\n@reflect func f() -> void: run().detach()"
| "**等待登记本身" : fact WaitSource
| "经宿主登记" : principle "A7.2" "两个 Task.of 同等一个信号，取消第一个不能使第二个也失去回调。仅 bind 两个不同票号仍撞同一基目标（ConnectBound，6b1d992 core/object/object.cpp:1624-1649,1713-1728）。WaitSlots 则可分别解除。"
| "（外方若从" : fact WaitSlots
| "登记前已发出" : fact WaitSlots WaitTween
| "首次有效投递" : worded "让最先拍到等待者的发射预留这张票，内层发射就不能认领。这里选正确线程上首次真正进入回调者，宿主直调与发射共用同一认领点，先前的错线程发射也不会吞票。代价是先发 1 的监听者重入发 2 时，等待者拿到 2。GDScript 在回调前断开等待连接，得到 1。§7.3.2 未单列递归发射的值变化。若迁入代码依赖外层的值，再议。" "signal s(v: int)\nfunc echo(v: int) -> void:\n\tif v == 1: s.emit(2)\nasync func waits() -> void: print(\"waiter \", await s)\n@reflect func f() -> void:\n\ts.connect(echo)\n\twaits().detach()\n\ts.emit(1)" unlike WaitNested NativeNested
| "**先原子摘票认领" : principle "A7.1" "同一回调既可被直调又可在快照中到达。若验参期间交权却还没认领，第二次进入可以抢先提交另一个值。错线程不满足进入前提。"
| "（同时解除" : principle "A3.6" "按上面的来源依赖截止点，收到 3 后即使销毁来源，也不能再凭来源丢失把这次交付改成取消。"
| "再按静态签名" : principle "A5.3" "外方给标成 int 的信号送字符串，若照 AwaitWrong 直接写入，后面 n + 1 就接到错误类型。按所有形参整批验收。" unlike AwaitWrong
| "有签名信号零参" : worded "与裸等待一样给 NIL。选 void 与无返回值调用一致，不把没有载荷当一个可传递的值。若通用信号管线确需把无参结果存入 Variant 再议。" "signal go()\nasync func run() -> void:\n\tawait go\n\tprint(1)\n@reflect func f() -> void:\n\tvar t := run()\n\tgo.emit()" unlike AwaitNothing
| "单参得该值" : fact EvalOrderAwait
| "多参得" : given scope "多参信号等待产生的只读记录" unlike AwaitMany
| "**裸 `Signal` 零参" : fact WaitShape AwaitByEmitted
| "单参得该" : fact WaitShape
| "两参及以上" : fact WaitShape
| "（实参类型违约" : principle "A7.2" "一旦认领了错误的字符串投递，不能用下一次的整数替它掩盖违约，已成立的等待负责失败。" unlike AwaitWrong
| "若信号源一直" : fact WaitTween

clause "5.3.4.2d" "47cad3b45a1e"
| "`Task.delay(sec)`" : principle "A2.1" "树外节点或静态函数也能取到主循环的计时器。只因没有入树就拒绝 Task.delay(0.0) 挡不住任何额外错误。"
| "但必须在调用点" : principle "A6.3" "线程归属限制下，后台加载的代码不能凭主循环存在就推断 timeout 会回到加载线程。6b1d992 scene/main/scene_tree.cpp:730,794-817 在处理树的线程投递。"
| "使用默认" : worded "暂停时也暂停倒计时，或改用物理帧、不受缩放的时钟。取 create_timer 的默认参数，避免同一倒计时只因改写而换时钟。若项目需要别的时钟可复议。6b1d992 scene/main/scene_tree.cpp:661,730,794-817,1784-1793,1942。单跑暂停、缩放为零时 0.001 仍余 0.001，恢复缩放后到期，物理帧分支只核源码。" "async func run() -> void:\n\tawait Task.delay(0.0)\n\tprint(1)\n@reflect func f() -> void:\n\trun().detach()\n\tprint(0)"
| "即使 `sec == 0.0`" : worded "零秒直接完成。仍要求实际的计时处理，避免把给调用者的让出机会优化掉。单跑 create_timer(0.0) 先结束同步调用才超时，未要求跨过完整一帧。若代码需要无条件立即完成的零延时再议。" "async func run() -> void:\n\tawait Task.delay(0.0)\n\tprint(1)\n@reflect func f() -> void:\n\trun().detach()\n\tprint(0)"
| "或被外部" : principle "A6.3" "ManualTimeout 与 ManualCallback 分别手动发 timeout 和调用取出的回调，GDScript 等待者都恢复，time_left 仍为 100 秒。只有进入回调不能证明已经过 6b1d992 scene/main/scene_tree.cpp:811-817 的到期处理。没有实测取到语言的私有计时回调。" unlike ManualTimeout ManualCallback
| "撤票不要求" : principle "A3.1" "取消等待只撤本票。树仍持有计时器（6b1d992 scene/main/scene_tree.cpp:1784-1793），若要求它同时销毁，其他订阅者就失去各自的超时。"

clause "5.3.4.2e" "dfe32b0be1ed"
| "`Task.all(ts)`" : worded "到每次发布时重读 ts。固定调用时的成员和位置，后来改写数组不让老票代表另一个任务。若需要可增删的动态等待组再议。" "signal go()\nasync func run() -> void:\n\tvar ts := [Task.of(go)]\n\tvar a := Task.any(ts)\n\tts.clear()\n\tgo.emit()\n\tprint(await a)\n@reflect func f() -> void: run().detach()"
| "（允许同一" : principle "A2.1" "any([t,t]) 可按下标裁定，all 两项也会同成同败，拒绝重复只会让两路任务偶然共用缓存时失败。"
| "**一次性核验" : principle "A7.1" "空以外的 ts 可能直到最后一项才发现外线程任务。不能只验前缀就提交一个胜者或留下部分登记。"
| "且**仅观察" : principle "A8.2" "同一个 t 可同时参加两次比赛，组合器既不是实例根也没有得到显式移交，不能抢走原归属。"
| "不自动取消" : worded "胜者出现就停掉其余输入。选只撤自己的票，另一个等待者仍能拿到落选的 x，超时方可按自己的权限显式取消。若工程需要成组竞速并清退输家再议。" "signal a()\nsignal b()\nasync func run() -> void:\n\tvar x := Task.of(a)\n\tvar y := Task.of(b)\n\tvar r := Task.any([x, y])\n\tb.emit()\n\tprint(await r)\n\ta.emit()\n\tprint(await x.settled())\n@reflect func f() -> void: run().detach()"
| "`Task.all([])`" : worded "与空 any 一样报错。全体成功不欠任何一项，直接通过使批量任务数为零也能继续。若空组在实际工程普遍表示漏装再议。" "async func run() -> void:\n\tawait Task.all([])\n\tprint(1)\n\tprint(await Task.any([]))\n@reflect func f() -> void: run().detach()"
| "`Task.all` 遇取消" : worded "等最后一项才传回首个不成功结果。提前决定避免一个永远不来的信号遮住已有的取消或失败。若资源管理要求即使失败也等每一项再议。" "signal go()\nasync func run() -> void:\n\tvar t := Task.of(go)\n\tvar u := Task.of(go)\n\tvar r := Task.all([t, u])\n\tt.cancel()\n\tprint(await r.settled())\n@reflect func f() -> void: run().detach()"
| "全成功才成功" : principle "A6.1" "还有一项没结束，它仍可能除零，不能先宣称全都成功。"
| "`Task.any` 取首个" : worded "只竞速成功者，首个取消不能获胜。取最早终局让只有取消的比赛也有确定答复，失败也不用等其余。若工程常要第一个可用结果再议。" "signal go()\nasync func run() -> void:\n\tvar t := Task.of(go)\n\tvar r := Task.any([t])\n\tt.cancel()\n\tprint(await r.settled())\n@reflect func f() -> void: run().detach()"
| "成功返回" : worded "返回获胜任务本身。选从零起的位置使不同结果类型也能定位到原始输入。若调用者经常必须长期保留异质数组才能利用下标，再议。" "signal a()\nsignal b()\nasync func run() -> void:\n\tvar x := Task.of(a)\n\tvar y := Task.of(b)\n\tvar r := Task.any([x, y])\n\tb.emit()\n\tprint(await r)\n\ta.emit()\n\tprint(await x.settled())\n@reflect func f() -> void: run().detach()"
| "取消或失败" : principle "A3.6" "既选终局竞速，取消与失败也按直接等待传回，否则 any([t]) 会把失败改成成功下标。"
| "**调用时若已有" : worded "保留历史发布序，或同次命中选最大下标。取最小位置，结果只看快照和现有终局，重复输入也按这一顺序。例中 y 先结束仍选 x，all 若先看到取消后看到失败也按位置选，不套用所有者的错误优先级。若要复盘调用前的比赛再议。" "signal a()\nsignal b()\nasync func run() -> void:\n\tvar x := Task.of(a)\n\tvar y := Task.of(b)\n\tb.emit()\n\ta.emit()\n\tprint(await Task.any([x, y]))\n@reflect func f() -> void: run().detach()"
| "决定结果或停止" : principle "A7.2" "any([快任务, 永久信号]) 决定后若仍保留有效观察，后来的发射可能二次进入且闲置登记一直占用资源。只撤观察，不撤来源本身。"

clause "5.3.4.3" "82352fb66aa5"
| "**波次优先发布" : names
| "每次起始发布" : fact EmitFromWaiter
| "建立本批独立" : unreasoned "signal go()\nasync func wait(t: Task[void], i: int) -> void:\n\tawait t\n\tprint(i)\n@reflect func f() -> void:\n\tvar t := Task.of(go)\n\tvar a := wait(t, 1)\n\tvar b := wait(t, 2)\n\tvar c := wait(a, 3)\n\tgo.emit()\n§5.3.4.3 要求每批队列独立，未明说在 wake 中恢复的普通任务正常完成时，新批的 wake 与旧批余项谁先执行。显式重入发射时 EmitFromWaiter 与这里都在发射返回前恢复内层。若 1 等完 t 就直接返回，3 等 1，2 也等 t，按 A1.2 和 WaitChain 应在继续旧批前处理 3，得 1、3、2。实跑 1、2、3，调换 2 和 3 的登记次序仍然如此。只有组合器能在本批 wave 追加，不能由此推定跨批先后。" unlike WaitChain CompletionOrder
| "任务 `t` 收尾" : principle "A7.1" "若发布失败后、摘边前就让等待者重入收尾，父表会把已发布的 t 又当成活孩子收一次。"
| "此后所有者" : worded "所有者保留成功结果到自己退出。选让最后一份任务引用放手时就释放任务所持的结果，长循环不必积累已丢弃的返回对象，已由等待者复制出去的值另计。若真实程序依赖父范围延长结果寿命再议。" "async func make() -> Item: return Item.new(\"x\")\n@reflect func f() -> void:\n\tvar t: Task[Item]? = make()\n\tt = None\n\tprint(1)"
| "若任务失败" : principle "A7.1" "若先唤醒再挂账，重入的 detach 可能转走一个空账，回来后原父亲仍因已转出的任务失败。两次同源失败也要靠任务身份区分。"
| "仍在同一段" : worded "边扫描边恢复普通票。先取齐能立即决定的组合结果，普通等待者插队发 b 也不能翻转已可发布的嵌套比赛。例中 j、m、n 给 0、1、0，先恢复 earlier 会让 n 给 1。若低延迟回调需要抢在组合前再议。" "signal a()\nsignal b()\nasync func earlier(t: Task[void]) -> void:\n\tawait t\n\tb.emit()\nasync func run() -> void:\n\tvar x := Task.of(a)\n\tvar y := Task.of(b)\n\tvar w := earlier(x)\n\tvar j := Task.any([x,x])\n\tvar m := Task.any([j,x])\n\tvar n := Task.any([j,y])\n\ta.emit()\n\tprint(await j, await m, await n)\n@reflect func f() -> void: run().detach()"
| "**按登记顺序" : fact CompletionOrder WaitChain WaitOrder
| "取出并扫描全部" : principle "A3.6" "已选整批扫描，不能在遇到第一张可决定的 any 票时就停下，否则同一次发布还在后面登记的普通等待者或者另一个 any 会永远错过结果。"
| "后来的观察者" : principle "A3.6" "发布后再等即使旧 wake 尚未走完，也属已发布终局的重读。否则在首位等待者里再等同一个 t 会错过唯一一次发布。" unlike CompletionOrder

clause "5.3.4.3a" "3c3f75d29c75"
| "**扫描**" : names
| "跳过已撤销" : principle "A6.3" "两次登记等同一个 t，第二位已经被取消。快照还含它的票号，不证明还有恢复资格。"
| "普通 `await`" : worded "入队时就把整个帧和恢复权交给队列。只排票号让前一位仍能取消后面的人。若需要同时提交所有观察者的恢复再议。" "signal go()\nvar last: Task[void]? = None\nasync func a(t: Task[void]) -> void:\n\tawait t\n\tlast.unwrap().cancel()\nasync func b(t: Task[void]) -> void:\n\tawait t\n\tprint(1)\n@reflect func f() -> void:\n\tvar t := Task.of(go)\n\tvar x := a(t)\n\tvar y := b(t)\n\ty.detach()\n\tlast = y\n\tgo.emit()"
| "对 `any`" : principle "A3.6" "每个下标代表一项，all([x,x]) 两票都得处理，any 同次命中只认最小下标，settled 只有一项。若把同源的两票只处理一张又按两项等，all 永远不结束。"
| "一旦能决定" : principle "A7.1" "x 先于 y 决定 any([x,y]) 时，保留另一张可认领的票或继续开放会使后来的 y 或 cancel 抢改候选。"
| "并将它追加" : worded "立刻递归发布。追加到尾部让同源的直接后继先于孙辈，例中 x 决定 j、h，j 决定的 k 应排在 h 后，故 r 得 1。实跑得 0，先建 h 再建 k 才得 1，二者的所有者都还开放。若真实项目依赖深度优先通知再议。" "signal go()\nasync func run() -> void:\n\tvar x := Task.of(go)\n\tvar j := Task.any([x])\n\tvar k := Task.any([j])\n\tvar h := Task.any([x])\n\tvar r := Task.any([k,h])\n\tgo.emit()\n\tprint(await r)\n@reflect func f() -> void: run().detach()"
| "**扫完整批" : worded "每决定一个就发布再接着扫描。扫完整批避免 j 抢到尚未扫描的 x 前面，例中 m 由第二个输入 x 决定。若需要组合器有高于直接输入的优先权再议。" "signal a()\nsignal b()\nasync func earlier(t: Task[void]) -> void:\n\tawait t\n\tb.emit()\nasync func run() -> void:\n\tvar x := Task.of(a)\n\tvar y := Task.of(b)\n\tvar w := earlier(x)\n\tvar j := Task.any([x,x])\n\tvar m := Task.any([j,x])\n\tvar n := Task.any([j,y])\n\ta.emit()\n\tprint(await j, await m, await n)\n@reflect func f() -> void: run().detach()"

clause "5.3.4.3b" "4363eaeded07"
| "**先处理 `wave`" : follows Tasks.precedence
| "从队首" : worded "把刚决定的组合插在之前已排队的项前面。沿用上述队尾约定，直接后继 h 不被后来决定的 k 越过。Tasks.precedence 证明给定各组合票对发布历史的决定，无交权时增删或移动普通票不改变任意层组合的发布顺序，不推导各票的决定，也不涵盖实际交权。若必须优先向深层传递再议。" "signal go()\nasync func run() -> void:\n\tvar x := Task.of(go)\n\tvar j := Task.any([x])\n\tvar k := Task.any([j])\n\tvar h := Task.any([x])\n\tvar r := Task.any([k,h])\n\tgo.emit()\n\tprint(await r)\n@reflect func f() -> void: run().detach()"
| "若收尾需要" : principle "A3.6" "j 放手时析构发 b，和普通回调发 b 一样另起一批。尚未发布的 j 不能阻止这一次 b 先到。"
| "尚在释放" : principle "A8.1" "组合器也要等仍归它的工作收齐。若只凭候选就向上游交付，尚未完成的清理和失败裁定都被跳过。"
| "暂不能完成" : worded "挂起整批等受阻项。另批继续让其他已经可用的答复能交还，尤其首项正等栈下帧退回时，原批不能就地等待。若可重入清理下也必须保持单批顺序再议。" "signal a()\nsignal b()\nasync func earlier(t: Task[void]) -> void:\n\tawait t\n\tb.emit()\nasync func run() -> void:\n\tvar x := Task.of(a)\n\tvar y := Task.of(b)\n\tvar w := earlier(x)\n\tvar j := Task.any([x,x])\n\tvar m := Task.any([j,x])\n\tvar n := Task.any([j,y])\n\ta.emit()\n\tprint(await j, await m, await n)\n@reflect func f() -> void: run().detach()"

clause "5.3.4.3c" "9ce2cd713377"
| "**再处理 `wake`" : names
| "本批 `wave` 排空" : follows Tasks.exhausts
| "按入队顺序" : worded "队尾先恢复。仍按登记顺序入队和恢复，使先注册的取消逻辑能阻止后面的正文。Tasks.exhausts 只数一批有限票、无交权的队列，消费一票至多产生一个后继，初始队首次序保留。普通票要逐项交还，用户代码不返回、不断重入或互等时不保证整次执行结束。若实际工程需要相反的优先级再议。" "signal go()\nvar last: Task[void]? = None\nasync func a(t: Task[void]) -> void:\n\tawait t\n\tlast.unwrap().cancel()\nasync func b(t: Task[void]) -> void:\n\tawait t\n\tprint(1)\n@reflect func f() -> void:\n\tvar t := Task.of(go)\n\tvar x := a(t)\n\tvar y := b(t)\n\ty.detach()\n\tlast = y\n\tgo.emit()"
| "逐票核验" : principle "A6.3" "先恢复者可以重入并取消 last，先前扫描时该票有效不能保证轮到它时仍有效。认领前也要验当前线程。"
| "仍在登记栈" : principle "A7.2" "登记入口还拿着原帧，不能交给 wake 再进一次。已睡眠的帧也只能由一次摘票交出，否则旧副本能重放同一段用户代码。"
| "若当前线程" : worded "只限普通调用，恢复不计层。恢复压在发射者的调用栈上（DepthSteps），也占一层，因此沿用同一 1024 界限。6b1d992 modules/gdscript/gdscript_vm.cpp:474-494、modules/gdscript/gdscript_function.h:461 的 2048 层另有限制，没有把溢出写成 asked。若栈预算或实际调用深度改变再议。" "signal go()\nasync func run() -> void:\n\tawait go\n\tprint(1)\nfunc g(n: int) -> void:\n\tif n == 0: go.emit()\n\telse: g(n - 1)\n@reflect func f() -> void:\n\tvar t := run()\n\tg(1022)"
| "将超深" : principle "A7.2" "第 1024 层发 go，若把恢复失败交给发送者，挂起帧就没有接手者。由等待任务清掉未进正文的现场，后面每张票再独立判定，不保证后面一定有可用深度。"

clause "5.3.5" "5b0cda51d4be"
| "语言内信号连接" : names
| "未标 `@reflect`" : principle "A3.5" "若私有信号也登记到按名可查的宿主表，拿到 Object 者就能从连接列表取得未经授权的回调。内部表隔开这项能力，具体数据结构不限。" unlike SourceDrops
| "按 `(绑定 b, 信号声明)`" : principle "A6.3" "换绑后同名 go 的参数可从 int 变为 String。沿用旧表会把新载荷交给只接整数的旧函数。宿主按对象和名字认（6b1d992 core/variant/callable.cpp:490-504）。" unlike SignalAgain AwaitReattach
| "（宿主原生信号" : names
| "行为对齐" : unreasoned "signal s(v: int)\nfunc once(v: int) -> void: print(\"once \", v)\nasync func waits() -> void: print(\"waiter \", await s)\n@reflect func f() -> void:\n\ts.connect(once, CONNECT_ONE_SHOT)\n\tvar t := waits()\n\tset_block_signals(true)\n\ts.emit(1)\n\tprint(\"blocked \", s.is_connected(once))\n\tset_block_signals(false)\n\ts.emit(2)\n§5.3.5 没说宿主 set_block_signals 是否也屏蔽内部表。若对齐覆盖该开关，屏蔽时既不投递也不耗普通单次连接和等待票，解开后均收到 2（6b1d992 core/object/object.cpp:1256-1259）。若只管宿主通道，内部仍收到 1。例中内部的单次连接和等待收到 1，标 @reflect 才收到 2。另试普通连接，内部听到 1、2，标 @reflect 只听到 2。A1.2 支持前者，若要排除内部表须明定偏离。" unlike BlockListener BlockWait
| "信号源绑定" : principle "A7.2" "卸下脚本即不再有该私有表的合法入口。若等计数自行减完，曾经 connect 两次的闭包会一直留住绑定的 Item。立即清表是撤资格，禁止重入时的实际放手按第 6 条推迟。SourceDrops 中宿主连接却留到对象死亡。" unlike SourceDrops

clause "5.3.5.1" "50653c480202"
| "**单目标唯一槽" : names
| "每次 `connect`" : principle "A6.3" "s 保存后可能已卸下来源。此前连到过同名信号不能证明这次仍有效。ConnectGone 的裸信号返回错误码 3 且报错，有签名入口不能交这个码当成功。" unlike ConnectGone
| "线程及" : principle "A7.1" "主线程正在运行接收者任务，工作线程再为其异步方法加计数，若先加后验，一次失败请求也改变了断开的次数。按本节线程约定必须先验。" unlike ConnectWorker
| "本次标志" : principle "A7.1" "动态标志改变实参列。hit() 不能接追加的 Object，即使是计数请求也须在改表前核验，否则不合法请求能延长旧连接寿命。BadFirst、BadCount 均接受，AppendOrder 显示发送者在绑定尾参之前。" unlike BadFirst BadCount
| "同一信号对同一" : fact ConnectBound ConnectCopies CountFirst
| "保留首次连接" : fact CountFirst CountOnce
| "与调用域" : principle "A3.5" "把有返回值的 f 作为丢弃结果的订阅交出，再用另一授权计数，不能让已经交给宿主的桥因此获得返回 f 结果的权利。"

clause "5.3.5.1a" "512d59c10aa8"
| "首次 `connect` 不带" : fact CountFirst
| "带该标志" : fact CountTwice CountOnce

clause "5.3.5.1b" "d61be7231002"
| "对已连接目标" : fact CountFirst CountTwice
| "不带则报" : principle "A1.3" "6b1d992 core/object/object.cpp:1624-1631 明报错误。s.connect(f.bind(1)) 后换绑 2 仍撞同一槽，首笔带计数也不豁免。有签名调用不返回 Error 码，若照旧继续就把失败当成功，依 A7.2 在此中止。" unlike ConnectDuplicate CountDuplicate
| "携带则仅将" : fact CountFirst CountTwice CountOnce
| "（保留首笔" : fact CountFirst CountOnce
| "与授权调用域" : principle "A3.5" "只增加同一槽的引用数，不可把丢弃结果的桥升级成有返回值的 Callable。"
| "也不会" : fact CountFirst CountOnce

clause "5.3.5.1c" "d054273fddce"
| "`is_connected(f)`" : fact AsyncListener
| "并按同一连接目标" : fact AsyncListener ConnectBound
| "（经 §6.3.3" : principle "A3.6" "重新交出实例方法的桥才能按原目标断开。若只按新桥地址哈希，同一个 hit 连接后经另一个桥查不到。AsyncListener 验证基目标，未问自定义桥。"
| "`is_connected(f)` 只要" : fact ConnectBound CountTwice
| "`disconnect(f)` 对不存在" : principle "A1.3" "6b1d992 core/object/object.cpp:1704-1713 明列错误。空表上 disconnect 后若继续 print(1)，无返回值的调用者无法知道解除失败，依 A7.2 受控中止。" unlike NoConnection
| "存在则将" : fact CountTwice CountRelease
| "若 `<= 0`" : fact DisconnectAgain CountRelease
| "（故" : fact CountFirst

clause "5.3.5.2" "459155ccbe9e"
| "**`emit` 快照" : names

clause "5.3.5.2a" "a1f3c27c952d"
| "`s.emit(args...)` 先求完" : fact EmitChange
| "并核验实参" : principle "A7.1" "若 s 声明 int 却送进字符串就先扣单次连接，核验失败时会丢掉原连接。EmitCheck 的无类型目标甚至收到字符串。" unlike EmitCheck
| "拍下当前" : fact EmitChange EmitGone SnapshotClean SnapshotDrops

clause "5.3.5.2b" "453bbc572247"
| "**在进入任何" : fact OnceAgain EmitRecur
| "先在**无交权段" : principle "A7.1" "若先移除第一个 one-shot 就能重入 emit，尚未扣减的第二个会在内外两轮各投一次。必须先使整批的表状态一致。"
| "对快照中首笔" : fact CountFirst CountOnce PersistGame AppendOrder
| "普通连接" : worded "把等待也算作普通单次连接，像 GDScript 那样在进入任何回调前一并断开。这里仅对普通槽预扣，等待在正确线程投递时才认领，避免错线程先扣掉仍有效的等待。内层发射于是能先唤醒等待者，外层已选中的普通单次回调仍收到 1。若要预留外层的值且能在宿主侧同时保证错线程不吞票，再议。" "signal s(v: int)\nfunc echo(v: int) -> void:\n\tif v == 1: s.emit(2)\nfunc once(v: int) -> void: print(\"once \", v)\nasync func waits() -> void: print(\"waiter \", await s)\n@reflect func f() -> void:\n\ts.connect(echo)\n\ts.connect(once, CONNECT_ONE_SHOT)\n\twaits().detach()\n\ts.emit(1)" unlike NestedOnce WaitNested
| "整批完成一次" : fact OnceAgain CountOnce
| "**整批改表" : worded "像宿主一样逐项删表时就减持该项。分开改表和放手，使任何可能观察引用变化的重入都看见扣完的表。快照另持副本，减表内持有不等于析构。6b1d992 core/object/object.cpp:1290-1313,1391-1400,1724-1728。SnapshotClean 在最后回调后依次析构，SnapshotDrops 的临时槽还会留住第二个。若能证明放手无可观察效果，可合并这两步。" "signal go()\nfunc hit(x: Item) -> void: print(x.name)\nfunc install() -> void: go.connect(hit.bind(Item.new(\"x\")), CONNECT_ONE_SHOT)\n@reflect func f() -> void:\n\tinstall()\n\tgo.emit()\n\tprint(1)"
| "（若某连接" : fact CountOnce
| "发送期间" : fact EmitChange OnceAgain

clause "5.3.5.2c" "4ce53cce81a1"
| "**独立投递入口" : names
| "依次" : fact EmitChange WaitOrder
| "向快照中的目标" : unreasoned "class Bell:\n\tsignal go()\nvar kept: Bell? = None\nfunc drop() -> void: kept = None\nfunc see(x: Object) -> void: print(is_instance_valid(x))\n@reflect func f() -> void:\n\tkept = Bell.new()\n\tvar s := kept.unwrap().go\n\ts.connect(drop)\n\ts.connect(see, CONNECT_APPEND_SOURCE_OBJECT)\n\ts.emit()\n§5.3.5 没写发射是否自行持有 RefCounted 发送者、持有到何时。先把信号存到 s，首个回调释放最后一份外部引用。按 A1.2 应像宿主一样保到投递结束并释放快照后（EmitSource、EmitNoAppend，6b1d992 core/object/object.cpp:1320-1322,1391-1400），即使不追加发送者也如此。实跑内部报 HoldRefused，标 @reflect 则打印 true。非计数节点另论，宿主调试版拒绝中途 free，发布版没有锁检查且仍访问发送者，:867-875,1365-1368,2396-2400 警告可能崩溃。按 A1.3 不以这条路径作保证，发布版未实跑。" unlike EmitSource EmitNoAppend EmitFree
| "（本轮快照" : fact EmitChange EmitGone
| "轮到时接收者仍有" : fact EmitChange EmitGone
| "**但快照对应" : principle "A6.3" "前一回调取消等待者或销毁其绑定，即使快照还有回调也已没有恢复资格。WaitRemoved 仍尝试恢复并报错，6b1d992 modules/gdscript/gdscript_function.cpp:274-286 在发布版只返回。" unlike WaitRemoved
| "`CONNECT_DEFERRED`" : worded "发射时先收养，再把正文推迟。到达才开入口，避免已排队但目标已失效的回调留下空任务。若工程需要在队列中就可取消的任务再议。单跑先断开仍投递 queued，call_deferred 随后执行，另一接收者已释放无输出。6b1d992 core/object/object.cpp:1361-1363、core/object/message_queue.cpp:84-116,258-267。" "class N extends Node:\n\tfunc hit() -> void: print(1)\nsignal go()\n@reflect func f() -> void:\n\tvar n := N.new()\n\tgo.connect(n.hit, CONNECT_DEFERRED)\n\tgo.emit()\n\tn.free()\n\tprint(2)"
| "到达前失效" : principle "A6.3" "排队后 n.free()，到达时原 n 已不在，不能凭入队时验证过就调用其方法。"
| "每个同步订阅者" : worded "让监听者借用发送者的范围。按独立入口选择，发送方再发 go 不能恢复已经退出的监听者遗留的孩子。§7.3.2 提到引擎虚函数，没有单列同步订阅者留下的工作。若项目必须共享一次投递的工作再议。" "signal go()\nsignal ping()\nasync func job() -> void:\n\tawait go\n\tprint(1)\nfunc start() -> void:\n\tvar t := job()\n@reflect func f() -> void:\n\tping.connect(start)\n\tping.emit()\n\tgo.emit()" unlike EntryReturned
| "特许连接" : worded "也开同步入口收养，返回时立即取消。直接给接收者的根，允许像 AsyncListener 一样在回调返回后等待第二个信号，不把工作寄托在发送者上。若需要发送方统一收齐异步订阅再议。" "signal go()\nsignal ping()\nasync func hit() -> void:\n\tawait go\n\tprint(1)\n@reflect func f() -> void:\n\tping.connect(hit)\n\tping.emit()\n\tgo.emit()"
| "单个订阅者" : worded "让同步订阅者的失败直接打断发射。以每次投递为独立错误边界，坏监听者不能挡住其他订阅者。SignalFailures 与 CallbackErrors 在错误后也继续，不能仅凭错误路径定规则。若项目依赖失败即中止的广播再议。" "signal go()\nvar z := 0\nfunc bad() -> void: print(1 / z)\nfunc hit() -> void: print(2)\n@reflect func f() -> void:\n\tgo.connect(bad)\n\tgo.connect(hit)\n\tgo.emit()\n\tprint(3)"
| "**不影响发送方" : principle "A3.6" "已定为独立入口，bad 除零既没有使第二个目标失效，也没有使发射自身失败。若跳过 hit 或发送方的 print(3)，就越过了这条错误边界。"

clause "5.3.6.1" "6822e14c7546"
| "**严格单线程" : worded "允许每次恢复换到投递线程，在任务外另行同步。选让一个任务及其子树只在一条线程上推进，使挂起前后的局部和回调不暗中换线程。若实际项目需要带同步契约的调度器迁移，再议。" "@reflect signal go()\nasync func wait() -> void:\n\tawait go\n\tprint(1)\nfunc send() -> void: go.emit()\n@reflect func f() -> void:\n\tvar t := wait()\n\tvar th := Thread.new()\n\tth.start(send)\n\tth.wait_to_finish()\n\tprint(0)\n\tgo.emit()" unlike WaitWorker
| "（任务归创建线程" : worded "统一归主线程，或在创建实例时就锁定根。选任务从启动即固定、根首次接管才固定，让主线程创建的实例也能在工作线程首次启动。若宿主要求更早绑定，须收紧相应入口。" "signal go()\nasync func wait() -> void: await go\nfunc work() -> void:\n\twait().detach()\n\tprint(1)\n@reflect func f() -> void:\n\tvar th := Thread.new()\n\tth.start(work)\n\tth.wait_to_finish()\n\tgo.emit()"
| "唯有 `root(b)` 下" : principle "A6.3" "即使当前没有正在执行的正文，旧挂起帧、有效票和在途回调各自都能再次触及旧线程状态。计时器还没投递就换绑会使同一根接受两条线程。"
| "且宿主允许" : principle "A7.2" "工作线程即使看到空根也不能据此操作只能由主线程使用的节点。没有同步时一次读空也不能排除另一线程同时接管。"
| "下一次接管才可" : worded "一旦接管就终身不换线程。空闲后在宿主许可和用户同步下可换，让后台工作结束后能把实例交还主线程。若实测有无法观察的在途调用再议。" "async func done() -> void: print(OS.get_thread_caller_id() == OS.get_main_thread_id())\nfunc work() -> void: done().detach()\n@reflect func f() -> void:\n\tvar t := Thread.new()\n\tt.start(work)\n\tt.wait_to_finish()\n\twork()"
| "既有挂起帧" : principle "A3.6" "挂起的 wait 仍属最初启动它的线程。若只因根下一次接手换线程就连旧票一起移走，已送出的回调还会回到原线程。"
| "严禁跨线程直接" : principle "A7.2" "工作线程不能在主线程正清理同一挂起帧时直接恢复、取消、转交或驱动它。仅有宿主连接并不提供任务表的同步，6b1d992 core/object/object.cpp:70-96,191-196,1361-1368 甚至不能保证每个扩展对象都有信号锁。" unlike WaitWorker
| "**也严禁跨线程" : worded "允许只读已发布终局，或引入跨线程同步观察。统一按任务创建线程判定，使同一段代码不会有时能等、有时出错，也不暗中把结果里的对象带到另一线程。若可证明结果和释放都能安全交给另一线程，再议。await、settled、all 和 any 包括已经决定结果的输入。" "async func done() -> int: return 7\nvar kept: Task[int]? = None\nfunc worker() -> void:\n\tvar a := kept.unwrap().settled()\n\tprint(1)\n@reflect func f() -> void:\n\tkept = done()\n\tvar th := Thread.new()\n\tth.start(worker)\n\tth.wait_to_finish()"
| "错线程操作" : principle "A7.1" "另一线程执行 t.cancel()，若先改 plan 再报错，主线程本来可恢复的等待已经被破坏。可读用于核权的线程凭据，不能先动所属线程的活表。"
| "**错线程进入" : principle "A7.2" "工作线程发 go 时无权执行主线程帧。不能把错归到没执行的等待者，更不能像 WaitWorker 一样直接恢复。报错只结束这次投递。§7.3.2 未单列在发射线程恢复的旧代码。" unlike WaitWorker
| "且严禁消耗" : principle "A7.1" "工作线程发一次后主线程再发，第一次失败不应拿走第二次的票或连接。6b1d992 core/object/object.cpp:1301-1313 的宿主 ONE_SHOT 在回调前就断开，不能单靠该标志实现。" unlike WaitWorker

clause "5.3.6.2" "1a772236724e"
| "**非重入区" : names
| "当对象销毁" : principle "A6.3" "卸载脚本时旧指针尚未换空就能进入扩展释放函数（6b1d992 core/object/object.cpp:145-151,1060-1062,1084-1086、core/object/script_language_extension.h:1037-1040）。此时再按旧绑定进入会接触正在析构的实例。对象析构另在 core/object/object.cpp:2402-2438 先清连接后调绑定释放，不能把两种终止视作同一回调。"
| "或发生在非任务" : principle "A7.2" "树外节点在工作线程 free，主线程的等待者仍有局部，不能在此线程代它拆栈。DropWorker 的 GDScript 局部在工作线程析构，6b1d992 modules/gdscript/gdscript.cpp:2084-2093 在清挂起实例时就放手。" unlike DropWorker
| "**第一步" : principle "A7.1" "n.free() 与主线程认领 n 的等待同遇时，不能让认领者看到已失效的绑定却仍能进帧。须同步提交准入和票的逻辑失效，没要求在这里逐份物理断开。"
| "不扫另一线程" : principle "A7.2" "当主线程尚在写入挂起现场，外线程直接扫它可能读到半份持有。主线程若在 wait_to_finish，工作线程又等主线程用户代码返回，双方就无法交还。此推演未运行互等脚本。"
| "不当场执行" : principle "A7.2" "最后一个 Item 的删除通知能回调刚被卸下的实例。在禁止重入的栈上执行就越过宿主允许的使用期，撤资格不能顺带放掉这份持有。"
| "第二步待所属线程" : worded "只封死旧入口，把释放留到帧末。在下一个允许交权的位置先清理，让 wait_to_finish 返回后的第一行业务代码就能观察到旧任务的析构。若实测阻塞时间不可接受，再议。树外节点的工作线程释放已单跑，未试宿主临界区和认领并发。" "class I:\n\tfunc _notification(n: int) -> void:\n\t\tif n == NOTIFICATION_PREDELETE:\n\t\t\tprint(OS.get_thread_caller_id() == OS.get_main_thread_id())\nclass N extends Node:\n\tsignal go()\n\tasync func run() -> void:\n\t\tvar i := I.new()\n\t\tawait go\n\t\tprint(1)\n\tfunc start() -> void: run().detach()\n@reflect func f() -> void:\n\tvar n := N.new()\n\tn.start()\n\tvar th := Thread.new()\n\tth.start(func(): n.free())\n\tth.wait_to_finish()\n\tprint(2)"
| "（**对工作线程退出" : principle "A7.2" "工作线程在 wait 挂起后直接退出，再等一次业务调用会永远留住 Item。Thread 实跑时在工作线程退出前在该线程析构（6b1d992 core/os/thread.cpp:60-66）。线程池只核 core/object/worker_thread_pool.cpp:599-604 的退出通知。编辑器卸载和扩展关闭未跑。6b1d992 main/main.cpp:5397-5418,5439,5445、core/register_core_types.cpp:440-444,492、core/extension/gdextension.cpp:875-877、core/object/object.cpp:2435-2440 表明部分对象晚于库卸载才析构，不能依赖其释放回调兜底。这里要求显式排空，未证明各个平台都有可用的最后入口。"


end Basis
