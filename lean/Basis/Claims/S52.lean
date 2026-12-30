import Basis.EngineLifecycle
import Basis.EngineEvaluation
import Basis.EngineTypes
import Basis.EngineAble
import Basis.Lifecycle

namespace Basis
open Godot

clause "5.2" "f7cfc41d655e"
| "具体类首次实际使用的静态初始化" : names
| "游戏与编辑器统一" : worded "游戏在装入时执行，编辑器等到实际使用。两边统一可让工具与游戏在相同的显式调用处读到配置。仅凭 A1.2 推不出两边都推迟。godot-global-project 10074898 的 _internal/plugins_enabler.gd:3-13 在 _static_init 启用三个插件，只装入脚本将不再启用它们。6b1d992 modules/gdscript/gdscript.cpp:803,889-894 在允许执行时随 reload 初始化，编辑器未实跑。" "class Config:\n\tstatic var started := Time.get_ticks_msec()\nfunc f() -> void: print(Config.started)" unlike StaticLoad
| "**按具体类" : principle "A3.6" "和 §2.7.3.3c 一样，别名指回同一份声明，不能为每种书写方式再建一份。"
| "（类声明 + 完整类型实参）" : principle "A6.1" "§2.7.3 的代入决定每个槽能接收什么值。Cache[int] 和 Cache[String] 的 Array[T] 不能共用一槽（§2.7.3.3c 所引 array_fixed），嵌套时包括外围实参。"
| "首次实际使用运行时状态" : worded "像 GDScript 那样，装入可运行的脚本就初始化。这里让只有类型依赖的脚本不执行用户初始化。代价是靠 preload 让 _static_init 向注册表登记的项目要显式安排登记，读取时钟、随机数或配置的时点也变了（§7.3.2 第 5 点）。例如 twitcher cba75d0b 的 addons/twitcher/auth/twitch_auth.gd:11 静态创建 TwitchLogger，addons/twitcher/logger/twitch_logger.gd:32-36 在构造中登记，上下文将到首次使用才出现。" "# registry.pet\nclass_name Registry\npub static var names: Array[String] = []\n# handler.pet\nstatic func _static_init() -> void: Registry.names.append(\"hit\")\n# main.pet\nconst Handler = preload(\"handler.pet\")\nfunc f() -> void: print(Registry.names)" unlike StaticPreload StaticLoad EnumRead
| "单份状态" : follows Lifecycle.once

clause "5.2.1a" "35246d15db95"
| "**触发静态初始化" : names

clause "5.2.1a1" "ba54b9fce657"
| "**创建真实脚本实例**" : worded "只访问静态成员才触发，构造本身不算。这里把创建对象也算作实际使用，实例初值可依赖类初始化的副作用。" "class C:\n\tstatic func _static_init() -> void: print(1)\nfunc f() -> void:\n\tprint(0)\n\tC.new()" unlike StaticLoad
| "构造函数值调用" : principle "A3.6" "§3.3 和 §4.2.3 的构造值仍执行同一次 new，不能因取值后再调用而漏掉类初始化。" unlike StaticMakeOrder
| "宿主挂载真实例" : principle "A3.6" "§5.1.2 的零参入口也要在该类上运行实例初值。单纯重设同一脚本而实例没变时没有这次创建（SameInstance）。" unlike StaticLoad
| "目标为实际" : principle "A6.1" "要运行的是实际类整条继承链的实例初值，_init 的声明层不足以确定这些初值属于谁。"
| "在显式实参与具名配置" : principle "A7.1" "§5.1.2 先取全部输入，早返后没有本次创建，也就没有它带来的首次使用。实参自身的触发另计。" unlike StaticMakeOrder
| "对象分配" : worded "先分配宿主对象，初始化失败再清理。这里把类状态当作分配的前提，失败时没有这次创建的原生对象要销毁。" "class N extends Node:\n\tstatic func _static_init() -> void: print(Performance.get_monitor(Performance.OBJECT_NODE_COUNT))\nfunc f() -> void: N.new().free()"
| "/实例初值" : unreasoned "class Hold:\n\tstatic var n: Node? = None\nclass B extends Node: pass\nclass A extends Node:\n\tstatic func _static_init() -> void: Hold.n.unwrap().set_script(B)\nfunc f(n: Node) -> void:\n\tHold.n = n\n\tn.set_script(A)\n\tprint(n is A)\n宿主对象已存在，只说早于实例初值，没说与建立 A 的绑定谁先。依 A3.6 可与 new 同序，StaticLoad 及 6b1d992 modules/gdscript/gdscript.cpp:889-894,160-176 也支持先静态后绑定。但 reload 时没有待挂的对象，不能据此断定重入后要覆盖 B，仍缺挂载答复规则（§5.1.2.2b3）。"
| "执行之前触发" : principle "A3.6" "宿主与语言内创建都必须在第一项用户初值之前取得可继续的答复，与建立绑定的相对时点另见上句。"
| "（沿用基类" : principle "A3.6" "继承来的 _init 不改变创建目标，InitChain 中叶类的成员也先初始化。"

clause "5.2.1a2" "c06f5176f08d"
| "**读写静态变量" : principle "A3.6" "在本节的首用约定下，读和写都要用同一份实际存储，写入还可能覆盖已建立的值。" unlike StaticMembers
| "或主动读取" : worded "常量装入时已有，读取一律不触发。§3.6.3 把需装入期计算或持有运行期对象图的常量也算作类的运行时状态。取表的元素也先读表，折叠不可抹掉这次使用。" "class C:\n\tconst ITEMS := [1, 2]\n\tconst FIRST := ITEMS[0]\n\tstatic func _static_init() -> void: print(0)\nfunc f() -> void:\n\tprint(C.FIRST)\n\tprint(C.ITEMS[0])" unlike StaticMembers
| "需运行时数据的类常量" : unreasoned "class C:\n\tenum E { X, Y }\n\tstatic func _static_init() -> void: print(\"C\")\nfunc f() -> void:\n\tprint(\"before\")\n\tprint(len(C.E.keys()))\n§2.1.4 将 E 作值定为只读字典，§3.6.3 明列的是免触发的枚举编号和必触发的容器类常量。缺少枚举名作值的字典是否也按后一类处理。实跑 before、C、2，若免触发就只有 before、2。EnumRead 在运行前已初始化，不能决定这里的选择。"
| "目标为**声明" : principle "A3.6" "沿用 §2.7.3.3c 与 §3.6.3。继承变量只有一槽（StaticVarShared），常量也只取声明类的一份，限定表达式自身另按 §4.1.1 求值。"
| "（经子类名" : fact StaticVarShared
| "**只触发" : principle "A3.6" "按声明类触发，再由 §5.2.2 确认其基类。只借子类的名字没有用到子类状态。GDScript 装入时子类已执行。" unlike StaticBase
| "在写入右值" : principle "A3.6" "按 §4.3.2 先求右侧。右侧自身第一次使用该类时由它触发，早返则没有左侧的使用。" unlike StaticOnWrite
| "实际接触槽位" : principle "A6.3" "本次依赖该类的槽之前就须取得可继续的答复，不能先读出未建立的值。"
| "或进入静态访问器" : principle "A3.6" "访问器本身是该类的静态方法，未必碰后备槽，和第 3 点一样在进入前确认。"

clause "5.2.1a3" "b2d08e785dd8"
| "**调用静态方法" : worded "只在方法实际访问存储时才初始化。这里以进入静态代码作为使用，方法即便没有读写静态变量也能依赖登记等副作用。" "class C:\n\tstatic func _static_init() -> void: print(1)\n\tstatic func g() -> void: print(2)\nfunc f() -> void: C.g()" unlike ClassTime
| "（含经静态方法值" : principle "A3.6" "经有签名方法值调用不改目标或进入条件，取值本身不执行。"
| "目标为**声明" : principle "A3.6" "与静态变量一样只使用本次实际选定声明的类。通过子类名使用原方法和覆盖它是两种目标。"
| "（按对象选取时" : principle "A3.6" "§2.3 在对象上选取方法时按实际类派发，沿用 StaticByObject、StaticAsValue 的选取结果。"
| "在全部显式实参" : principle "A7.1" "显式输入未齐时还没到静态调用的入口。GDScript 的静态初值早在调用表达式之前已执行。" unlike StaticCallOrder
| "与 `bind` 尾参" : principle "A3.6" "§3.3.4 的尾参在 bind 时已求值，到调用时与显式实参一起交付，不能再算一次。" unlike StaticCallOrder
| "**求值形参默认式" : principle "A3.6" "§4.1.1.1b1 的默认式是实际目标的代码，可能直接依赖类的副作用，和正文一样得等可进入的答复。"
| "及收养异步任务之前" : worded "先收养，把类初始化的失败交给新任务，调用方会拿到失败的句柄。这里按 §5.3.1 归为入口前提，失败留在调用方，连句柄也不产生。" "class C:\n\tstatic var z := 0\n\tstatic var x := 1 / z\n\tstatic async func g() -> void: pass\nfunc f() -> void:\n\tvar t := C.g()\n\tprint(1)"

clause "5.2.1b" "e81874be8d21"
| "**不触发静态初始化的操作**" : names
| "仅在类型" : principle "A2.1" "同 §2.7.3.3d，类型标注和代入只需声明，不能要求类已经成功执行。StaticPreload 中只为类型预载也执行了登记。" unlike StaticPreload
| "/`is`" : principle "A3.1" "判型依赖对象当前的类型身份与绑定，不依赖被问类的静态值。StaticTypes 中为判型预载的脚本已经执行。" unlike StaticTypes
| "/`as`" : principle "A3.6" "§3.1.3 动态取视图与 is 用同一身份判定。" unlike StaticTypes
| "获取 `Script`" : principle "A3.1" "取得脚本资源和使用类的运行时状态是两件事。§6.6.3 分开装入依赖与首次使用。" unlike StaticPreload
| "取静态方法值" : principle "A3.6" "§3.3 的取值只保存目标，调用时才进入该声明。GDScript 在取值前已运行。" unlike StaticMembers
| "或 `C.new`" : principle "A3.6" "取构造值也只保存目标，尚未创建实例。" unlike StaticMakeOrder
| "读取 §3.6.3" : principle "A3.6" "与第 2 点的选择配套。无身份且编译期已知的值不需访问运行时对象图。只交预载脚本的常量等同直接取 Script。" unlike StaticMembers StaticPreload
| "编辑器扫描声明" : principle "A3.6" "§7.1 仅读声明与反射清单不构成真实使用。6b1d992 modules/gdscript/gdscript.cpp:803,889-894 区分脚本能否运行，不能证明 tool 脚本扫描也免触发。编辑器未实跑。"
| "或创建占位实例" : principle "A3.1" "占位只有编辑数据，不是要运行实例代码的真实绑定。6b1d992 core/object/object.cpp:1065-1072 分开两条创建入口。"
| "外层类与内部类" : principle "A3.6" "§2.1.1 的嵌套只给名字，不自动使用另一具体类。若内部类继承外层或显式读其变量，仍由相应关系触发。" unlike StaticNested

clause "5.2.2" "c904e35b7480"
| "独立同步范围" : names
| "每个具体类状态" : worded "失败后允许下一位调用者重新尝试。这里把每次类状态的初始化看成单次操作，失败也留下终局，避免重复已经可见的效果。下文的『永久失败』与『绝不重试』同出这个选择。Lifecycle.permanent 和 once 只证这台状态机任意多步后的性质。" "class C:\n\tstatic var z := 0\n\tstatic func _static_init() -> void:\n\t\tprint(1)\n\t\tprint(1 / z)\nfunc f() -> void: print(C.z)\n# 宿主分两次调用 f。" unlike StaticFail
| "`Cold`" : principle "A3.1" "未使用与正在执行必须可区分，前者需要启动，后者已经有一次执行。"
| "`Running(τ, I)`" : principle "A3.1" "线程决定能否重入，范围决定归属。同一线程嵌套初始化两类时，两个范围不能互相领取孩子。"
| "`Ready`" : principle "A7.2" "完成后要区分可以交付与已经失败，不能向另一线程交出失败类的半成品。"
| "（永久失败" : follows Lifecycle.permanent unlike StaticFail StaticValueFail

clause "5.2.2.1" "f9cf97574264"
| "**独立同步范围" : names

clause "5.2.2.1a" "5f34f8ff1d87"
| "首个将状态" : principle "A7.1" "既已选定每份状态只启动一次，检查 Cold 与占位须一次提交。否则两线程可同时通过检查，各执行一次带外部副作用的初值。"
| "在实际触发线程" : worded "统一转主线程运行。这里与同步调用在原线程运行一致，避免后台加载真实资源要等主线程，而主线程正在等待该资源（§6.6.3）。StaticThread 也在发起重载的工作线程执行。" "class C:\n\tstatic var tid := OS.get_thread_caller_id()\nstatic func run() -> void: print(C.tid == OS.get_thread_caller_id())\n# 由工作线程首次调用 run。"
| "（不自动切主线程）" : fact StaticThread
| "开启一个**独立" : worded "像同步助手一样把孩子交给触发者，它若中途停止，就将该类永久记为初始化中断。这里另开同步入口，避免一次取消改写后来使用者的类状态，代价是未转交的孩子在本次初始化结束时就停止。" "class C:\n\tstatic func _static_init() -> void:\n\t\tvar t := later()\n\tstatic async func later() -> void:\n\t\tawait Task.delay(0.0)\n\t\tprint(1)\n\tstatic func g() -> void: pass\nasync func f() -> void:\n\tC.g()\n\tawait Task.delay(2.0)"

clause "5.2.2.1b" "cc646df9aa00"
| "**占住本类之前" : worded "先占本类再确认基类，并让正在初始化基类的线程通过等在那里的本类，GDScript 分文件时是这个次序（StaticFiles）。那样成败取决于先用到哪个类：例中 Derived 一对只在先读 Base.n 时成功，Later 一对只在先读 Later.c 时成功。这里先确认基类，前一对两种先后都得 6 和 5，后一对两种先后都报空槽，要把 late 挪到 made 前面。维护者 12-30 按品味选定。先占而不放行则两种选择都不能取：两个线程同时首用基类和派生类时，单线程下两种先后都正常的程序也会闭环失败，没有挡住错误的含义（A2.2）。" "class Base:\n\tstatic var n: int = Derived.m + 1\nclass Derived extends Base:\n\tstatic var m: int = 5\nclass Other:\n\tstatic var made: Other = Later.new()\n\tstatic var late: int = 5\nclass Later extends Other:\n\tstatic var c: int = Other.late + 1\nfunc f(base: bool) -> void:\n\tif base: print(Base.n)\n\tprint(Derived.m)\nfunc g(base: bool) -> void:\n\tif base: print(Other.late)\n\tprint(Later.c)" unlike StaticFiles StaticBaseReads StaticDerivedReads
| "先对直接脚本基类" : principle "A3.6" "沿继承链一层层确认，与实例从基类开始一致。StaticParent 的跨文件继承也是这个次序。但同文件把派生内部类写在前面时，StaticDerivedFirst 记录 outer、D、B。" unlike StaticDerivedFirst
| "返回后重新读" : principle "A6.3" "基类的初值和别的线程都可能在这期间初始化本类，进入时看到的 Cold 不能作占位的依据。"
| "基类的初值若用到" : principle "A3.6" "§5.2.1 的首次使用不问使用者是谁，基类的初值用到本类，和用到无关的类一样立即触发。从本类触发时，先做的就是对基类的那次触发，其后各类的状态与先用基类时相同，结果也就相同。"
| "基类正由本线程" : principle "A3.6" "第 2 点对每个类都放行同线程重入，确认基类也是一次触发。基类尚未填完，槽逐个核验（§5.1.1）。" unlike StaticFiles
| "基类失败而本类" : principle "A3.1" "本类的状态只记它自己的初始化。基类的失败由基类的状态保存，编辑器把基类重置回 Cold 以后（§6.6.3），没有开始过的本类不必跟着重置。"
| "沿链各层的确认" : principle "A3.6" "取消落在本类的 I 内时不打断初始化。落在基类的 I 内也不打断，否则同一次触发会因取消落在哪一层而停在不同的类状态。"
| "占住以后，本具体类" : principle "A3.6" "沿用 §5.1.1 先有逻辑空槽的约定。初值里的重入可以读写后面的槽，所以空槽在第一个初值之前就有。" unlike StaticEarly
| "随后按声明序" : fact StaticLoad StaticParent
| "初始化本类非 `@late`" : principle "A3.6" "只处理这一层的声明，基类已有自己的确认步骤。§2.2 的 @late 对静态变量同样推迟。"
| "（同样**直写" : fact StaticOverride StaticTypedSetter
| "有初始化式" : fact StaticOverride
| "或 §2.2 类型默认值" : principle "A3.6" "和 §5.1.1 一样，默认值也是到声明处才执行的写，覆盖先前重入的赋值。" unlike StaticOverride
| "既无初值又无默认值" : principle "A3.6" "沿用普通组的无写入规则。StaticOverride 中提前写的对象也还在。"
| "静态初值与 `_static_init` 无词法" : principle "A6.1" "静态入口没有指定接收者，§3.4.2 要求的词法实例根无从取得。"
| "不可直接写" : principle "A8.2" "不具备目标绑定就不能转出任务。"
| "但被调实例方法" : principle "A3.6" "按 §5.3.1 在 detach 书写处查 self，仍须核验当前直接所有者、所属线程和根的开放状态。"
| "若本类自身声明" : fact StaticLoad StaticParent StaticBase
| "最后核验" : worded "只在实际读静态变量时核验。这里在发布前核验普通可读槽。例中 _init 要等静态初始化通过才执行，赶不上给 current 赋值，首次 new 报 RequiredMissing，以后报 StaticFailed。此处没有像 §5.1.2 那样另定静态可知缺项的编译期检查。" "class Game:\n\tstatic var current: Game\n\tfunc _init() -> void: current = self\nfunc f() -> void: Game.new()" unlike StaticEmpty
| "本类所有非" : principle "A3.6" "按 §2.2 和 §5.1.2 的后备读路径、延迟标记判定。这里查实际建立结果，有声明初值的也在内，不能靠 getter 返回值作证。"

clause "5.2.2.1c" "86aec6d9d67d"
| "**收尾与取消隔离**" : names
| "`I` **不继承触发任务" : principle "A8.1" "第 1 点另开同步所有者，I 不在 P 的活子树内，§5.3.2 对 P 封闭撤票不沿触发关系下传。"
| "或权限" : principle "A6.1" "能触发初始化不足以代行 P 的所有权。§5.3.1 按当前直接所有者和词法实例根判权。"
| "即使初始化中途" : principle "A3.6" "和其他独立同步入口一样，§8.2.3 的 sync 没有 stop 出口。P 的停止标记留到交还，自身违约仍可使 I 失败。"
| "并按 §5.3.2" : principle "A8.1" "收齐范围只含仍归自己的任务，转出的子树由 root(b) 接管。"
| "（在 `I` 收齐" : principle "A8.1" "最后一个孩子仍可能失败，§5.3.2 还要求入口帧释放完毕，不能提前公告成功。"
| "类状态全程维持" : follows Lifecycle.until_drained from "A8.1"
| "若其中任一" : principle "A3.6" "沿用 §5.3.2 的终局优先级，包括已结束但未转交的失败账。自身和孩子多错取发生序号最早者，单纯取消不算失败。"

clause "5.2.2.1d" "13425864b839"
| "**状态发布与交还**" : names
| "`I` 收尾完毕后" : principle "A8.1" "只有收尾者拿到 §5.3.2 的最终答复，初始化正文不能替它提前决定。"
| "原子发布" : principle "A7.1" "类状态、可见的槽值与失败记录必须对外一致，不能先见 Ready 再等最后的写入。"
| "并唤醒" : principle "A7.2" "从此再无别的发布者，已等在这一份状态上的线程都须有机会取得终局。"

clause "5.2.2.1d1" "9e711a3ac10b"
| "若为 `Failed(e)`" : principle "A7.1" "基类的成功已由它自己的入口提交，派生类的失败没有撤销权。"
| "与已发生独立副作用" : principle "A7.1" "先前的外部登记或回调写入不属于本次发布的修改。"
| "将原错误" : principle "A3.6" "§4.1.3 沿当前链交回同一错误，首次触发者等的是本次执行，不能在交还时再制造一次失败。"
| "（优先于" : principle "A3.6" "§5.3.2 要求活动帧先接本链答复，失败压过取消。即使 P 已被重入取消，也要把 I 交回的原错记为 P 自身的错误，再与其余错误按发生序号裁定。"
| "此后任何代码" : worded "以后每次仍传原错，只在传播路径加位置。这里把再次依赖失败记录视为新的违约，避免按 §4.1.3 只报一次后别的调用点无声中止（09fc8491）。" "class C:\n\tstatic var z := 0\n\tstatic var n := 1 / z\nfunc f() -> void: print(C.n)\nfunc g() -> void: print(C.z)" unlike StaticFail StaticValueFail
| "说明该类" : principle "A7.2" "本次违约要能定位到所依赖的那次失败，保留原错与新使用处。"
| "**绝不重试**" : follows Lifecycle.permanent Lifecycle.once

clause "5.2.2.1d2" "e9197c3264e6"
| "若为 `Ready`" : principle "A3.6" "按 §5.3.2，正在栈上被停止的任务须先接本链答复，不能在独立初始化尚未结束时强拆下层活动帧。"
| "此时才检查" : principle "A3.6" "§5.3.2 在本链操作交还正常结果后才兑现停止标记。提前检查既不能代替这次检查，也不知道 I 收尾时是否会给出失败。"
| "若 `P` 已停止" : principle "A3.6" "成功答复不解除 P 的停止标记。按 §5.3.2 在返回点只做清理，尚未执行的读写不能开始。"
| "或收养静态异步" : principle "A8.1" "§5.3.2 已封闭的所有者不再接纳孩子。§5.2.1 将本次收养放在初始化之后。"
| "若 `P` 仍可继续" : principle "A3.6" "按 §5.3.1 其余入口前提齐备才收养异步任务，默认式与正文归新任务。同步静态调用沿用当前所有者。"

clause "5.2.2.2" "a83d934b9f07"
| "**同线程重入**" : worded "凡重入未完成的类就报循环依赖。这里按单个槽判定，保留从静态初值调本类助手、读前项或构造单例的写法（StaticEarly、StaticOverride）。" "class C:\n\tstatic var a := 1\n\tstatic var b := add()\n\tstatic func add() -> int: return a + 1\nfunc f() -> void: print(C.b)"
| "**不等待自身" : principle "A3.6" "按上句已选的重入放行规则，同线程的调用不能要求等到发布才继续。发布要等当前调用退回，等待自身就无法返回。"
| "也不重跑" : follows Lifecycle.once
| "直接沿用" : principle "A8.1" "这次重入没有另启初始化，按 §5.3.1 谁在调用就沿用谁的范围。即便同线程，重入的信号订阅者也有自己的 sync，不能把它的孩子交给 I。"
| "（此时可正常调用" : fact StaticEarly StaticOverride
| "构造实例" : fact StaticSingleton StaticOverride
| "按普通静态属性写入" : fact StaticOverride
| "或读已写好的" : fact StaticEarly
| "若读到尚未" : principle "A7.2" "按 §5.1.1 检查实际槽。放行调用没有建立尚缺的值，不能交 0 冒充结果。已越过声明而仍为空的槽也受同一条约束。" unlike StaticEarly
| "附带依赖链" : worded "只标出空槽和读取行。记录依赖链能看出空槽是从哪个类的初值一路用到的。" "class A:\n\tstatic var first: A = B.new()\n\tstatic var late: int = 1\nclass B extends A:\n\tstatic var x: int = A.late + 1\nfunc f() -> void: print(B.x)"

clause "5.2.2.3" "3af3ae642932"
| "**跨线程并发与死锁环检测**" : names
| "另一线程" : worded "遇到其他线程正在初始化就立即失败。这里选择在已知图无环时等待同一份初始化的终局，避免把单纯的首次竞争报成错误。若两线程各占一个类再互相请求，结果仍会随调度改变，见下文。" "class C:\n\tstatic var x := 1\nstatic func read() -> void: print(C.x)\n# 两个工作线程同时第一次调 read。"
| "在内部互斥锁下" : worded "也可让所有类的首次初始化按线程排队，同线程仍可嵌套。这里用互斥锁保护共享的状态与依赖图，在锁外执行初值，互不依赖的类可以并行。例中两个线程分别首次使用 A、B，a1 与 a2 之间可以出现 b。" "class A:\n\tstatic func _static_init() -> void:\n\t\tprint(\"a1\")\n\t\tprint(\"a2\")\nclass B:\n\tstatic func _static_init() -> void: print(\"b\")\n# 两线程分别调用 A.new() 和 B.new()。"
| "先判断候选边" : principle "A6.3" "提交等待前须用同一时刻仍成立的依赖关系判环。前一次检查后别的线程可能已经插入反向边。"
| "是否会在运行时" : unreasoned "class C:\n\tstatic var n: int = start()\n\tstatic func start() -> int:\n\t\tvar t := Thread.new()\n\t\tt.start(work)\n\t\tt.wait_to_finish()\n\t\treturn 1\n\tstatic func work() -> void: pass\n@reflect func f() -> void: print(C.n)\n初始化线程等工作线程结束，工作线程要进 C.work 又等 C 发布。6b1d992 core/core_bind.cpp:1540-1546、core/os/thread.cpp:83-88 的 join 不在类等待图里。此例实跑 30 秒未返回，由运行器终止。GDScript 同结构在 4.8 单独运行两次都得到 1。缺少哪些宿主等待边必须纳入、遇到图外等待是否允许一直阻塞的规定。safe_edge 只涉及给定图。"
| "闭合出环" : follows Lifecycle.safe_edge
| "若成环" : worded "也可仅在闭环处允许跨线程重入，另行同步共享状态并逐槽核验。这里选择拒绝闭环请求，避免向另一线程开放尚未发布的类。例中没有早读，先后使用时同一线程嵌套初始化两类，均 Ready。分别占位后，后请求者闭环失败，等待者醒来也失败，两类都永久 Failed。Lifecycle.schedule_matters 证明在这项选择下，两种终局对以后的使用都保持。" "class A:\n\tstatic func _static_init() -> void: B.touch()\n\tstatic func touch() -> void: pass\nclass B:\n\tstatic func _static_init() -> void: A.touch()\n\tstatic func touch() -> void: pass\n# 两线程首次分别调 A.touch 和 B.touch。比较前者先返回与两边都占位后才互调。"
| "**不将该边写入" : principle "A7.1" "请求已被拒绝，等待没有发生。即使只在报错回调期间保留候选边，别的请求也会看见不存在的依赖。"
| "释放互斥锁后" : principle "A6.2" "报告能同步重入，先退出内部临界区，以免回调再次请求这把锁。"
| "在当前点报" : principle "A7.2" "上句选定拒绝闭环请求，运行时须在被拒绝的调用点给出可定位的失败。"
| "列出依赖链" : principle "A3.6" "同第 2 点，记录导致本次失败的依赖。两方已经各自占位时，交换请求顺序会交换闭环位置，两种顺序的终局都为失败。"
| "若不成环" : follows Lifecycle.safe_edge
| "登记该边" : principle "A6.3" "按本点开头选定的无环时等待规则，后来的检查必须看得到这次实际等待，否则下一个反向请求也会误判为无环。"
| "并原子释放" : principle "A7.2" "发布可以恰在解锁之后发生。登记到能够接收唤醒之间不能留出把唯一通知丢掉的窗口。"
| "醒来后在锁内重读状态" : principle "A6.3" "唤醒只说明该重查，不能借用进入等待前的 Running 判断。"
| "重读状态" : unreasoned "class C:\n\tstatic var z := 0\n\tstatic var x := 1 / z\nstatic func read() -> void: print(C.x)\n# 两线程调用 read，第二个在第一个发布失败前已等待。\n醒来确定是 Failed，不能交值或重试。但第 1 点把原错交给首个触发者，『此后』再次依赖才报新错。要明确已经在等的这一次依赖算作哪种，决定是共享原错还是另报一次。实跑中已经在等的线程也报告 StaticFailed，原错作为原因保留。"
| "并移除该等待边" : principle "A6.1" "已结束的等待不能继续当作阻塞证据，否则下一次反向使用会误报环。"
| "（**严禁在持有" : principle "A6.2" "用户代码、诊断和可能调回用户的释放都能再次触发类初始化，不能在持锁改图的过程中交权。"

end Basis
