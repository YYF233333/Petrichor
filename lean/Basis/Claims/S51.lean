import Basis.EngineLifecycle
import Basis.EngineEvaluation
import Basis.EngineTypes
import Basis.Lifecycle

namespace Basis
open Godot

clause "5.1.1" "047825fabf1d"
| "实例存储槽与初值分组" : names
| "每次建立新的" : principle "A8.2" "只在真正换实例时开始另一绑定的寿命。卸下再挂同一脚本也不能继承旧实例的槽（§4.2.2.2a），原样重设见 SameInstance。"
| "先分配" : principle "A6.2" "第一项初值就能经最终类的方法访问任一层，须有各槽的逻辑位置。6b1d992 modules/gdscript/gdscript.cpp:160-176 先留足位置再进基类，InitDynamic 实际到达派生类的槽。物理分配方式不限。"
| "（初始均标记" : worded "每层先把有类型默认值的槽填好，再跑显式初值。这里统一在声明到达时才填。例中先读 count 会报 SlotEmpty，GDScript 得 1 和 1。换成 count = 1，这里到声明时又写成 0，GDScript 保留 1。" "class C:\n\tvar first: int = enter()\n\tvar count: int\n\tfunc enter() -> int:\n\t\tcount += 1\n\t\treturn count\nfunc f() -> void:\n\tvar c := C.new()\n\tprint(c.first, c.count)" unlike InitDefaultRead InitEarly InitBoth InitDynamic InitOverride
| "`Full(None)`" : principle "A3.2" "写入空选项或 Variant 的 NIL 也完成了一次赋值。若拿它们当作未赋值，合法写入后仍读不回原值。"
| "按触发时点" : principle "A3.6" "§2.2 的两个推迟标记互斥，其余存储声明同在构造前段处理。"
| "**直接读取未建立的槽**" : worded "确定为空也留到运行时报错。这里把可达的直接早读当作静态违约，避免一个连第一次读取都无法完成的初值通过检查。未执行的分支不读（InitBranch）。" "class C:\n\tvar a: int = b\n\tvar b: int = 1" unlike InitEarly
| "直接读取指" : worded "也追入能唯一找到实现的辅助函数。按书写位置划界使提取方法后它和可覆盖的方法同样在读处核验（2bf7948b）。" "class C:\n\tvar a := read()\n\tvar b: int = 1\n\tfunc read() -> int: return b"
| "静态变量的初值" : principle "A3.6" "静态与实例都按声明序建立。仅在此前确无写入可能时，同一声明类中直接读后项与上例同判。" unlike StaticEarly
| "如 `static var tick" : principle "A6.1" "例中还没到 tock 的声明，也没有可提前赋值的步骤，不能以 int 有默认值作已写证明。"
| "经方法、访问器或函数值" : principle "A3.6" "三者的读都写在另一函数体里。在初值中写属性名若调用 getter，也还没有直接读后备槽（§2.2）。"
| "被调的方法" : fact InitDynamic InitAccess
| "这类读取在运行时" : principle "A6.3" "同一方法可在构造早期和交付后调用，方法体本身不足以证明到达时已建立。" unlike InitDynamic
| "此前初始化或直接写入" : principle "A6.1" "只计到达本点各路均已成功存入同一绑定的写。InitAssigned 依次读到早写的 4 和声明覆盖后的 5。调用了 setter 不等于存过（InitIgnored）。"
| "若调用、别名写入" : follows Lifecycle.mixed from "A6.1"
| "对 `_init` 里的读取" : unreasoned "@abstract class A:\n\t@late var n: int\n\tfunc _init() -> void: print(n)\nclass B extends A:\n\tvar k := put()\n\tfunc put() -> int:\n\t\tn = 1\n\t\treturn 0\nfunc f() -> void: B.new()\n只取 A 的前缀便拒绝。B 的初值在继承来的构造之前，唯一一次读会得 1。09fc8491 确认了这一限制，未给出 A2.2 所需的错误含义或预留空间。把未知派生写计为可能，仍可在读处核验。Lifecycle.false_rejection 对比漏掉和保留这条路径的结果。" unlike InitForward
| "例如基类" : principle "A3.6" "按上句选定的局部范围，given 的第一次写在读之后。这是限制的例子，不能据此断言所有实际派生对象都还没写。"
| "静态不能确定时" : follows Lifecycle.read_safe Lifecycle.omitted_write from "A6.3"
| "读到 `Empty`" : principle "A7.2" "脚本读取槽中值时，没有值可交就必须在使用前定位失败。宿主按名读取的冲突见 §5.1.2.2d4。" unlike InitEarly InitDynamic StaticEarly EnterTree InitIgnored
| "检查后备槽时" : principle "A3.1" "getter 能算出值和后备槽已持有值是两个事实，InitGetter 的 getter 能凭空新建对象。"

clause "5.1.1.1" "9c210a3c7371"
| "**普通实例组**" : principle "A3.6" "§2.2 两种推迟各有自己的建立时点，不参加普通组。"
| "在进入有效" : fact InitChain InitForward
| "按**基类到派生类" : fact InitChain
| "声明有初始化式" : fact InitChain InitOverride
| "无初始化式" : principle "A3.6" "取 §2.2 该类型的默认值（InitDefault），沿用本节选定的逐声明时点，不在本层开始时预填。" unlike InitDefaultRead InitOverride
| "均**直写" : fact InitOverride InitTypedSetter
| "若前序回调" : principle "A3.6" "按本节选定的逐声明初值规则，显式 5 覆盖 2，默认 0 也须覆盖 3。GDScript 同层只覆盖前一项（InitOverride），从基类提前写派生层整数则也覆盖为 0（InitAcross）。" unlike InitOverride
| "既无初值又无默认值" : principle "A3.2" "此处没有赋值操作，空槽继续空，已经建立的值也没有理由被撤掉。InitForward 的派生写和 InitOverride 的对象都保留下来。"
| "在基类到派生类" : fact InitDynamic InitChain
| "`self` 已持有" : principle "A3.6" "按 §4.2.2，实例帧选定最终类的这次实例。即便 _init 把自己换掉又换回同类，旧帧也不得转接新绑定。" unlike BindingChange
| "的绑定 `b`" : principle "A6.3" "若初值经原生别名 n.set_script(B) 换脚本，写回初值时已失去原绑定，须在这一写失败。仅在 _init 换脚本后打印常量不再依赖旧绑定，外层挂载的答复另见第 2 点。"
| "一切实例方法调用" : fact InitDynamic InitChain
| "与非后备直达" : fact InitAccess
| "提前访问" : principle "A6.3" "派发选中方法只证明能调用。InitDynamic 中同一方法先后见到不同状态，第一次不能借用后来才成立的槽证据。" unlike InitDynamic

clause "5.1.1.2" "ead21c861b54"
| "**节点就绪组" : worded "任何经宿主调用的 _ready 都跑初值。这里把它当作节点达到就绪状态后的首次初始化，虚入口与通知共用一次资格，兼顾没写 _ready 的脚本。" "class N extends Node:\n\t@onready var n := 1\n\tfunc _ready() -> void: print(n)\nfunc f() -> void:\n\tvar n := N.new()\n\tn.queue_free()\n\tn.call(\"_ready\")" unlike ReadyManual
| "（含外部或代码" : fact ReadyLater
| "类未声明" : fact ReadyOnly
| "仅由通知触发" : unreasoned "class Without extends AnimationPlayer:\n\t@onready var playing := is_playing()\nclass With extends AnimationPlayer:\n\t@onready var playing := is_playing()\n\tfunc _ready() -> void: pass\n# 两者都设有效的 autoplay 再入树，分别读 playing。\n按现文得 true、false。仅加空方法就改变初值，未找到 A3.6 要求的区别依据。6b1d992 scene/main/node.cpp:279、core/object/make_virtuals.py:1-10 在没有方法时也调用脚本的 callp，早于 scene/animation/animation_player.cpp:153-158 启动播放。可在该虚入口统一初始化，仍不登记反射方法。ReadyAutoplay 两者都得 false，ReadyNoMethod 另问树外按名调用。" unlike ReadyAutoplay ReadyNoMethod
| "或送达" : fact ReadyOnly ReadyChain
| "检查 `is_node_ready()`" : principle "A6.3" "单有通知名不能证明已经就绪。6b1d992 scene/main/node.cpp:334-337,3597-3604 在正常投递前置位，request_ready 可重置。ReadyManual 在树外也能发通知。" unlike ReadyManual
| "且本次绑定" : worded "每次请求重新就绪后再初始化。这里以绑定为单位，离树不结束绑定，保留游戏期间已经改过的值。" "func again(root: Node, n: Node) -> void:\n\troot.remove_child(n)\n\tn.request_ready()\n\troot.add_child(n)\n# n 的 @onready 初值打印一次。" unlike ReadyChain ReadyBound
| "若满足，先" : principle "A6.2" "第一项初值即可同步重入，须在那之前消耗本绑定唯一一次资格。否则 ReadyAgain 会重复执行。" unlike ReadyAgain
| "后续通知" : principle "A3.6" "这些入口都沿用这一次挂载，按同一已开始标记判断。" unlike ReadyChain ReadyBound
| "中途某项失败" : principle "A7.2" "本次入口尚需的前提没有满足，不得继续执行后续初值及本次用户入口。" unlike ReadyFailed
| "本绑定不再重试" : worded "失败后允许下一次合格入口从头重试。这里消耗本绑定唯一的启动机会，避免再次执行首项的副作用。例中第一次除零后把 z 改成 1，再经宿主调用 _ready，若重试会再打印一次 first。" "extends Node\nvar z := 0\n@onready var a := mark()\n@onready var b := 1 / z\nfunc mark() -> int:\n\tprint(\"first\")\n\treturn 1\nfunc _ready() -> void: pass\nfunc retry() -> void:\n\tz = 1\n\tcall(\"_ready\")" unlike ReadyFailed
| "此前已写好的" : principle "A7.1" "已完成的各次初值写入是独立操作，后项失败不撤回它们。"
| "再按**基类" : fact ReadyChain
| "依次求值直写" : fact ReadyChain
| "（覆盖就绪前" : fact ReadyChain
| "全部完成后才进入" : unreasoned "extends Node\n@onready var x := again()\nfunc again() -> int:\n\tcall(\"_ready\")\n\treturn 1\nfunc _ready() -> void: print(2)\n同步重入已开始而未完成，跳过初值后是否执行正文？若把 again 换成 1 / z（var z := 0），失败后的另一入口 _notification(NOTIFICATION_READY) 以及后来按名调用也只有已开始标记。缺对这些入口放行、跳过或报错的规定。正常次序见 ReadyChain。6b1d992 scene/main/node.cpp:255-279、core/object/object.cpp:989-1006 是两次进入。" unlike ReadyAgain ReadyFailed
| "**语言代码内部直接" : worded "把普通直接调用也算作一次就绪入口。这里让普通调用只执行写出的函数，宿主入口才负责生命周期。" "class N extends Node:\n\t@onready var n := 1\n\tfunc _ready() -> void: print(n)\nfunc f(n: N) -> void: n._ready()" unlike ReadyManual ReadyBound
| "通过方法值" : principle "A3.6" "已选中的同一方法由有签名函数值调用，仍是语言内调用。" unlike ReadyManual ReadyBound
| "或调用 `super._ready()" : fact ReadyManual

clause "5.1.1.3" "fc7e510277ee"
| "**延迟组" : principle "A3.6" "§2.2 的 @late 明确取消类型默认值和自动初值，取代它们的是以后的赋值。"
| "保持 `Empty`" : principle "A3.2" "须有一次成功的实际存入。setter 忽略输入或 §6.5.2 只收到部分叶时，还没有可读的整值。"

clause "5.1.2.1" "4f39d31eae72"
| "**结构体与带载荷枚举构造**" : principle "A3.6" "具名字段仅选定去处，和 §4.1.1 的具名配置、位置实参一样，先按出现顺序各求一次。"
| "随后（仅对结构体）" : principle "A3.6" "§2.1 的枚举载荷必须给齐，结构体才有字段默认式。沿用 §4.1.1 形参默认式的声明序，只补本次省略项。"
| "组装完整值" : principle "A7.1" "整值的前提包含每一字段，缺一项不能先交部分值。"
| "成员初始化式与结构体字段默认式" : worded "允许初值暂停，先交对象，恢复后才写槽。这里让对象与值的每项初始化在推进到下一项之前交出结果。独立求值不另设 §5.3 的任务所有者。" "class C:\n\tsignal go(v: int)\n\tvar x: int = await go\nfunc f() -> void: C.new().go.emit(7)" unlike InitAwait
| "除内嵌 lambda" : principle "A3.6" "lambda 有自己的函数体与出口，是否能挂起或早返只看它自己的签名（§3.4）。InitLateLambda 也能等信号。"
| "禁止在其中任何位置使用 `await`" : principle "A3.6" "§3.4.2 只有异步体能等待，初值本身是同步的。" unlike InitAwait
| "或后缀 `?`" : principle "A6.1" "§3.4.4 需要所属函数的 Option 或 Result 返回出口，单独的初值没有这样的出口。"

clause "5.1.2.2" "4c09f15edada"
| "**`C.new(...)`" : names

clause "5.1.2.2a" "dd5d9d71e9ee"
| "**第一步" : principle "A3.6" "按 §4.1.1.1b 的接收者先求约定，构造目标与场景也先求。" unlike InitArguments SceneArguments
| "再按调用点" : fact InitArguments SceneArguments
| "与具名配置值" : principle "A3.6" "和 §4.1.1 的其他显式实参同序，推迟写入不推迟求值。"
| "（任何一项早返" : principle "A3.6" "§4.1.1 的 ? 退出所属函数，未到达的创建步骤没有副作用。GDScript 无后缀 ?，InitShort 只问了未选分支。"
| "或失败则不开始" : principle "A7.1" "实参未齐就没有开始创建的全部输入。InitArgFailure 与 InitFailScene 在实参本身除零时都没进入构造。"

clause "5.1.2.2b" "b2a7c6b1d047"
| "**第二步" : names

clause "5.1.2.2b1" "3cc59d16a617"
| "纯原生类" : fact InitNative
| "不触发脚本静态" : principle "A3.1" "没有实际脚本类可供 §5.2 选为目标，实参自己的使用另计。"

clause "5.1.2.2b2" "01bef2649e67"
| "本语言脚本类" : contradicts "class C:\n\tstatic var one: C = C.new()\nfunc f() -> void: print(C.one)\n若要求静态初始化『已完成』，同线程还在 Running 时就不能构造，§5.2.2 第 2 点却明确放行。应要求按 §5.2 确认可继续，包含同线程重入。" unlike StaticSingleton
| "再分配宿主对象" : fact InitChain InitNative
| "建立新绑定" : principle "A8.2" "每个新实例各有一次绑定，初值中 self 已指向它（InitDynamic）。6b1d992 modules/gdscript/gdscript.cpp:160-176,225-241 在原生分配后、初值前装实例。"
| "执行普通实例初值组" : fact InitChain
| "随后以位置实参" : fact InitChain
| "若整条链" : fact InitBlank
| "公开的" : principle "A3.6" "沿用 §2.4 的无声明构造可见性，没有私有声明限制入口。"
| "零参空构造入口" : principle "A3.6" "§2.4 的默认构造没有形参或用户正文，InitBlank 无参成功，InitExtra 直接多传一项在编译时被拒。"
| "派生类自定义" : fact InitChain
| "**只有在其体内" : unreasoned "class A:\n\tfunc _init() -> void: print(1)\nclass B extends A:\n\tfunc _init() -> void: helper()\n\tfunc helper() -> void: super._init()\nfunc f() -> void: B.new()\n§2.2 允许任何实例方法显式调 super._init。若『在其体内』指词法位置，漏掉 helper。若仅排除隐式调用，例子会打印 1，显式调用不必写在构造体内。直接调用见 InitChain、InitNamedSuper。"
| "显式调用沿用" : fact InitNamedSuper InitChain SuperInit

clause "5.1.2.2b3" "b424b1bdea78"
| "`scene.instantiate(...)`" : fact SceneArguments HostBorn
| "期间宿主为场景内" : fact HostBorn LocalInScene
| "通过 `set_script`" : fact HostBorn
| "资源加载" : fact HostLoaded
| "或对象复制" : fact HostBorn HostCopied HighlighterCopy
| "各自在独立" : principle "A8.1" "§5.3.1 把每次宿主进入算作独立同步入口。一次场景实例化可多次进入，不能把其中一次启动的子任务交给外面的调用者。"
| "中走**零位置实参**" : fact HostBorn HostLoaded HostCopied
| "的脚本创建入口" : unreasoned "class B extends Node: pass\nclass A extends Node:\n\tfunc _init() -> void:\n\t\tvar n: Node = self\n\t\tn.set_script(B)\nfunc f(n: Node) -> void:\n\tn.set_script(A)\n\tprint(n is B)\n按 §4.2.2.2a、A8.2 卸下即终止旧绑定，即使再挂同类也不能复活。条文不规定外层挂载给宿主交回哪个实例。改为 var x := swap()，在 swap 内同样换脚本并返回 1，写回旧槽必败，仍需决定新脚本是否留下。6b1d992 core/object/object.cpp:1060-1068 用返回指针覆盖内层结果。应明确保留最后有效挂载或卸下结果，以及最后是外语脚本、无法交回其指针时怎样答复。modules/gdscript/gdscript.cpp:168,188-199 可能交回已删实例，单跑曾损坏堆，不能作依据。"
| "（核验类非抽象" : principle "A6.1" "§2.1.1 抽象类可欠实现，不能按完整对象交付。6b1d992 core/object/object.cpp:1054-1063 在卸下旧脚本之前就拒绝抽象脚本（HostAbstract）。"
| "不需要类型实参" : principle "A6.1" "宿主 instance_create 只给对象（6b1d992 core/object/script_language.h:156），不足以确定未代入的类。已代入的 Script 无此缺项（§2.1.1）。"
| "原生基底相容" : principle "A7.2" "脚本可能立即访问基底独有的操作，须先确认真实宿主提供它们。HostBadBase 也拒绝，6b1d992 modules/gdscript/gdscript.cpp:416-422。"
| "按名公开的成员" : principle "A6.1" "按名只交一个名字，两个不同属性无法凭它确定保存目标。6b1d992 core/object/object.cpp:198-224,271-293,349-393，docs/engine-facts.md 记录了 Button.text 重名重存丢值，§6.3.1 定为挂载失败。"
| "且 `_init` 可零参调用" : principle "A7.1" "挂载入口拿不到构造实参，缺参可在运行初值之前确定，不能先提交本次实例初始化。HostBadInit 已运行初值才报错。" unlike HostBadInit
| "确认具体类静态初始化" : principle "A3.6" "真实例需要实际类，与 new 一样先按 §5.2 确认可继续。相对建立绑定的时点缺在 §5.2.1a1。" unlike StaticLoad
| "跑普通实例初值组" : fact HostBorn HostLoaded
| "并零参调用 `_init`" : fact HostBorn HostCopied HostLoaded
| "；若静态已知" : principle "A3.6" "场景挂载点也按 §2.1.1、§6.3.1 与 §6.6.1 静态核对，已确定的不相容不因将来由宿主执行而放过。"
| "宿主实例化返回后" : principle "A6.3" "实例化期间每次创建、属性写入都可能重入。§6.6.3 还允许 pack 替换内容，不能凭原来的静态场景说明直接写配置。"
| "且满足静态目标根类型" : principle "A6.1" "具名项按 T 选择，至少须有 T 承诺的成员，裸场景只承诺 Node（§6.6.3）。"
| "及所需脚本绑定" : principle "A6.3" "脚本根须在此时取得有效实例，配置与交付都依赖这一次绑定。只承诺 Node 时可按 §4.2.2 重取当时的原生视图。"
| "不符当场" : principle "A7.2" "接收者不合格就在第一笔配置之前失败。"

clause "5.1.2.2c" "e0502691e79a"
| "**第三步" : principle "A6.1" "调用点手里只有根的静态契约，不能把偶然的派生字段当作所有根都有的配置目标。"
| "**语言内可见且可写" : principle "A3.6" "配置是源码里的普通实例写，按 §2.4 和 §3.5.5 查权限与可写性。"
| "（无需" : principle "A3.5" "源码访问不以按名反射或导出授权为前提。"
| "同名项不得重复" : worded "允许顺次写两遍，同一 setter 也会跑两次。这里按 §2.1 具名构造的单项供给约定，一个名字只给一次。" "class C:\n\tvar x := 0\nfunc f() -> void: C.new(x = 1, x = 2)"
| "结构体成员" : principle "A3.6" "语言内的赋值目标是整项属性。§6.5 的斜杠叶名只在宿主展开协议中存在。"
| "且不可充当" : principle "A3.1" "配置选择成员，位置实参绑定形参。形参与字段即便同名也是两个声明，配置在构造返回以后才写。"
| "按调用点书写顺序" : worded "先把配置按字段声明序排列再写。这里依次执行写出的赋值，不让调整成员声明次序改变 setter 的副作用顺序。" "class C:\n\tvar x := 0\n\tvar y: int:\n\t\tset(v): y = x + v\nfunc f() -> void: print(C.new(y = 1, x = 2).y)"
| "将第一步求好的" : principle "A3.6" "同一次调用的实参只求一次，构造后不重新求配置式。"
| "逐项按普通属性写入" : principle "A3.6" "配置时对象已经运行完初值和构造，与取得对象之后逐项赋值用同一入口。"
| "（每次写入前" : principle "A6.3" "上一 setter 就可以释放宿主或更换脚本，旧绑定不能移交给新实例（§4.2.2.2a）。"
| "经过对应 setter" : principle "A3.6" "按普通属性写的选择，配置也调用 setter。InitWrite 中两次普通赋值都调用，InitIgnored 说明调用不保证写入。"
| "后项失败" : principle "A7.1" "各次属性写是独立提交，后来的失败不能撤销先前 setter 已经做的事。"

clause "5.1.2.2d" "6131ec8fc62c"
| "**第四步" : names

clause "5.1.2.2d1" "f47d100c245d"
| "**必填槽定义**" : principle "A6.1" "按实际类整条链判断，覆盖的具名 getter 可以新增后备读，super 仍可能进入上层正文。"
| "具有后备存储读取路径" : principle "A3.1" "按 §2.2 排除完全计算的读路径。仅仅有槽可以存值，不表示任何读取要从它取值（InitGetter）。"
| "无声明初值、无类型默认值" : principle "A3.6" "普通组已经负责另两种初值，成功执行后不再要求额外供给。"
| "且未标" : principle "A3.6" "§2.2 分别把建立推迟到显式写与就绪，两者都能晚于交付。"
| "的普通实例槽集合" : worded "只在实际读取时检查，允许交付缺值对象。这里让普通可读槽在交付时已有值，显式推迟用 @late。GDScript 可返回仍存 null 的对象。" "class C:\n\tvar r: Resource\nfunc f() -> void: C.new()" unlike InitIgnored EnterTree

clause "5.1.2.2d2" "644926c991aa"
| "**编译期静态抵扣**" : principle "A6.1" "只有正常交付所经的路径需要提供构造保证，不能用某一路独有的赋值担保所有出口。"
| "都直接整槽赋值" : principle "A3.2" "要证明已建立的是整值，部分叶写入只证明暂存批次有了那些叶（§6.5.2）。"
| "显式调用 `super" : principle "A6.1" "两种拼法都在同一绑定上执行选定的上层构造，正常返回经过其正常出口之一，该处共通保证可用。"
| "调用普通辅助方法" : worded "还分析有确定目标的普通方法，纳入能证实的写入。这里只把构造链的直接整槽写作为公开保证，使更改辅助方法体不改变调用点需要给的配置。" "class C:\n\tvar r: Resource\n\tfunc _init() -> void: fill()\n\tfunc fill() -> void: r = Resource.new()\nfunc f() -> void: C.new()"
| "或 setter" : principle "A6.1" "仅调用 setter 不保证存入，它可正常返回而忽略输入（InitIgnored）。"
| "再逐项扣除已知存档" : principle "A3.6" "§6.6.1 先按节点与叶名合并继承和外层覆盖，换脚本按新声明重算。这几项只证明给过输入。"
| "与调用点具名配置" : principle "A3.1" "调用点也能给出一次输入，实际 setter 是否存入仍由交付核验负责。"
| "结构体须给出" : principle "A3.6" "§6.5.2 只补有显式字段默认式的叶。未给整值时，缺其余任一必需叶都不能组装。"
| "能确定本次交付" : principle "A3.6" "按 §6.6.1 与 §7.1 的静态必填检查拒绝确定的供给缺项，未知存档用下面的上界规则。"

clause "5.1.2.2d2a" "4513b83f4d44"
| "`C.new` 没有" : principle "A6.1" "此入口没有传入场景或存档，不能替它计入一次宿主赋值。"
| "构造未保证" : principle "A3.6" "按前项的静态供给约定只余具名项。§3.3 也据此限制仅能传位置实参的构造函数值。"
| "能否确认" : names

clause "5.1.2.2d2b" "98e82c8d1393"
| "仅知场景根" : principle "A6.1" "上界仍能证明非导出项没有存档来源。对可导出项，存档给了和没给都相容，不能断言任一结果（§6.6.3）。"

clause "5.1.2.2d3" "88d6e10fd646"
| "**运行期交付兜底核验**" : unreasoned "class R extends Resource:\n\t@export var tex: Texture2D:\n\t\tset(v): pass\nfunc f(path: String) -> void: print(load(path))\n即使 .tres 提供了 tex，setter 也能忽略。§6.6.1 只核对静态供给，§6.6.3 对资源复制入口明确要求复核，未说加载完成交付真实资源前是否复核。HostLoaded 也只能证明加载时构造与还原的先后。"
| "在 `C.new`" : unreasoned "class C:\n\tvar r: Resource\nfunc f() -> void:\n\tvar s: Script = C\n\tprint(s.call(\"new\"))\n语言内 C.new 须在返回前复核。外部 GDScript 的 s.new() 也取脚本资源的构造入口。§2.1.1 明列外部构造的类型实参限制，缺少它和语言内 C.new 是否共用必填交付点的明文。HostNew 可接收位置实参，也交出成员为 null 的实例，不能当作 instance_create。"
| "或 `scene.instantiate`" : principle "A3.6" "§6.6.3 明定场景交付，节点复制也引用根与子树的复核。语言内 new 与场景的共同交付点在最后一项配置之后。"
| "必须以最新状态" : principle "A6.3" "末次写入本身也可交权，交付时须重新确认宿主仍在且能作承诺类型。"
| "与原脚本绑定" : principle "A6.3" "new 从建立起、场景从取得根并核实所需脚本起依赖那次绑定。即使同类重挂也不能接替（§4.2.2.2a）。" unlike BindingChange
| "并遍历根实例" : worded "只向调用者保证根，子节点留到入树。这里连同现在可由根到达的节点子树一起交付，避免根一经交付就能取出缺必填项的节点。" "class Child extends Node:\n\tvar r: Resource\nclass Root extends Node:\n\tfunc _init() -> void:\n\t\tvar n := Node.new()\n\t\tn.set_script(Child)\n\t\tadd_child(n)\nfunc f() -> void: Root.new().free()"
| "整棵节点子树" : unreasoned "class R extends Resource:\n\tvar x: Resource\nclass N extends Node:\n\t@export var r: R\nfunc f() -> void:\n\tvar r := R.new(x = Resource.new())\n\tr.resource_local_to_scene = true\n\tvar n := N.new(r = r)\n\tvar p := PackedScene.new()\n\tp.pack(n)\n\tn.free()\n\tvar m := (p.instantiate() as N).unwrap()\n\tm.queue_free()\n\tprint(m.r == r)\n\tprint(m.r.x)\n实跑先交出新资源，打印 false，读 x 才报 SlotEmpty。6b1d992 scene/resources/packed_scene.cpp:509-512,787-814 会复制场景局部资源，scene/main/node.cpp:3129-3133 也会随节点复制带 ALWAYS_DUPLICATE 的属性，如 scene/gui/text_edit.cpp:8373 的 syntax_highlighter（LocalInScene、HighlighterCopy）。这里仅遍历节点。§6.6.3 的资源复制与 §4.5.1 的容器深复制未明确覆盖这两个入口。缺的是是否在交付节点前连同本次新复制的资源一起复核。"
| "（含非本语言" : principle "A3.6" "内部子节点仍可经 get_children(true) 取得。中间节点有没有脚本不改变下面节点的可达性。"
| "对每个挂有" : principle "A6.3" "配置可换掉子节点或其脚本。逐个取交付时的实际绑定，不能沿用存档里的类或只查静态上界。"
| "直接检查 `required(C)`" : principle "A6.1" "收到供给不等于按约存入（InitIgnored）。必须逐槽证实整个集合，不得因第一项成功就跳过其余。"
| "（不调用 getter）" : principle "A3.1" "检查的是实际存储状态，调用 getter 可以读出别处的值，还可能修改待检查的树。"
| "构造、配置或交付任一步失败" : unreasoned "class A extends Node:\n\tvar z := 0\n\tvar x := 1 / z\nfunc f(n: Node) -> void:\n\tn.set_script(A)\n\tprint(n is A)\n改成在 _init 或 _static_init 内除零也有同一问题。§4.1.3 在独立入口止错，§6.3.1 只明确重名时不挂。缺三种失败后是否撤下本次脚本、是否使外层裸场景也不能交付的规定。在 _init 里取空数组首项的实测中，单独挂载报错后仍带脚本，裸场景也交出仍带该脚本的子节点。HostBadValue、HostBadBody、StaticValueFail 都伴随错误，不能拿来补约定。"
| "均触发" : principle "A7.2" "本次语言构造链本身未能兑现承诺，必须报程序错误。GDScript 报初值及构造错误后仍可返回对象。" unlike HostBadNew
| "且不交付根对象" : principle "A7.1" "语言调用方还未收到构造结果，不能把失败的根当作已成功返回。" unlike HostBadNew
| "按本次创建责任" : principle "A7.2" "本次取得又没有交出的持有仍由创建操作释放，RefCounted 的其他持有不在其中。"
| "**已被回调" : principle "A7.2" "删除已销毁的实例会重复释放，清理也须按真实寿命核实。"
| "已向外部逸出的" : principle "A7.1" "回调已经把引用存入其他对象的写入独立成立，创建失败不能撤销。"
| "（后续访问" : principle "A6.3" "逸出只证明曾取得引用，不能替后来使用时的对象、绑定和槽状态作证。"

clause "5.1.2.2d4" "ac083e60e675"
| "**宿主独立创建节点的首次入树核验**" : worded "挂载完成时就查。这里给宿主留出挂载后恢复存档属性的时间（HostBorn），把首次真正入树作为独立节点的检查点。" "class A extends Node:\n\t@export var target: Node\nfunc f(root: Node) -> void:\n\tvar n := Node.new()\n\tn.set_script(A)\n\tn.set(\"target\", root)\n\troot.add_child(n)" unlike EnterTree
| "由宿主在语言入口之外" : unreasoned "class A extends RefCounted:\n\tvar r: Resource\nfunc f() -> void:\n\tvar o := RefCounted.new()\n\to.set_script(A)\n\tprint(o is A)\n对象未经过 A.new，宿主单独挂载后也不入树。非节点（含 Resource 的单独挂载）何时复核或明确免于交付核验没有规定。"
| "单独挂载脚本的 `Node`" : principle "A3.6" "按有无本次绑定的语言返回点区分。对原生 Node.new() 的结果另行 set_script，原来的返回并没交付这次挂载。"
| "在**本次绑定" : principle "A8.2" "重挂是新绑定，离树不终止已有绑定，首次的计数不能跟宿主对象共用。"
| "首次进入场景树" : worded "每次入树都核验，第一次失败则重入树前仍须补齐。按一次交付处理，让后续离树重入不改变原有判定。" "func again(root: Node, n: Node) -> void:\n\troot.add_child(n)\n\troot.remove_child(n)\n\troot.add_child(n)\n# n 的首次核验失败，期间未补值。" unlike EnterTree
| "（宿主调用" : principle "A6.3" "任一入口都能先访问必填槽。6b1d992 scene/main/node.cpp:345,360-364 正常先通知再调用 _enter_tree，EnterTree 记录两处均已在树里。"
| "且节点确实" : principle "A6.3" "手动投递同名通知不建立父子关系，须核实实际在树中。"
| "于执行用户" : principle "A7.1" "入树操作的受保证入口都不能在核验之前把控制权交给本次用户代码。" unlike EnterTree
| "核验失败报" : principle "A7.2" "实际缺必填槽须报可定位的错，位置依 §4.1.3 取声明。"
| "这次入树的通知代码" : worded "只中止先到的入口，仍允许 _enter_tree 修复。这里把两次回调合算一次入树，避免只有后到者能见到不完整对象（ab1f0958）。" "extends Node\nvar r: Resource\nfunc _enter_tree() -> void: r = Resource.new()" unlike EnterFail
| "宿主已建立" : principle "A7.1" "入树关系在通知前已由宿主提交，不是本次核验写入的内容。EnterFail 的节点也留在树中。"
| "`_ready` 与以后" : principle "A3.6" "§4.1.3 限定在失败入口，另一次就绪和后续调用按各自前提运行，实际读仍受检查。"
| "已在树内才换绑" : unreasoned "class A extends Node:\n\tvar r: Resource\nfunc f(root: Node) -> void:\n\tvar n := Node.new()\n\troot.add_child(n)\n\tn.set_script(A)\n\tprint(n is A)\n没有补发通知（ReadyLater）。若不再进树，缺少是否在换绑返回前另查、还是明确免查的规定。后来确有下一次入树才适用前句。"
| "不虚构" : fact ReadyLater
| "任何时刻实际读取" : contradicts "extends Node\n@export @late var level: int\n@reflect func f() -> void: print(get(\"level\"))\n若『任何时刻实际读取』包括宿主按名取未赋值的属性，依本句及 §6.3.2 应报告 ProgramError 后答 NIL。实际只打印 <null>，tests/cases/ch6/empty-members.pet 的 read(\"level\") 也要求无错，直接读 self.level 才报 SlotEmpty。§6.5.2.2a 只规定未齐结构体的叶。要保留这组结果，须把本句限定为语言内读槽，并明定宿主按名查询未填的 @export 或 @reflect 存储属性答 NIL，容器另给带标签的空模板，均不建立槽。"

end Basis
