import Basis.EngineLifecycle

namespace Basis.Godot

behavior NewArguments "`new` 和 `instantiate` 先从左到右算实参，再算点号左边的目标。"
  shown by InitArguments SceneArguments
  open "场景只传一个编辑状态参数。GDScript 没有具名配置。"

behavior NewSkipped "没选中的分支不构造对象，给 `new` 或 `instantiate` 的实参本身除零中止当前函数时也没进入构造。"
  shown by InitShort InitArgFailure InitFailScene
  open "实参中的另一个函数出错后返回默认值的情形见 DispatchError。"

behavior NativeNew "`Node.new()` 给出没有脚本的节点。"
  shown by InitNative
  open "只问了 Node。"

behavior InitOrder "普通初值先基类后派生类，同一层按声明顺序，在最近一层的 `_init` 之前都算完。派生类自己写了 `_init`，就只在显式调 `super(…)` 或 `super._init(…)` 时运行上一层的，沿用同一对象和已有的值。"
  shown by InitChain InitNamedSuper
  open "试了隔层继承构造、跳过基类构造和两种显式调用。再次调用见 SuperInit。"
  upstream "6b1d992 modules/gdscript/gdscript.cpp:131-158,160-190,202-255。"

behavior InitAbsent "整条继承链都没有 `_init` 时能无参构造，直接给一个实参编译报错。"
  shown by InitBlank InitExtra
  open "没问动态实参。"

behavior InitDispatch "基类初值与构造中调用的方法和具名读写器都能进入派生类的实现，派生类的初值能在基类构造之前写基类变量，派生类的 `_init` 也能在 `super()` 之前这样写。"
  shown by InitDynamic InitAccess InitForward InitFirst
  open "具名读写器由同一个辅助方法调用，没问跨文件覆盖。"

behavior InitBefore "同层初值读到后面声明的整数、对象、Variant 和数组，分别得到 0、null、null 和空数组。基类初值通过覆盖方法读派生类的整数却得到 null。没选中的分支不调用 getter。"
  shown by InitEarly InitBoth InitDynamic InitBranch
  open "没问所有内置类型。"
  upstream "6b1d992 modules/gdscript/gdscript_compiler.cpp:2386-2435 每层先给本层的类型默认值。"

behavior InitStored "每个实例各有自己的默认数组。同一层的初值提前写后面的成员，显式初值会覆盖早写的值，没写初值的整数和对象保留早写的值。同层前项也能给后面声明的整数加一，读到的起值是 0。基类初值经覆盖方法提前写派生类成员时，派生层的整数会重置为 0，未标类型的变量和对象仍保留早写的值。整数默认值也不走 setter，构造里和构造后的普通赋值都经过 setter。"
  shown by InitDefault InitOverride InitWrite InitAssigned InitTypedSetter InitDefaultRead InitAcross
  open "跨层只试了一层继承，三个被写成员都没有显式初值。"
  upstream "6b1d992 modules/gdscript/gdscript.cpp:144-154、modules/gdscript/gdscript_compiler.cpp:2386-2451,1364-1369。"

behavior InitUnchecked "setter 可以什么也不存，构造照常返回，读对象成员得到 null。只写了 getter 时，构造不主动调用它。经脚本资源按名调 `new` 能传位置实参，也能得到对象成员仍为 null 的实例。"
  shown by InitIgnored InitGetter HostNew
  open "GDScript 没有非空对象的必填清单。"

behavior InitSuspends "初值可以等信号。对象先交出，发信号后才填值。初值里的 lambda 也可以等信号。"
  shown by InitAwait InitLateLambda
  open "只问了有一个参数的信号，发信号时对象仍在。"

behavior HostInit "挂脚本、实例化打包的节点和复制节点都用零个实参构造，保存的属性在构造后才写入。加载和复制资源也这样，未保存的普通变量取新实例自己的值。"
  shown by HostBorn HostLoaded HostCopied
  open "问了内存场景、文本资源、普通复制和资源深复制。没有问缓存命中、继承场景或属性写入失败。"
  upstream "6b1d992 core/object/script_language.h:156、modules/gdscript/gdscript.cpp:407-426、scene/resources/packed_scene.cpp:496-499,570、scene/resources/resource_format_text.cpp:810。"

behavior ResourcesWithNodes "实例化场景时，节点导出的资源开启 resource_local_to_scene 才得到副本。复制 TextEdit 时也会复制它的 syntax_highlighter。两种副本中，原来写过的未导出对象成员都变回 null。"
  shown by LocalInScene HighlighterCopy
  open "场景只试了根节点的一个资源属性，节点复制只试了这个带 ALWAYS_DUPLICATE 的属性。GDScript 没有必填核验。"
  upstream "6b1d992 scene/resources/packed_scene.cpp:509-512,787-814、scene/main/node.cpp:3129-3133、scene/gui/text_edit.cpp:8373。"

behavior AttachDenied "挂抽象脚本报错，原脚本还在。给 Node 挂要求 Node2D 的脚本报错，没有挂上。构造缺实参时，普通初值已经执行，报错后脚本被卸下。"
  shown by HostAbstract HostBadBase HostBadInit
  open "后两例起初没有脚本。没问占位实例。"
  upstream "6b1d992 core/object/object.cpp:1049-1076、modules/gdscript/gdscript.cpp:176-195,407-426。"

behavior AttachError "初值除零后仍能进入 `_init`。`_init` 里断言失败，之前的写入仍在。两种错误都能留下脚本，`new` 遇到两种错误也能交出对象。"
  shown by HostBadValue HostBadBody HostBadNew
  open "只问调试构建。不能在自己的 `_init` 里换脚本再问结果。6b1d992 core/object/object.cpp:1060-1068 删除旧实例，modules/gdscript/gdscript.cpp:188-199 还会返回旧指针。单跑已有堆损坏和超时。"

behavior FirstEnter "入树时先送入树通知，再调 `_enter_tree`，两处都已在树里。对象成员还为 null 也照常进入。通知中断言失败，仍调 `_enter_tree` 和 `_ready`，节点仍在树里。已经在树里才挂脚本不补发这些调用。"
  shown by EnterTree EnterFail ReadyLater
  open "断言只问了调试构建。换脚本时节点已经就绪。"
  upstream "6b1d992 scene/main/node.cpp:341-364、core/object/object.cpp:1049-1077。"

behavior ReadyOrder "`@onready` 在用户的 `_ready` 和就绪通知代码之前先基类后派生类、同层按声明顺序求值，直接覆盖先前经 setter 写的值。没有 `_ready` 方法也会初始化，但 `has_method` 仍答否，按名调用会在初始化后报没有这个方法。"
  shown by ReadyChain ReadyOnly ReadyNoMethod
  open "覆盖试了派生类的一个整数。"
  upstream "6b1d992 scene/main/node.cpp:255-279,334-337、modules/gdscript/gdscript.cpp:1954-1982。"

behavior AutoplayOrder "AnimationPlayer 入树时，不管脚本有没有写空的 `_ready`，`@onready` 里都还没开始自动播放，add_child 返回时已经在播放。"
  shown by ReadyAutoplay
  open "只试了游戏中首次入树，指定的动画存在。"
  upstream "6b1d992 scene/main/node.cpp:279、core/object/make_virtuals.py:1-10、modules/gdscript/gdscript.cpp:1965-1970、scene/animation/animation_player.cpp:153-158。"

behavior ReadyCalls "直接调 `_ready`、调方法值、按名调用、手动送就绪通知都会重算初值，在树外也一样。`super._ready()` 只运行基类方法体。"
  shown by ReadyManual ReadyBound ReadyLater
  open "树外试了还没入过树的节点。直接调用和方法值都在有方法时问。"

behavior ReadyRepeat "离树再进默认不重跑就绪，调用 `request_ready()` 后再进会重跑初值。初值里同步按名再调一次也会重跑。"
  shown by ReadyChain ReadyAgain
  open "只重入了一层。"
  upstream "6b1d992 scene/main/node.cpp:334-337,3597-3604、modules/gdscript/gdscript.cpp:1965-1970。"

behavior ReadyError "就绪初值中途除零，先前的值还在，后面的初值没跑，用户的 `_ready` 和通知代码仍运行，再按名调用会从头重算。"
  shown by ReadyFailed
  open "只问了同一层的三个初值，重试前已消除错误。"

behavior StaticWhen "可运行的脚本在 `reload()` 返回前按声明顺序算静态初值，再调 `_static_init`。后来才取函数值、读常量、读写变量、调用方法、挂脚本或构造都不会再跑一遍。预载的脚本即使只用来标类型或做 `is` 和 `as` 检查也会执行静态初始化。"
  shown by StaticLoad StaticPreload StaticTypes StaticMembers
  open "试了标量和数组常量、写入器和默认参数。没运行编辑器或保留状态的重载。"
  upstream "6b1d992 modules/gdscript/gdscript.cpp:803,856,889-899、modules/gdscript/gdscript_compiler.cpp:2610-2649。"

behavior StaticArguments "静态初值早于第一次写的右侧、取构造值、构造实参、静态方法的绑定尾参和调用实参。方法的默认式在调用时才求值。"
  shown by StaticOnWrite StaticMakeOrder StaticCallOrder
  open "用另一个类记录顺序，试了静态整数属性、构造函数值和绑定一次的静态方法值。"

behavior StaticClasses "跨文件加载派生脚本时先运行基类的静态初始化。外层类初始化后，内部类即使还没用到也初始化。同一外层下先写派生类，它的静态初值就先于基类。基类初值读派生类的整数加一，先写基类得到 1，先写派生类得到 6。通过子类读基类的变量时，子类自己的初值已经运行。"
  shown by StaticParent StaticNested StaticBase StaticDerivedFirst StaticBaseReads StaticDerivedReads
  open "派生类写在前面和基类写在前面都问了同一层的两个内部类，派生类整数的初值是 5。跨文件互相用到的见 StaticFiles。"
  upstream "6b1d992 modules/gdscript/gdscript.cpp:667-683,889-894。"

behavior StaticFileOrder "基类和派生类各在一个文件、基类又用到派生类时，先装哪个决定次序。先装派生类，基类的静态初值先算完。先装基类，派生类的初值反而先算。读到还没算的整数得 0，不报错。"
  shown by StaticFiles
  open "只试了基类预载派生类，用到派生类的静态整数和构造。没有分清先装基类时派生类是在基类开始以前还是中途算的。"
  upstream "6b1d992 modules/gdscript/gdscript.cpp:856,889-894。"

behavior EnumTableTime "运行代码第一次用枚举名取字典的键之前，所在类的静态初始化已经执行。"
  shown by EnumRead
  open "只问了内部类里有两个分支的具名枚举。装入时就初始化，不能据此判断惰性规则该怎样处理枚举名。"

behavior StaticWhere "在工作线程上重载一个新脚本，静态初值就在那个线程执行。"
  shown by StaticThread
  open "只有一个线程运行该脚本，主线程等它结束。"

behavior StaticSlots "静态初值直接或经方法读后面的整数得到 0，也能读已赋的值或构造本类。普通写经过静态 setter，整数默认值和声明初值都绕过它。声明初值覆盖早写的值，没有初值的整数和对象保留早写的值。"
  shown by StaticEarly StaticOverride StaticTypedSetter StaticSingleton
  open "只问同一个类。"
  upstream "6b1d992 modules/gdscript/gdscript_compiler.cpp:2572-2649。"

behavior StaticMissing "没写初值的静态资源变量仍是 null，能调用静态方法读它，也能构造本类。"
  shown by StaticEmpty
  open "只试了 Resource。"
  upstream "6b1d992 modules/gdscript/gdscript_compiler.cpp:2572-2607。"

behavior StaticError "静态初值除零使后面的初值和 `_static_init` 跳过，仍能构造。`_static_init` 断言失败也不阻止后面的静态调用。两例的 `reload()` 都返回 OK。"
  shown by StaticValueFail StaticFail
  open "只问调试构建，没有再次重载脚本。"

end Basis.Godot
