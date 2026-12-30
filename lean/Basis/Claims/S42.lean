import Basis.EngineEvaluation
import Basis.EngineTypes
import Basis.EngineOps
import Basis.EngineConvert
import Basis.EngineConstruct

namespace Basis
open Godot

clause "4.2.1a" "be3897fb8aa4"
| "| 标量、原生数学值" : fact PassValues
| "`struct`" : given scope "结构体：把几个各有类型的字段合成一个值，赋给别处是复制"
| "`enum`" : principle "A3.6" "无载荷枚举的数值与有载荷的标签都属于值本身；不能因装入另一分支而改变原值。"
| "`Option`" : principle "A3.2" "每个可空层的标签都是该值自己的信息，改写副本不能改变先前值的标签。"
| "`Result`、`Settled`" : principle "A3.6" "结果与任务终局是带载荷的分支值，复制时和枚举同样保留标签与载荷。"
| "信号等待记录" : principle "A3.6" "等待记录是一次投递的只读字段组合，与结构体同按值交付，不重新发信号。"
| "内部嵌套字段" : principle "A3.6" "字段和载荷仍各按自己的类型传递，嵌一层不把数组复制成另一个数组（A4.1）。"

clause "4.2.1b" "5b66bad14746"
| "| `Array[T]`" : fact PassArrays ArrayShared BareCollection
| "`Packed*Array`" : fact PassArrays PassVariant
| "原地增删改" : fact PassArrays PassVariant SharedReplace
| "（对变量重新赋" : fact PassArrays

clause "4.2.1c" "1d22fc10d5a8"
| "| 对象" : fact PassHandles UpKeepsObject
| "接口" : principle "A3.6" "接口只是同一对象的另一视图，通过它也只能修改那个对象。"
| "`Task[R]`" : principle "A4.1" "传递已有任务不能悄悄另启一个任务，等待、撤销和归属仍指原任务。"
| "函数值、信号值" : fact PassHandles LambdaBound

clause "4.2.1d" "15558da42992"
| "| `Variant`" : fact PassVariant HoldObject HandlesOfVariant

clause "4.2.2.1" "4ea5667d68bd"
| "**保活策略**" : fact HoldObject SelfCount
| "（运行时不提供" : fact HoldCycle
| "持有非引用计数" : fact HoldObject
| "是否保活" : fact HoldObject
| "接口" : principle "A3.6" "和 Object 一样只扩大静态视图，不能令同一 RefCounted 在视图仍持有时就归零。"
| "或 `Variant`" : fact HoldObject
| "用户负责" : principle "A1.2" "普通对象由宿主或脚本控制删除，运行时不能因为最后一个脚本别名消失就删除仍在场景中的节点（6b1d992 doc/classes/RefCounted.xml:7-9）。"

clause "4.2.2.1a" "a75f4ff5b5da"
| "立即删除请求" : names

clause "4.2.2.2" "60ca16357db0"
| "**绑定（`Binding`）隔离**" : worded "只保留宿主对象，使用时按当前脚本重取视图。此处保存原实例，避免旧引用在相同脚本重挂后悄悄操作另一份状态（§3.1.3）。" "class C:\n\tpub var x := 1\nfunc f(c: C) -> int:\n\tvar o: Object = c\n\to.set_script(null)\n\to.set_script(C)\n\treturn c.x" unlike BindingChange BoundAgain
| "实例执行帧" : principle "A3.6" "帧内 self 也是本次进入时选中的脚本实例。"
| "对象方法值" : principle "A3.6" "脚本方法值同样指向取得时的那个实例，原生方法只需宿主对象（§4.2.3）。" unlike BindingChange
| "与有签名的脚本信号" : principle "A3.6" "§5.3.5 的信号表以实例为界，旧端点不能接进新实例的连接表。" unlike SignalAgain

clause "4.2.2.2a" "ec8d69d0ed29"
| "若宿主对象" : principle "A8.2" "实例卸下即结束该次绑定，重挂是另一次挂载。仅对未卸的对象重复设置同一脚本而未替换实例不在此列（SameInstance）。"
| "所有依赖旧绑定" : principle "A6.3" "操作要求原实例仍在。卸下后没有这个凭据，按 A7.2 在访问前失败，OffScript 也不能继续读。"
| "**绝不静默转接" : principle "A3.6" "新的同类实例也不是选中的原实例，重挂不能复活先前指向的方法、字段或接口视图。" unlike BindingChange

clause "4.2.2.2b" "a5bb77cddddf"
| "单纯传递" : principle "A3.2" "§3.1.1 传递、上转和放手都只处理已有身份，不需要活对象。" unlike UpLooksAtArgument UpLooksAtField
| "与 `None`" : principle "A3.2" "空标签和原对象身份都不随宿主删除而变，不能因都失效就判两个身份相等。" unlike FreedEqual
| "以及释放" : principle "A3.2" "丢弃句柄不解引用成员，失效不阻止清理。"
| "**将脚本类" : principle "A3.6" "§3.1.3 的原生视图只指宿主，接口和类上转到同一种原生类型后都不再持有对脚本的要求。"
| "原绑定 `b` 终止" : fact BindingChange
| "且从该原生引用" : principle "A6.3" "原生引用没有有效脚本的凭据，只能按这时对象的实际绑定重查。"
| "解引用读写属性" : principle "A6.3" "实际读写或调用前才需要对象或原实例，不能靠早先拿到引用时的存活事实。"
| "失效报" : principle "A7.2" "不能访问已删除对象或无效实例，GoneMethod 和 OffScript 也在这里报错。"
| "经脚本类引用" : fact BindingChange
| "通过 `is`/`as`" : principle "A3.2" "§3.1.3 只在动态取新视图时询问资格，失效不可能取得，给普通失配。已证上转不在此列。" unlike IsOnFreed AsOfFreed
| "或原绑定已失效" : worded "按当前脚本重新取样。§3.1.3.2a 对旧脚本视图选定只认它原有的绑定，仍按普通失配答复。" "class A: pass\nclass B extends A: pass\nfunc f(x: A) -> bool:\n\tvar o: Object = x\n\to.set_script(null)\n\to.set_script(B)\n\treturn x is B" unlike BoundAgain

clause "4.2.2.2c" "9d20a2b90a41"
| "在宿主删除前通知" : fact PredeleteBorrow
| "但该借用" : principle "A6.3" "宿主只为本次同步通知保证接收者在场，不能把该证据带出通知栈或等到恢复时沿用。"
| "若此时试图" : principle "A7.2" "归零后增持失败，不能用空值冒充应保活的 self。" unlike PredeleteBorrow

clause "4.2.3.1" "57fba48e2a57"
| "**对象实例方法值**" : fact ObjectMethod
| "所需脚本绑定" : principle "A3.6" "§4.2.2 的脚本目标包括实例绑定，同一宿主的新实例有另一套目标。" unlike BindingChange
| "实际方法槽或直接目标" : fact ObjectMethod
| "类型实参代入" : principle "A6.1" "§2.7.2 在取值处定下代入，同一声明的不同代入可以操作不同的具体类静态槽，只有声明相同不能保证目标相同。"
| "同一对象同一绑定上" : fact ObjectMethod
| "（包括分别通过" : principle "A3.6" "类和接口指向同一实现时，访问路径不参与目标身份，不能让连接随视图改变。"
| "方法值本身" : fact ObjectMethod

clause "4.2.3.2" "32cd262f6693"
| "**非对象接收者方法值**" : principle "A3.6" "与 §3.3.5 按值捕获相同，对象方法以外的值接收者按 §4.2.1 传递。向量和数组实际调用见 ValueMethod，换向量再比较见 NativeValue。"
| "（结构体保存" : principle "A3.6" "取值是一次 §4.2.1 的传值，结构体的方法只读，容器仍与旧别名共享。"
| "取值时不执行" : principle "A3.6" "§3.3.3 的取值只选出函数和接收值，和有必需实参的方法一样不试调。"
| "例如 `x: int?" : principle "A2.2" "None 是可保存的合法值，仅取方法没有违反任何调用前提。"
| "调用 `f.call()` 时" : principle "A7.2" "实际调用 unwrap 才需要 Some，此时没有载荷必须报错。"
| "**每次取方法值" : worded "容器也可像对象一样按（容器身份，方法）认目标，内容变化不影响匹配，重新取 xs.append 就能断开。现行约定让所有非对象方法值都像捕获接收值的闭包，同一数组的两个使用者能独立连接同一方法，代价是要保存原函数值才能断开。按内容匹配还会混同两个空数组（ValueMethod），修改后再取又可能找不到（MethodAfterMutation）。" "signal s(n: int)\nfunc f() -> void:\n\tvar xs: Array[int] = []\n\tvar h := xs.append\n\ts.connect(h)\n\tprint(s.is_connected(xs.append))\n\ts.disconnect(xs.append)" unlike ValueMethod MethodAfterMutation DisconnectAgain
| "因此对非对象" : principle "A3.6" "同一 Option 的两个取值表达式也各构造一个身份，没有零参数特例。"
| "唯有复制" : principle "A4.1" "赋给另一个变量仍是同一个函数值，不能新造身份。ValueMethod 中 fn 与 copy 也相等。"

clause "4.2.3.3" "41843a7340f4"
| "**静态方法与构造入口值**" : worded "经对象取得时再把该对象算入身份。§2.6.3 用限定者选声明，此处只认选出的静态目标。" "class C:\n\tpub static func g() -> int: return 1\nfunc f(c: C) -> bool: return C.g == c.g" unlike StaticMethod
| "类型实参代入" : principle "A3.6" "与实例方法一样，§2.7.2 的具体代入属于选出的目标。"
| "`C.new`" : fact StaticMethod
| "（含代入）" : principle "A3.6" "不同代入要建不同的具体类，构造入口随类决定。"
| "（子类沿用" : fact StaticMethod

clause "4.2.3.4" "1dce0b924871"
| "**闭包与 `bind` 值**" : fact LambdaBound
| "或调用 `.bind" : worded "如 GDScript 按底层目标比较两次绑定，即使追加了不同参数。这里与捕获参数的 lambda 一样按创建次数区分。" "func g(i: int) -> int: return i\nfunc f() -> bool: return g.bind(1) == g.bind(2)" unlike BoundEqual LambdaBound BindMethod
| "复制已有" : fact LambdaBound BindMethod

clause "4.2.3.5" "c09b0e3471ea"
| "**连接目标**" : fact ConnectBound
| "`f.bind(...)" : fact ConnectBound
| "其余函数" : principle "A3.6" "无绑定可剥时按该函数自己的身份查询，独立闭包各有目标（ConnectCopies）。"
| "`connect`、" : fact ConnectBound ConnectCopies
| "例如 `s.connect" : fact ConnectBound
| "`s.connect(f.bind(2))`" : principle "A3.6" "§5.3.5 在同一连接目标上判重。ConnectDuplicate 中第二次普通连接报错，原连接仍只有一条。"
| "`s.disconnect" : fact ConnectBound
| "`==` 仍按" : names

end Basis
