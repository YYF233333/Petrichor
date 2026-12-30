import Basis.Crossing
import Basis.Convert
import Basis.EngineAble
import Basis.EngineConstruct
import Basis.EngineContainers
import Basis.EngineConvert
import Basis.EngineCrossing
import Basis.EngineEvaluation
import Basis.EngineInfer
import Basis.EngineKeys
import Basis.EngineOps
import Basis.EngineTasks
import Basis.EngineTypes

namespace Basis
open Godot

clause "6.1.1" "dca811c72a9d"
| "可原样跨界" : names
| "只有下表所列" : principle "A5.2" "把编码结果也算作原生值，就会把传值和请求写出一份数据混为一谈。比如把 Array[Hit] 交给会 append 的引擎方法，写在编码副本上，原数组永远收不到。"
| "允许隐式传入" : principle "A2.3" "表中给出了每一种可交付的载体。向 set_meta 交一个整数，种类和值都已确定，无须再写一次构造。"
| "或传出宿主 API" : principle "A5.3" "宿主原生返回值满足接收位置的契约就能接手，例如 get_meta 取回原来的数组。"
| "装入裸 `Variant`" : principle "A5.2" "裸值本身可以原样交给宿主，先装入再传不能绕过门禁。若 func box(x: int??) -> Variant: return x 放行，None 和 Some(None) 只有一个可交出的 NIL。"
| "或用于 `@reflect`" : principle "A5.1" "反射和远程入口也经宿主逐值传递。@reflect func hit(x: Hit) 若把任意字典当作结构体，传 {} 就能交出缺字段的 Hit。原生表示只是签名要求，RPC 能否发送另见 §6.3。"
| "签名逐项核对固定参数" : principle "A6.1" "调用者能逐一填满固定位置。只查首参会漏掉 func f(n: int, h: Hit) 的 h。"
| "可省参数" : principle "A6.1" "可省也能实传，不能因 h: Hit = Hit() 有默认式就认定不会收到外部值。"
| "变长尾元素" : principle "A6.1" "尾段可能非空，收一个 Hit 就有同样的问题。"
| "和返回类型" : principle "A5.2" "返回也要过界。func f() -> Hit 的结果不能由接收方猜一个字典来代替。"
| "`void` 只表示" : fact NothingFromNothing NothingToVariable NothingToValue
| "`@export`" : principle "A3.3" "展开和整值跨界各有协议。@export var hit: Hit 暴露 hit/damage 时，实际交给宿主的是 damage 那个整数，检查的是叶。"
| "| 语言类型" : names
| "**无隐式原生表示" : principle "A5.2" "对外签名要求每次传入和传回都能原样完成。显式写 Variant(x) 请求 §6.4.1 编码，不给隐式 return x 或反射声明这项许可。"
| "`Variant?`" : follows variant_does_not from "A4.1"
| "任意嵌套可空" : principle "A4.1" "func box(x: Node??) -> Variant: return x 若沿用单层规则，Some(None) 与 None 同为 NIL。包进另一个数组则成了显式数据编码。"
| "`struct`" : worded "对可编码的结构体自动交出 Variant(p) 的字段字典。按 §3.6.1c 的约定，生成可独立改写的字段表要明写。若宿主能原样承载结构体的声明身份与值语义再议。" "struct P:\n\tvar x: int\n@reflect func f() -> void:\n\tvar p := P(x = 1)\n\tvar d := Dictionary.try_from(Variant(p)).unwrap()\n\td[\"x\"] = 2\n\tprint(p.x, \" \", d[\"x\"])"
| "带载荷 `enum`" : worded "自动交出 §6.4.1 带分支名和载荷的字典。它能区分两个 Hit 的 n，仍要按 §3.6.1c 明写生成这张数据表的请求。" "enum E { Hit(n: int) }\n@reflect func f() -> void:\n\tprint(Variant(E.Hit(n = 1)), \" \", Variant(E.Hit(n = 2)))"
| "`Result`" : worded "自动交出 §6.4.1 的分支字典。Ok(1) 和 Err(1) 的标签各自保留。与结构体和带载荷枚举一样，选显式生成这份数据。" "@reflect func f() -> void:\n\tvar a: Result[int, int] = Ok(1)\n\tvar b: Result[int, int] = Err(1)\n\tprint(Variant(a), \" \", Variant(b))"
| "`Settled`" : worded "为终局另定一种带标签的字典，分别记录 Finished 的结果与 Cancelled 的原因。这里把终局留在任务协议内，交给外方哪些信息由脚本拆分后决定。" "async func job() -> int?: return None\nasync func show() -> void:\n\tvar end: Settled[int?] = await job().settled()\n\tmatch end:\n\t\tFinished(var x): print(\"finished \", x)\n\t\tCancelled(var reason): print(reason)\n@reflect func f() -> void: show().detach()"
| "多参信号等待记录" : worded "按载荷顺序自动抄成新数组。外方清空副本不影响原记录，但数组不再保有只读字段名。选由脚本明写要交出的字段和顺序，若有通用的跨界记录协议再议。" "signal hit(x: int, y: int)\nasync func show() -> void:\n\tvar r := await hit\n\tvar a: Array = [r.x, r.y]\n\ta.clear()\n\tprint(r.x, \" \", r.y)\n@reflect func f() -> void:\n\tshow().detach()\n\thit.emit(1, 2)" unlike AwaitMany
| "`Task[R]`" : principle "A8.1" "func box(t: Task[int]) -> Variant: return t 若把任务当作已完成的结果交付，尚在等待的 t 没有整数。若交付可自行继续的副本，原入口退出时无法取消并收齐这份工作（A4.1）。"
| "普通 `async func`" : principle "A5.2" "async func later() -> int: return 1 的普通调用交出 Task[int]。把 later 交成同步返回 1 的 Callable 会吞掉任务身份。§6.3.3 专用投递桥只答 NIL，不能冒充它。"
| "以及按上表不能" : principle "A4.1" "func box(xs: Array[int?]) -> Array: return xs 若换成不带标签的编码副本，box(xs).append(null) 不会增加 xs.size()。Array[Hit] 的字段表副本也一样。"

clause "6.1.1a" "85bbdc58c239"
| "| 引擎原生值" : fact IntoVariant OutOfVariant
| "裸 `Callable`" : fact FunctionToBare NativeRoundTrip
| "裸 `Variant`" : fact NativeRoundTrip
| "裸 `Array`" : fact ArrayToBare LabelStays
| "`Packed*Array`" : fact IntoVariant PackedInVariant
| "保持宿主原生种类" : fact VariantKeepsKind NativeRoundTrip
| "与值" : fact NativeRoundTrip PassVariant PassHandles ArrayShared
| "（裸 `Variant`" : unreasoned "@reflect func f() -> void:\n\tvar s := Sprite2D.new()\n\tvar e: Variant = s.get(\"texture\")\n\ts.free()\n\tvar v: Variant = e\n\tprint(typeof(v), \" \", v == null)\n§3.1.1 第 3 点把编号零的 OBJECT 也算作空态，§4.4.2b 要求裸表保留两种键。若这里只指由 None 新造的载体，应限定来源。若指所有裸值，与保持原生种类冲突。"

clause "6.1.1b" "97c21cefd6a3"
| "| 无载荷枚举" : principle "A2.3" "声明给出每项的整数编号，取出编号和在目标枚举里认领编号都有确定含义。"
| "跨界传 64 位整数" : fact EnumToNumber EnumNumbers LabelOfEnum IntEdges
| "入境时用户封闭枚举" : principle "A3.2" "enum State { OFF, ON } 只能交付这两项。让 count(x: State) 收到 27，会让已穷尽的 match 没有分支。" unlike EnumSlots TypedNumbers
| "（越界报" : principle "A7.2" "已知目标却无对应成员，必须在交付前失败。按名入口由 §6.3.2 的失败通道报告。" unlike EnumSlots
| "引擎开放枚举" : principle "A2.3" "开放枚举允许表外编号，旧脚本读到新引擎项时仍有原整数可传回。不能仅因名称未知而丢掉它。"

clause "6.1.1c" "3e2fa6ba9fdc"
| "| 对象、脚本类" : fact UpKeepsObject PassHandles
| "接口、" : principle "A3.6" "§4.2.1 的接口视图指向实际对象，交付它不另造实现者。"
| "`PackedScene[T]`" : unreasoned "@reflect func spawn(s: PackedScene[Sprite2D]) -> void:\n\tprint(\"entered\")\n\tvar n := s.instantiate()\n\tn.free()\nfunc by(name: StringName, v: Variant) -> void: print(call(name, v))\n@reflect func f() -> void:\n\tvar s := PackedScene.new()\n\tvar root := Node2D.new()\n\ts.pack(root)\n\troot.free()\n\tvar v: Variant = s\n\tprint((v as PackedScene[Sprite2D]) == None, \" \", PackedScene[Sprite2D].try_from(v).ok() == None)\n\tby(&\"spawn\", v)\n§6.6.3 只承诺成功实例化时根满足 T，要求新取视图时查根，禁止试实例化取证。§6.1.2 要求入境整批满足声明，但没说为宿主来值建立 PackedScene[T] 是否也要在入口查根。两者决定能否先打印 entered。"
| "传同一宿主对象" : fact UpKeepsObject NativeRoundTrip
| "**入境接收**" : principle "A6.3" "宿主只交对象。用 Object 卸下再挂脚本，旧类名不证明仍实现接口，须从此刻活着的实例取得绑定及实现依据（6b1d992 modules/gdscript/gdscript_function.cpp:91-126）。"
| "（容器里已释放" : names
| "**出境交付**" : principle "A6.3" "对象仍存活时，卸下再重挂同一脚本也已换了实例。交出旧脚本类或接口引用前若不核对原绑定，外方就能在新实例上执行。" unlike NewBindingArgument DeadScriptCarrier
| "必须先核验原脚本绑定" : unreasoned "class Unit extends Node: pass\n@reflect func f() -> void:\n\tvar u := Unit.new()\n\tu.free()\n\tvar v: Variant = u\n\tprint(typeof(v), \" \", is_instance_valid(v))\n这里要求原绑定仍有效，按字面对象释放后也应拒绝。§6.1.2 第 1 点说的是宿主交来的值，没有说明已释放的脚本类或接口引用出境时能否只交旧编号。ch6/unbound-variant.pet 的 each(\"freed\") 按允许交出写。"
| "（仅交底层对象" : principle "A3.5" "接口授权只在该视图内成立，不能借交出对象把接口方法都注册为可按名调用。"
| "已保值上转" : principle "A3.6" "§4.2.2 的 Node 视图只指对象。原脚本卸下，活着的 Node 仍能传给 add_child。"
| "且向任何会使用" : principle "A7.2" "6b1d992 core/variant/variant.cpp:2052-2054、binder_common.h:57-60、variant_caster.h:139-140 取旧指针，调试版查类时就可能解引用，发布版直接交给方法。add_child(gone) 不能交这个指针。"
| "必须在最后一次" : principle "A6.3" "后一个实参求值或临时值的删除通知能 free 前一个节点。只有在最后一次交权后仍登记且载体维持至接手，才可用该对象。"
| "严禁传递" : principle "A7.2" "旧地址可能已释放或被另一对象占用，不能靠解引用旧地址查身份。"
| "（`is_instance_valid(x)`" : fact KindOfFreed BindingProbe
| "与 `weakref(x).get_ref()`" : fact BindingProbe WeakOfNode WeakAfterFree
| "**均不证明" : principle "A6.1" "BindingProbe 中卸下后对象仍活，重挂后类也相同，仅凭这两项观察都不能证明原绑定。"

clause "6.1.1d" "07f82eaeab73"
| "| 单层可空" : principle "A5.2" "Some(x) 也必须能交出，不能仅看这次的实参恰为 None。"
| "且 `T` 的有值" : follows nullable_crosses from "A4.1"
| "`None` 传 `NIL`" : worded "可空对象在 Variant 中一律交出编号零的 OBJECT。选 NIL 与 null 及非对象的 None 同形（NullKinds），便于裸容器按同一个键查找。若有宿主入口必须区分新传的空对象与 null，再议。" "@reflect func f() -> void:\n\tvar n: Node? = None\n\tvar v: Variant = n\n\tprint(typeof(v))"
| "（对象指针位" : principle "A3.6" "对象指针位没有 Variant 标签，空值沿用 6b1d992 core/variant/variant.cpp:2052-2057 的空指针。"
| "`Some(x)`" : principle "A4.1" "有值时直接交付同一载体，Some(xs) 不能重新打包成另一数组。"
| "入境可空对象位" : principle "A3.6" "§3.1.1 第 3 点的两种空载体都没有可交出的对象，沿用同一个空标签。NullArgumentKinds 能从两种载体观察空。"
| "但**收到非零" : principle "A3.2" "旧编号仍指原身份，释放不改变可空标签。6b1d992 core/variant/variant.cpp:2060-2068 能区分编号零与已释放。" unlike FreedEqual
| "（因无法恢复" : principle "A3.6" "按 §6.1.2 第 1 点单独传给对象形参的死引用会被拒收，可空只多接受空态。容器读出的是已存引用，另见第 2 点。"

clause "6.1.1e" "ff6c35115da2"
| "| 参数化容器" : principle "A5.3" "能承接整份写域且通过本次验收的原生数组和字典可以直接接手，不要求容器是本语言创建的。"
| "递归要求" : principle "A5.2" "任一层的任一位置都可被写入再从宿主取出。即使外层只标 Array，Array[Array[Hit]] 的内层仍得原样传 Hit。字典的键和值也都可单独取出。"
| "位置为单层可空" : worded "U 的标签放不下 NIL 时用通用标签，入口和每次有型读取时重查。枚举槽也要重查编号，§6.5.1 第 4 点已用通用属性承载 int?。这里选择让可空槽沿用 U 的具体标签，宿主能从空容器辨认有值种类，代价是非对象的可空槽不能共享。若实际工程需要与无标签数组持续共享再议。" "@reflect func f() -> void:\n\tvar xs: Array[int?] = [1, None]\n\tvar a := Array(xs)\n\ta.append(3)\n\tprint(xs.size(), \" \", a.size())"
| "如 `Array[Node?]`" : fact LabelHoldsNull MissingNode
| "其余单层可空位置" : worded "同一备选方案也可让 Dictionary[String, float?] 的值位标通用。沿用具体标签时，6b1d992 core/variant/variant.cpp:560-570 对 NIL 只放行对象槽。NullAmongInts 中追加失败并漏项，NullInDictionary 中下标写入失败。这里采用显式换表。" "@reflect func f() -> void:\n\tvar d: Dictionary[String, float?] = {\"a\": None}\n\tvar raw := Dictionary(d)\n\traw[\"b\"] = 1.0\n\tprint(d.size(), \" \", raw.size())"
| "宿主容器须能" : principle "A2.531" "若把 Array[Node2D] 交作 Array[Node]，随后 append(Control.new()) 合乎声明却不能兑现。不能按当前内容缩小写域。"
| "且满足 §6.1.2" : names
| "跨界保持同一" : principle "A4.1" "调用方持有原引用。另造数组或字典会让一方的成功写入在另一方消失。"
| "例如 §3.4.3" : principle "A3.6" "单项字面量沿用该位置的信号签名和形参名表，来源授权不属于签名。"
| "该签名也允许" : principle "A3.5" "若 @reflect signal left(x: int) 与私有 signal right(x: int) 同签名，var a := [left] 后仍能 a[0] = right。让它原样共享就会把未经按名授权的端点交给宿主。"

clause "6.1.1f" "2293683d8d2d"
| "| 有签名的同步函数" : principle "A2.3" "目标与可调用签名都已知，宿主能凭 Callable 调用，无须另把方法按名公开。"
| "所有形参与返回类型" : principle "A5.2" "宿主可能填入任一形参并使用结果。把 func(Hit) -> int 当普通 Callable 交出，宿主调用时无从原样交出 Hit。void 没有结果槽。"
| "封装为自定义" : principle "A3.5" "Callable(self, \"hidden\") 走按名查找，不能行使私有方法值已授的调用权。自定义目标可携带原绑定和签名，交回时须按 §6.3.3 查证，任意同名 Callable 不够。tests/cases/ch6/gdscript-functions 的 ours 把本语言函数传给 GDScript 后取回，外方再绑过参数的值不能沿用原签名。" unlike MethodCarrier
| "（闭包捕获" : principle "A2.1" "宿主只收到调用权。捕获 Hit 而返回 hit.damage 的闭包，边界上只有整数经过，要求 Hit 可跨界会多拒绝这次调用。"

clause "6.1.1g" "27dc2235413b"
| "| 有签名的信号" : principle "A2.3" "可由宿主识别且载荷能交付的端点有对应信号。"
| "全部载荷形参" : principle "A5.2" "signal hit(n: int, h: Hit) 的第二项同样要投递，不能因第一项能交就遗漏它。"
| "且为宿主原生信号" : principle "A3.5" "裸 Signal 允许外方用对象和名字重找端点。私有脚本信号不能因被某人拿到有签名引用就开放按名访问。" unlike FunctionToBare
| "可转为原生" : fact SignalsEqual FunctionToBare SignalAgain

clause "6.1.2.1" "053ede9b3f6b"
| "**入境即整批验清**" : names
| "宿主交来的参数" : principle "A5.3" "形参的类型是入口对整批实参的要求。只验宿主标签会把 [27] 当成只有 OFF 和 ON 的 State 数组。" unlike EnumSlots DictPartial
| "返回值" : principle "A5.3" "调用者接手时已经可以使用声明结果。不能把 2.5 截成 2，也不能以构造的 0 冒充错误返回。6b1d992 modules/gdscript/gdscript_vm.cpp:2820-2834 两版都构造默认值，仅调试版写出失配原因。" unlike OutOfVariantLooks
| "属性写入" : principle "A7.1" "set 把值交给 setter 或存进属性之前就要满足声明。先存入 27，之后再报枚举越界，旧值已经丢失。" unlike SetNumbers EnumSlots
| "信号投递" : principle "A5.1" "由宿主分派的每次投递都是入口，信号名不证明实际传来的载荷合乎接收签名。" unlike SignalNumbers
| "等待结果" : principle "A5.3" "恢复时才收到外部发来的值。声明 int 的信号也能按名发出字符串，不能把这个字符串作为 int 交给恢复点。" unlike AwaitWrong
| "和远程检查器修改" : principle "A3.6" "外方修改同一个属性，值来自远程检查器也只能按该属性的声明接手。"
| "**在目标接手时" : principle "A6.1" "后一个实参能清空前一个数组再放入坏项。每一项曾经单独合格，不能推出接手时有过完整的一批合格输入。"
| "按目标类型逐层" : principle "A5.3" "Dictionary[Object, Array[Node]] 只看外层会放过值为 Array[int] 的项，甚至空的内层也带着错误的写入限制。" unlike InnerArgument LabelOneLevel
| "裸 `Variant`" : principle "A2.1" "Variant 只接收一个原生值，没有指定 xs[0] 该是哪一种。对混装的 [1, \"a\"] 再加同型条件会拒绝合法数据。"
| "即使函数体只调" : principle "A5.3" "count 不读元素也已经接手。不能让是否能调用随函数体里后来添的一次下标读取而变化。" unlike MissingNode EnumSlots
| "在入口报" : principle "A7.2" "违约在接手前拦截。按名调用经 §6.3.2 的返回码由发起方报告一次。"
| "指出首个违约" : worded "列出同批的全部坏项。报首个沿用宿主调用协议的一个实参下标（6b1d992 modules/gdscript/gdscript_vm.cpp:546-564），不用为其余项继续求证。如果批量修复需要完整清单再议。" "@reflect func count(a: Array[Node], b: Array[Node]) -> int: return a.size() + b.size()\nfunc by(name: StringName, v: Variant) -> void: print(call(name, v, v))\n@reflect func f() -> void:\n\tvar a: Array[Node?] = [None]\n\tby(&\"count\", a)"
| "与嵌套键或下标路径" : contradicts "enum State { OFF, ON }\n@reflect func count(xs: Array[State]) -> int: return xs.size()\nfunc by(name: StringName, v: Variant) -> void: print(call(name, v))\n@reflect func f() -> void:\n\tvar xs: Array[int] = [0, 27]\n\tby(&\"count\", xs)\n§6.1.2 第 1 点要求指出坏项下标 1。§6.3.2 第 1 点要求按名入口只答 CALL_ERROR_INVALID_ARGUMENT，入口不另报错。6b1d992 core/variant/callable.h:56-69 的 CallError 只有错误码、实参下标和预期种类。把 27 移到第 0 项，调用方拿到的三项仍相同，无法据此报告路径。"

clause "6.1.2.1a" "b0e05d12e775"
| "**接收转换**" : names
| "运行时才知道" : principle "A3.6" "目标已有声明且本次交出的是这个值自己。认出实际种类后，源和目标就都确定了，不能借宿主构造器多走一步。§3.1.1 第 2 点也排除数转 bool，1 和 2 都会变成 true。普通 Variant 局部赋给 int 仍须显式取值。" unlike NumericLocals NamedNumbers TextLocal
| "种类与声明不同" : principle "A3.6" "沿用 §3.1.1 的拓宽、文本和数学值转换，包括 rounds、tidies 的取舍。StringName 不经 String 绕到 NodePath，整数转浮点仍可能舍入。"
| "如 `v: float`" : fact TypedNumbers NamedNumbers
| "整数与" : fact TypedNumbers NamedNumbers
| "无载荷枚举还接受" : fact WholeEnumArgument
| "有限、" : principle "A7.2" "NAN、正负无穷都没有可交付的整数值。6b1d992 core/variant/variant.h:341-351 直接做 C++ 浮点转整数，结果不可依赖。" unlike IntegerLimits
| "无小数部分" : principle "A4.1" "放过 1.5 与 -1.5，分别会和 1、-1 合并。正负零按 §4.4.2c 是同一个数，都可取整数 0。" unlike TypedNumbers NumericLocals
| "且落在" : principle "A7.2" "最小值 -2^63 可表示，2^63 已超上界。以浮点数比较 <= MAX_INT 会连 2^63 一起放过，因为上限向上舍入。最近的较小浮点数 9223372036854774784 仍可交付。" unlike IntegerLimits
| "如 `level: int`" : fact TypedNumbers NamedNumbers
| "因为 `JSON.parse`" : fact JsonNumbers
| "封闭枚举照样" : principle "A3.2" "3.0 能给出整数 3，不保证枚举里有 3。State 仅有 0、1 时仍不能交付 3。" unlike EnumSlots TypedNumbers
| "目标为 `T?`" : principle "A3.6" "有值时只向 T 交付一次，可空层不隔开接收转换。1.5 交给 int? 仍失败，不能以失败冒充 None。"
| "`NIL` 以外的值" : unreasoned "@reflect func show(n: int?) -> String: return str(n)\nfunc by(name: StringName, v: Variant) -> void: print(call(name, v))\n@reflect func f() -> void:\n\tvar s := Sprite2D.new()\n\tvar v: Variant = s.get(\"texture\")\n\ts.free()\n\tvar a: Array = [v]\n\tprint(int?.try_from(v))\n\tfor n: int? in a: print(n)\n\tprint(show.callv(a))\n\tby(&\"show\", v)\n§6.1.1d 明确零编号 OBJECT 交给可空对象位得 None。交给 int? 时，按这里的 NIL 限定要把 OBJECT 交给 int 而失败，按 §3.1.1 第 3 点先认 Variant 的空层则得 None。缺少对非对象可空位置统一采用哪条的说明。"
| "转换不了" : principle "A7.1" "不能用目标类型的默认值或改过的值提交。TextArgument 中传 \"3\" 给整数形参也失败，set 却会试用构造器。" unlike SetNumbers
| "如 `1.5`" : principle "A4.1" "若让它进整数槽，1.5 和 1.0 将不可区分。" unlike TypedNumbers
| "引擎自己会" : fact TypedNumbers NumericLocals SetNumbers BareNumbers
| "所以必须" : principle "A7.1" "一旦写入，1 已不能说明来的是整数还是小数。"
| "`bool` 不转成数" : choice truthsApart unlike TypedNumbers NumericLocals BareNumbers
| "所以 `level: int`" : principle "A7.2" "true 既不是整数，也没有获准的转换，交成 1 会把实参错位当作成功。" unlike SetNumbers NamedNumbers

clause "6.1.2.1a1" "c5e6116c35e5"
| "这条规则用于" : principle "A3.6" "按运行时给出的种类向已声明位置交付。列举按同一条件适用，§3.3.1 还有签名函数的 fn.callv(xs)，已有裸数组 xs 的各项交给所见签名，不等于把整个数组作一个有类型的实参。" unlike SignedCallv
| "（含场景与资源" : principle "A3.6" "从文件恢复属性与在检查器中写同一属性，使用同一声明，不能让 1.5 只在重新打开场景后变成整数。"
| "按名调用与写入" : principle "A3.6" "找到声明以后，call 和 set 中的实值同样交给声明位置。按名不能比直接交付多出截断或 bool 互转。" unlike NamedNumbers SetNumbers
| "`T.try_from(v)`" : principle "A3.6" "解码已给出每一层的目的类型，取到的原生叶值按同一规则接收。数据不合用 Err 报告，不改变哪些数可交付。"
| "`for x: T`" : principle "A3.6" "取出的一项是这次交给 T 的值。3.0 可交给 int，1.5 不可，不能因下一轮还有项而截断或跳过。" unlike LoopItems
| "经裸容器写入" : principle "A3.6" "底层标签给出这次的接收位置，整数写进浮点槽仍得浮点数，反向不能截断。" unlike BareNumbers
| "以及以裸容器为源" : principle "A3.6" "从裸数组追加或替换时，交付的是各项，仍依各项目标类型接收。" unlike BareBatches BatchWrites
| "`assign`" : principle "A7.1" "字典要连键带值验完整批。裸源表包含 1 和 1.5 时，后者不能交给 int。先截成 1 再覆盖会丢掉前一项。直接写字面量时已按目标逐项静态检查。§4.5.1 的同键覆盖只适用于已经通过转换的项。" unlike AssignFractionKey
| "`merge`、`merged`" : principle "A7.1" "新表或原表都按键和值分别验完整批，再提交。不能因第二项失败只留下第一项。" unlike MergeBadKey MergeBadValue TableDuplicateBad
| "和 `Packed*Array(bare)`" : principle "A3.6" "先取得元素的 int 或 float，再按 §4.4.1d 存入目标宽度。-2147483649.0 先得到合法整数再取低 32 位为 2147483647，从浮点数直接转 32 位整数可能得到另一结果。布尔和小数不能充作整数。" unlike PackedLimits PackedOfAny

clause "6.1.2.1a2" "bea50f103ce9"
| "原样共享的容器" : principle "A4.1" "原样交接保留同一容器。把 PackedInt32Array 复制成 Array[int] 会让形参追加的项在原数组中消失。" unlike PackedArgumentCopy
| "其中的元素" : principle "A4.1" "把 [1] 的项改成 1.0 会连带改变原别名所见的种类。也不能把 PackedStringArray 中转换失败的项丢掉，给正文一份空数组。" unlike PackedArgumentLoss

clause "6.1.2.1a3" "32a5049fdb6c"
| "`as` 与" : principle "A3.1" "视图测试和转换是独立关系。1 有浮点转换，不表示它本来就是浮点数。" unlike AsInVariant
| "`is` 只看" : fact IsByKind AsInVariant
| "如 `Variant(1) as float`" : principle "A3.1" "按 §3.1.3c 取现成视图失败才给 None，显式构造 float 才产生 1.0。" unlike AsInVariant
| "`==` 也不转换" : principle "A3.6" "相等不向任何一边的声明交付，沿用 §4.4.2a、b 对原值的比较。"
| "两个数按" : principle "A4.1" "先舍入就会把 9007199254740993 错认成 9007199254740992.0。" unlike VariantsRounded NumberOrder

clause "6.1.2.1b" "83f599678044"
| "准备输入、取得并持有" : principle "A6.2" "求后一个输入可运行访问器。增持 RefCounted 键也能触发绑定回调（6b1d992 core/object/ref_counted.cpp:74-108），不能假定准备期没有交权。"
| "已取得的证据" : principle "A6.3" "已经保住的独立整数不因别处回调而变，证明覆盖到接手即足够。"
| "其余条件" : principle "A6.1" "别名若能在检查两项之间换掉第一项，两次各自成功不说明存在一次整批成功。这里不保证外方并发写入时的快照。"
| "交权后" : principle "A6.3" "回调可卸下脚本、释放对象或把 [0] 改成 [27]。只要还依赖那项事实，旧结果就不够。"
| "不得仅因" : principle "A2.2" "回调若只记了一行日志，重新核实后整批仍成立，拒收没有挡住任何错误。"

clause "6.1.2.1c" "4895d6ac1a4b"
| "借用和临时持有" : principle "A6.3" "借来的指针或增持取得的对象只有在借用或持有尚未结束时才有该份依据。"
| "依赖它们的条件" : principle "A7.1" "进入被调者、把值写入槽各是一次提交，不能用准备输入时成立而提交时已消失的前提。"
| "不得在核实" : principle "A6.2" "HeldThroughCall 的末项一释放就清空前一个数组。若删除通知改为插入越界枚举，提前放手会把坏值留在验收和入口之间。"

clause "6.1.2.1d" "d643397fb264"
| "**已释放的对象**" : worded "按来路划分，只准从宿主返回值取回死引用。按接收类型划分能让同一个 Variant 经元数据、信号和方法转手后仍可检查存活。若真实调用须在有对象声明的入口直接筛死引用，再议。" "@reflect func valid(v: Variant) -> bool: return is_instance_valid(v)\nfunc by(name: StringName, v: Variant) -> void: print(call(name, v))\n@reflect func f() -> void:\n\tvar n := Node.new()\n\tvar v: Variant = n\n\tn.free()\n\tby(&\"valid\", v)"

clause "6.1.2.1d1" "0221bda1b1de"
| "**`Variant` 位置原样接收**" : fact DeadVariantPaths
| "仍是原来的" : principle "A3.2" "释放不改对象身份。6b1d992 core/variant/variant.cpp:3392-3400 的 is_same 能区分两个都已释放的对象。" unlike FreedEqual
| "引擎调用的返回值" : fact DeadVariantPaths
| "按名读出的属性" : fact DeadVariantPaths
| "`Variant` 形参" : fact DeadVariantPaths
| "属性写入" : fact DeadVariantPaths
| "信号实参" : fact DeadVariantPaths
| "和等待结果" : fact DeadVariantPaths
| "例如 `turret`" : fact DeadVariantPaths
| "得到的值" : principle "A3.6" "释放前放进元数据和放进局部 Variant 都只留同一身份，释放以后也一样。"

clause "6.1.2.1d2" "998d2f1c1209"
| "**有对象类型的位置**" : fact UpLooksAtArgument UpLooksAtField
| "（`T` 或 `T?`" : principle "A3.6" "按本点对独立实参、属性和容器内现存项的区分，前两者沿用有类型形参的拒收规则。脚本类、接口也适用，可空只多接收空态。6b1d992 modules/gdscript/gdscript_function.cpp:83-126 两版对有类型的对象形参都区分空与已释放。"
| "报 `ProgramError`" : principle "A7.2" "单个实参或属性值被拒收时按该入口的失败通道报告，不能只跳过赋值。6b1d992 modules/gdscript/gdscript_vm.cpp:1186-1208 发布版跳过按名赋值的 valid 检查，未实跑。"
| "也不当作" : principle "A3.2" "T? 多出的 None 不含对象身份，非零旧编号不能改写成它。" unlike FreedEqual

clause "6.1.2.1d3" "c1c6634d7bfc"
| "**容器里的元素或键**" : fact DeadInParameter DeadTableEntry
| "整个容器" : fact DeadInParameter DeadTableEntry
| "例如 GDScript" : principle "A3.6" "和 DeadInParameter 中的 Node 一样，Enemy 的数组仍可交给 count。接手的是容器，没有在这里把死引用作为独立的 Enemy 实参交付。"
| "验收之后" : principle "A6.2" "签名没有接管外部节点的释放权。别名可以在接手后立刻 free 其中一项。"
| "读出时" : names

clause "6.1.2.2" "37270c5514ae"
| "**容器共享" : names

clause "6.1.2.2a" "f12106bb5245"
| "入境目标为" : principle "A5.3" "目标给定每层的读写契约。只查 Dictionary[String, Array] 不能保证其中一项是可写的 Array[Node]，只查键也会让字符串落进 int 值位。" unlike InnerArgument DictPartial
| "参数化字典" : names
| "按第 1 点验清" : principle "A5.3" "内容满足本次声明也是入口条件，不能先交付再等坏项被读到。" unlike EnumSlots
| "共享本次传入" : fact PassArrays
| "无须先通过" : principle "A3.1" "视图测试要从源值取得类型资格。入口已有目标声明，能按整数标签和所有现存编号验收 Array[State]，不要求整数标签自己证明枚举身份。"

clause "6.1.2.2b" "c0149146f315"
| "宿主新建" : principle "A6.2" "刚造的 [27] 和曾经出境、通过别名改成 [27] 的数组都不能交给 Array[State]。来历不能证明现状。" unlike LabelOfEnum
| "不得为辨认" : principle "A6.1" "只为记住数组而增持会延长其中资源的寿命，使最后一个脚本引用放手后 weakref 仍能取回资源。求证本身改变了程序。"

clause "6.1.2.2c" "f66cddab5e3d"
| "可原样共享的容器自创建起" : principle "A3.6" "即使尚未出境，get_typed_builtin 和同一对象上的裸写都能观察标签。不能因后来一次交付而改变早先调用的含义。"
| "单一种类标该种类" : fact LabelShows LabelStays SignatureTags
| "无载荷枚举" : fact LabelOfEnum
| "对象另标" : fact LabelExact LabelAfterScript
| "接口只标" : principle "A6.1" "若 One 和 Two 都实现 I，给 [One.new()] 的 I 槽标 One 就无法追加 Two。6b1d992 core/variant/container_type_validate.h:37-44 只记种类、类和脚本，接口资格还须逐值验。"
| "单层可空" : principle "A3.6" "沿用 §6.1.1e 对可空位置的选择。Node 的原生槽能放 NIL，Node? 沿用同一标签。"
| "如 `Array[Node?]`" : fact LabelHoldsNull MissingNode
| "`Variant` 位置" : principle "A2.531" "变成某一具体标签就不能再写其余种类。通用槽可同时写 1 和 \"x\"。"
| "如 `Array[Variant]`" : fact AnyIsBare
| "嵌套容器在外层" : fact LabelOneLevel
| "进入内层" : principle "A6.3" "外层标签不因内层的 int 换成 String 而变。写入内层前须另证那一层能接收声明的值。" unlike InnerArgument

clause "6.1.2.2d" "041718255847"
| "共享容器自创建起" : worded "即使能共享，仍另记每个槽最近一次由本语言写入时的绑定。选原生槽使首次跨界前后及外方原样放回同一对象时都能按同一规则读。若宿主能逐槽证明每次写入的原绑定再议。" "class C:\n\tvar x := 1\n@reflect func f() -> void:\n\tvar c := C.new()\n\tc.x = 2\n\tvar a: Array[C] = [c]\n\tvar o: Object = c\n\to.set_script(null)\n\to.set_script(C)\n\tprint(a[0].x)"
| "读脚本或接口对象时认" : principle "A6.3" "原生槽内只有对象。卸下脚本可令标签仍是 C 而对象已非 C。只有读取时的绑定能证明本次要交的视图（BindingProbe、LabelAfterScript）。"
| "已读出的局部变量" : principle "A3.6" "交到局部后已经是 §4.2.2 的脚本或接口引用。不能因它曾从数组中取出而允许它改指下一次挂载。" unlike NewBindingArgument
| "纯语言容器" : principle "A3.6" "Array[Hit] 按值复制 Hit 的脚本字段，Dictionary[Enemy,int?] 保存原键。没有原生槽交接，和存入局部一样复制原引用。"
| "不得在首次跨界" : principle "A4.1" "一次隐式交付不能让旧别名读出的目标从失效的旧实例变成新实例。"

clause "6.1.2.2e" "cb9b9f442830"
| "入境参数化容器逐层" : worded "凡能承接全部写入的更宽标签一律接收，读时逐项核对。取相同标签使入口和宿主有类型形参共用检查，空的无标签数组也不冒充 Array[int]。若真实 API 普遍只给宽标签再议。" "@reflect func count(a: Array[int]) -> int: return a.size()\nfunc by(name: StringName, v: Variant) -> void: print(call(name, v))\n@reflect func f() -> void:\n\tvar a: Array = [1]\n\tby(&\"count\", a)" unlike DictPartial DictionaryLetIn
| "只有专门契约" : principle "A2.521" "默认按标签对应。提供者可另保证 find_children 的来源和内容，不能把那份保证推广到任一同标签数组。UntaggedArgument 和 DictionaryChecked 中即使实参是数组或字典也要核标签。"
| "两种情形" : principle "A2.531" "空的 Array[Node2D] 也不能作为 Array[Node] 接手，后一声明允许写 Control。仅本次未写不构成可写证明。" unlike AnyIsBare AnyIsBareDict
| "裸容器保留" : fact LabelStays ArrayShared TaggedLookup
| "共享保留" : fact ReadOnlyPass
| "实际写入时" : principle "A6.3" "别名能在求实参时 make_read_only。不能沿用入口时的可写结果。也不能仅因当前只读而拒绝取长度。" unlike ReadOnlyWrite
| "经裸容器写入时" : unreasoned "@reflect func f() -> void:\n\tvar d: Dictionary[int, String] = {1: \"a\", 2: \"b\"}\n\tvar bare: Dictionary = d\n\tprint(bare.has(1.5), \" \", bare.has(true), \" \", bare[1.9])\n\tbare.erase(1.2)\n\tprint(d)\n§4.4.2 对静态 K 先做单步赋值，整数键不能靠截断命中。§3.5.2 以 Variant 为裸表的键类型，§4.4.4 和 §4.5.1 沿用宿主查键关系，TaggedLookup 中宿主先转换键。这里明确写入前要转换，但没有说明 has、get、下标读和 erase 在调用宿主前是否也要按实际标签验键。按宿主协议会删掉 1，按接收转换则不允许提交。get_or_add 命中时只查，未命中时还要写，也缺少查键阶段的规则。裸数组按 §4.5.1 比较值，1.5 不命中 1。" unlike ArrayLookup
| "值（字典则键和值）" : principle "A7.1" "向整数键表写入 bare[3.5] = 4 时，键和值都是本次写入的输入。只验值会让键 3 的旧项被覆盖。" unlike BareBatches
| "按底层容器的类型标签" : principle "A3.6" "未定型槽接收原值。定型槽的声明来自底层标签，写入时适用第 1 点的接收转换。" unlike BareNumbers
| "如底层是引擎的" : fact BareNumbers
| "转换不了" : principle "A7.2" "写入指令成功返回就承诺写成。宿主只打印错误而继续会让下一句误用旧值。" unlike BareTextWrite NullByIndex
| "容器不变" : principle "A7.1" "键或值有一处不合，本次写入都不能部分提交。批量合并也不能留下成功的前缀。" unlike MergeBadKey MergeBadValue
| "如底层是 `Array[int]`" : principle "A3.6" "字符串 \"a\" 没有到 int 的接收转换，不能用 int(\"a\") 的 0 顶替。" unlike BareTextWrite

clause "6.1.2.2f" "3279e22ebd31"
| "外部别名可以" : fact LabelOfEnum LabelAfterScript ArrayShared
| "**每次读取" : principle "A6.3" "入口只验了那一刻的内容。返回、下标、迭代和弹出取到的项，在这次交给有型位置时都要有足够依据。"
| "存活对象的类与绑定" : principle "A6.3" "对象标签没有记每一项的脚本实例，必须从现有对象核实类、当前绑定和接口。" unlike LabelAfterScript
| "封闭枚举值域" : principle "A3.2" "Array[State] 的别名能写入整数 27，读时不能把 27 当作 OFF 或 ON。" unlike LabelOfEnum EnumSlots
| "非空要求" : principle "A3.2" "Array[Node] 的标签也许能装 null，但空载体不能交成一个非空节点引用。" unlike MissingNode
| "及有签名" : principle "A6.3" "Callable 标签不能证明匿名函数接收哪种实参。须有 §6.3.3 的授权域。原生 Signal 只给对象和名字，取得有签名视图还须按 §6.3.4 核实当前来源授权，单有签名不使信号数组可共享。SignatureTags 的两个标签都没有这些证据。"
| "只查 `.size()`" : principle "A2.2" "已接手后只交付长度，不交付任何有类型的项。别名后来放入 27 不妨碍数组有一项。"
| "写入须满足" : principle "A7.1" "标签和可写性都是提交前提，不能让底层先改动再看是否成功。" unlike ReadOnlyWrite
| "不得借宿主" : principle "A4.1" "裸写也不能把 1.5 和 1 合成同一个整数。" unlike BareNumbers BareBatches
| "静默拒写" : principle "A7.2" "只打印而跳过一次 append 会使后续按新长度取值越界。" unlike BareTextWrite
| "或暗中复制" : principle "A4.1" "原引用的持有人必须看见每次成功写入。换表或换数组须显式请求。" unlike Copies

clause "6.1.2.2g" "344c4b133721"
| "**读出已释放的对象**" : fact DeadInParameter DeadTableEntry
| "因此 `for enemy" : fact FreedLoop

clause "6.1.2.2g1" "8ba9a93f376e"
| "交出的引用" : principle "A3.2" "删除不生成新身份，也不抹掉旧编号。Variant 的对象槽有编号和指针两项（6b1d992 core/variant/variant.cpp:2536-2543,3398-3400）。" unlike FreedEqual
| "脚本类和接口" : principle "A3.6" "和局部中的同型引用一样，成员访问还要凭 §4.2.2 的绑定。"
| "而宿主的容器" : principle "A6.1" "槽里没有挂载次数。同一编号上先后两次挂同一脚本再释放，标签和存下的对象编号都相同，无法恢复当时是哪次挂载。"
| "这时的 `b`" : principle "A6.3" "没有存活实例能给出有效绑定，不能拿别的实例代替。"

clause "6.1.2.2g2" "5e3368a0b27c"
| "它生前是不是" : principle "A6.1" "对象可以先换脚本再释放。ObjectDB 已无该项，旧容器标签不能证明释放前最后挂的是哪个类。"
| "经它读写成员" : principle "A7.2" "读写都要有效接收对象，不能对旧地址操作。ReadAfterFree 和 WriteAfterFree 在调试版停止，6b1d992 modules/gdscript/gdscript_vm.cpp:1186-1208,1238-1253 发布版不检查按名访问返回的 valid，未实跑。"
| "调用方法或取方法值" : principle "A7.2" "调用要能进入目标，取方法值也要确定实际目标与所需绑定。死引用都给不出。调试版也在这里停止（GoneMethod、MethodAfterFree）。6b1d992 modules/gdscript/gdscript_vm.cpp:2039-2051 发布版原生方法调用直接取指针，未实跑。"
| "`is` 得" : unreasoned "@reflect func f() -> void:\n\tvar n := Node2D.new()\n\tvar a: Array[Node] = [n]\n\tn.free()\n\tvar x := a[0]\n\tprint(x is Object, \" \", (x as Object) == x, \" \", x is Node2D, \" \", (x as Node2D) == None)\n§3.1.3a 的保值上转恒真且原样保留，只有动态取新视图才得 false 和 None。这里缺少适用范围。6b1d992 modules/gdscript/gdscript_vm.cpp:905-935 两版的 is 遇死对象都中止，仅调试版给出原因。" unlike SureOfFreed IsOnFreed
| "`as` 得" : principle "A3.6" "按 §3.1.3c 重新取视图时，失效按普通失配处理。已有上转依据见前一项。6b1d992 modules/gdscript/gdscript_vm.cpp:1653-1668,1685-1699 对死对象的转换仅调试版先拒绝，发布版直接取指针查类或脚本，未实跑。" unlike AsOfFreed
| "`==` 只比较" : principle "A3.2" "对象消失不合并两个旧编号，和局部变量中的死引用同样按身份比较。" unlike FreedEqual
| "没有操作的结果" : principle "A6.1" "可查的是身份和当前是否有效，操作不能以无法恢复的旧类为前提。"

clause "6.1.2.3" "ae5cacb61a7e"
| "**语言字典与宿主字典" : names
| "在键和值均满足" : principle "A5.2" "键可共享也不等于值可跨界。Dictionary[int, Hit] 能查整数键，仍不能在原表里交付 Hit。"
| "`Dictionary[K, V]` 原样共享" : follows Crossing.key_domain from "A5.3" "A6.1"
| "除下文已释放" : names
| "对所有允许存入" : principle "A5.3" "两边操作同一张表。一键对应两项会使覆盖遗漏一项，两键对应一项会使删除连带删掉另一键。即使创建时没有任何条目，允许的每一次写入仍须成立。" unlike VariantKeyed TableKeys
| "原生查找命中" : follows Crossing.same_entry from "A5.3" unlike NestedKeys
| "两方哈希数值" : principle "A3.1" "两方各自在自己的表里先筛哈希再比较，只要求各自同键有同一哈希。没有把一方的哈希拿去另一方寻址。"
| "共享不得破坏" : principle "A6.1" "§4.4.4 的冻结保证要覆盖所有出口。EqualBeforeEdit 中 Array[int] 和 PackedInt32Array 的 [1] 都能被另一份 [1] 查回。即使比较完全一致，外方经 keys()[0] 取得 Array[int] 再 append(2)，存入的 [1] 就失查。PackedInt32Array 键也能这样改，字典键可经 keys()[0][3] = 4 插入新项。" unlike MutableKeys KeyChanged PackedRoot

clause "6.1.2.3a" "4b25a4c5b92a"
| "**标量键**" : names
| "先按 §4.4.2" : principle "A3.6" "有静态 K 时，写、查、删使用同一个交付域。先把整数 1 转成浮点键 1.0，和在裸表里把整数与浮点直接当键是两回事。" unlike TypedKeys
| "再核对相应" : principle "A6.3" "整数标签不证明是合法枚举项，进入查找前还要验编号。"
| "和查找规则" : fact PathRidLookup InDictionary NanKeys KeyComponents
| "浮点键须使" : follows Crossing.numeric_shares from "A3.6"
| "同种 `NaN`" : fact NanKeys KeyComponents
| "正负零同键" : fact NanKeys FirstKey
| "且同键均能查回" : principle "A3.6" "Crossing.numeric_shares 证明逐分量比较与 §4.4 的归一结果一致。还须有同键同哈希，6b1d992 core/templates/hashfuncs.cpp:51-67、hashfuncs.h:176-188、core/variant/variant.cpp:2853-2855 在哈希前也统一零与 NAN，NanKeys 试了不同载荷。"
| "混用 `String`" : fact InDictionary UnicodeOrder
| "不得靠宿主" : principle "A4.1" "有静态 K 时，1.5 不是可交给 int 的键，不能交给宿主截成 1 再称已命中。经裸表查删是否先按实际标签验键，见第 2 点的空缺。" unlike TypedKeys

clause "6.1.2.3b" "03cd40c97bfc"
| "**身份键**" : names
| "存活对象与" : follows Crossing.objects_share from "A3.6"
| "表内强引用保活" : fact RefKeyHeld
| "按 `ObjectID`" : principle "A3.6" "§4.4.2g 的身份不含脚本绑定。活对象的不同编号对应不同现址，宿主的指针比较给同一答案（HandleKeys）。"
| "存活对象绝不" : principle "A6.3" "6b1d992 core/variant/variant.cpp:2983-2985,3209-3212,3384-3389、variant_op.h:518-524 先按指针哈希，再按编号取有效对象比较。复用地址也不会使活指针等于死键取出的空指针。NIL 连种类也不同。"
| "非 `RefCounted`" : worded "拒绝共享可能被外方释放的对象键。选保留节点表共享，只放宽死键的命中。宿主以旧指针算哈希，两个死键若哈希碰巧相同，比较时都是空指针。若需在释放后可靠地逐键删除而纯语言表不够用，再议。" "@reflect func f() -> void:\n\tvar n := Node.new()\n\tvar d: Dictionary[Node, int] = {n: 1}\n\tvar bare: Dictionary = d\n\tn.free()\n\tprint(bare.size(), d.keys().size())"
| "拿已释放对象" : principle "A6.1" "同哈希的死键与另一死对象或编号零的 OBJECT 比较都可能相等。ReleasedKeys 只试到分别找回的情况，不能据此保证按旧编号命中。"
| "但须保持" : principle "A7.2" "即使不保证命中也不能解引用旧指针。6b1d992 core/variant/container_type_validate.cpp:54-78 调试版查 ObjectDB 并拒绝，发布版用裸指针查类。不能把死键直接交给它试。TypedDeadKeys 中 has、get、erase 都打印错误，复制还会丢项。"
| "遍历、`keys()`" : principle "A3.6" "取已有条目与拿键另作查找不同。keys 能取出死键（DeadTableEntry），遍历也须交出同一身份，不能重查失败便跳过。"
| "不得当作" : principle "A3.2" "对象被释放不删除条目，也不能把原来的非空身份换成 None。"
| "纯语言字典" : principle "A3.6" "§4.4.2g 的同键是对象身份。纯语言表不依赖宿主死键查找，两个已释放对象作 Variant 键仍各有一项。"
| "及直接 `==`" : principle "A3.2" "释放前不同的编号，释放后也不是同一对象。" unlike FreedEqual
| "函数" : principle "A6.1" "缺少稳定的身份判据或同键哈希，已存的键就无法保证还能找回。"
| "与信号须有" : unreasoned "class Bell extends Node:\n\t@reflect signal rang()\n@reflect func f() -> void:\n\tvar b := Bell.new()\n\tvar o: Node = b\n\to.queue_free()\n\tvar s: Signal = b.rang\n\tvar d: Dictionary[Signal, int] = {s: 1}\n\to.set_script(null)\n\to.set_script(Bell)\n\tvar t: Signal = (o as Bell).unwrap().rang\n\tprint(s == t, \" \", d.has(t))\n§4.4.2g 的有签名脚本信号按绑定和声明，换绑前后是两键，SignalKeyAgain 的宿主只见一键。裸 Signal 按 §6.3.4 已抹掉绑定，两边都只见一键且不能原地改身份。Builtin.hostKey 仍排除裸 Signal，缺少这个额外拒绝的依据。"
| "仅凭对象与信号名" : follows Crossing.loses_identity from "A3.6" unlike SignalAgain SignalKeyAgain
| "有签名函数交出" : principle "A3.6" "§4.2.3 的连接以目标去重，交出的自定义 Callable 也按该目标处理，否则重新取得同一目标将无法断开。"
| "不区分 `bind`" : fact BoundEqual HandleKeys
| "这与语言内" : principle "A3.6" "设 func m(n: int) -> int: return n，m.bind(1) 和 m.bind(2) 的返回值不同，§4.2.3 每次分配一个函数身份，哪怕两次都绑 1。" unlike BoundEqual
| "因此键为有签名" : follows Crossing.loses_identity from "A5.3" unlike HandleKeys
| "裸 `Callable`" : fact HandleKeys BoundEqual

clause "6.1.2.3c" "229055eb4bd2"
| "**不能原样共享" : names
| "例如两个分别" : principle "A3.6" "§4.4.2d、h 对子项递归判同键，两个浮点 NAN 同键，故两个 [NAN] 也同键。" unlike NestedKeys
| "原生表却" : fact NestedKeys RawCopyKey
| "以字典为键时" : principle "A3.6" "§4.4.2h 只要求条目配对。{1:2, 3:4} 和 {3:4, 1:2} 在语言里是同一键，宿主查表却可失查。" unlike TableKeys
| "原生哈希" : fact TableKeys
| "普通可写的" : principle "A6.1" "Variant 可存放 [NAN]，也可存放上述两张字典。这些值既有查找分歧，又有经 keys() 改写原键的途径。" unlike VariantEdit
| "即使当前为空" : principle "A5.3" "若把空的 Dictionary[Variant,int] 交成裸表，随后写入两个分别构造的 [NAN] 就可能从一项变成两项。入口查不到坏项不能证明以后的写域安全。" unlike VariantKeyed NestedKeys
| "显式换表" : names

clause "6.1.2.3d" "0dda7a7c2c92"
| "**可空对象键" : unreasoned "@reflect func f() -> void:\n\tvar d: Dictionary[Texture2D?, int] = {}\n\tvar bare: Dictionary = d\n\tvar s := Sprite2D.new()\n\tbare[null] = 1\n\tbare[s.get(\"texture\")] = 2\n\ts.free()\n\tprint(d.keys())\n\tfor k in d: print(k)\n\tprint(d.duplicate(), \" \", d.duplicate(true))\n\tvar e: Dictionary[Texture2D?, int] = {}\n\tprint(e.merged(d), \" \", e.merged(d, true))\n\te.merge(d)\n\tprint(e)\n\te.assign(d)\n按 None 查删时不能当作缺项或任选一项。§4.4.2b 说遇双空键报错，本点只明确入境和对 None 的查找或提交。没说 keys 和 for 能否交出两次 None、复制能否照抄两项，也没说 merge、merged 和 assign 是否都要在 §4.5.1 按目标同键合并之前拒收这种源表。实跑复制保留两项，merge 只留首项，merged 依覆盖选项留首项或末项，assign 却报错。" unlike TwoEmptyCopies
| "本语言在表中" : principle "A3.6" "没有旧键可沿用时，沿用 §6.1.1d 给 None 选的 NIL。"
| "入境验收或运行期" : follows Crossing.one_empty from "A5.3"
| "若表中仅存在" : principle "A5.3" "NIL 和编号零的 OBJECT 都解成 None。只有一种已存时，它就是唯一待查、覆盖或删除的项，另找 NIL 会漏掉原来的空对象键。" unlike EraseNull
| "（**不就地篡改" : principle "A2.531" "外方能从 typeof(keys()[0]) 观察原键种类，覆盖值并没有改键的权利。"
| "若入境或运行期" : follows Crossing.one_empty from "A5.3" unlike NullKeys
| "因两者合并" : principle "A7.1" "两项都解成 None 就没有唯一目标。接手前和再查、写、删 None 时都须在动表前拦下。" unlike EraseNull DoubleEmptyWalk
| "（不得当作" : principle "A7.1" "明有两项却当作缺项会执行错误的插入，任选一项更新也无法满足一一对应。查找必须报告冲突，提交前必须保持两项原状。" unlike EraseNull DoubleEmptyWalk

end Basis
