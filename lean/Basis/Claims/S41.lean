import Basis.EngineEvaluation
import Basis.EngineTypes
import Basis.EngineKeys
import Basis.EngineInfer
import Basis.EngineContainers

namespace Basis
open Godot

clause "4.1.1.1" "900eb390b2fe"
| "**严格顺序求值**" : worded "普通成员只在使用时读，允许后面的表达式改变前一操作数。这里统一在出现处读，增加 getter 不改变读值时点。" "var n := 1\nfunc change() -> int:\n\tn = 4\n\treturn 0\nfunc f() -> int: return n + change()" unlike LateMember PlainArgument

clause "4.1.1.1a" "362b0a1b3b61"
| "二元运算" : principle "A3.6" "按第 1 点，左边是普通成员也在出现处读，与有 getter 时同序。" unlike LateMember
| "后右操作数" : fact EvalPairs CompareOnce EvalOrderAwait

clause "4.1.1.1b" "cd3497be0f26"
| "函数与方法调用" : worded "先算实参，再算接收者。这里让写在前面的接收者与二元运算的左边同序，修改副本所需的读取另见 §4.3.2。" "var n := 0\nfunc receiver() -> Array[int]:\n\tn = 1\n\treturn [1]\nfunc read() -> int: return n\nfunc f() -> void: print(receiver().has(read()))" unlike CallOrder
| "再从左到右求各显式位置实参" : fact CallOrder
| "与具名配置实参" : principle "A3.6" "给字段写出名字只改变实参去处，§5.1.2 与位置实参同按出现顺序取值。"

clause "4.1.1.1b1" "dd82f02fe2dc"
| "**入口前缀与跨签名重组**" : principle "A6.1" "调用者只知道静态签名 G，显式实参只能先按 §3.3.1 交付给 G，不能要求调用者知道覆盖实现 F 的形参。裸数组里的 3.0 交给 int 形参先按 §6.1 验收为 3，覆盖实现改收 Variant 也应见整数。" unlike SignedCallv CallVNested
| "交入运行时选中的实际实现" : fact CallEnter OverOwnDefault
| "实现的形参类型较宽时" : principle "A6.1" "按 §2.6.3.2d 兑现两侧签名。调用者只承诺 G，正文可以依赖 F，入口须将前者交出的值转换到后者。"
| "（`super`" : fact SuperBySource CallEnter
| "有签名 `fn.callv(arr)`" : principle "A3.6" "与上条调用取值顺序相同，数组是唯一显式实参。" unlike CallOrder
| "并按 §4.1.2" : principle "A3.6" "传入已有数组时取一段浅层实参，形参不随原槽替换（CallvItems）。§3.2.4 直接写出的字面量逐项作实参。已有数组所取内部段的释放空缺合记在 §4.3.1.1b（CallvDrop）。"
| "核验个数" : principle "A7.1" "按 §3.3.1 一次交付整列，不能已开始执行才发现末项不能交付。"
| "违约报" : principle "A7.2" "不能用空值冒充有签名的结果，也不能截断小数满足整数形参（A4.1）。" unlike CallvCheck
| "且不进函数体" : principle "A7.1" "个数、类型未验收时不得交权给正文。CallvCheck 的少传、多传与字符串都未进正文。"
| "若实际实现的固定" : fact ActualPrefix OverRestDefault
| "仍省略的可省形参" : fact OverOwnDefault FreshDefaults
| "（异步函数在收养新任务后" : principle "A3.6" "默认式是被调函数的代码，§5.3.1 收养后才有这个函数的所有者，才能归属默认式启动的任务。"
| "静态函数在首用初始化后" : principle "A3.6" "§5.2 把静态调用列为实际使用，进入它的第一段代码前须按首次使用协议处理。ClassTime 中初值在调用方执行前已求，默认式仍在调用时才求。"
| "按**形参声明顺序**" : fact FreshDefaults OverOwnDefault
| "（可见已绑定" : fact FreshDefaults
| "异步函数/lambda" : fact AwaitDefault DefaultLambda
| "**每次省略调用" : fact FreshDefaults
| "容器字面量" : fact FreshDefaults
| "任一默认式触发 `?`" : principle "A3.6" "§3.4.4 早返的是默认式所属函数，跳转后没有到达后续参数或正文。"
| "`ProgramError`" : principle "A7.2" "形参缺值不得进正文，错误沿所属调用传播。FailDefaults 也跳过后续默认式与正文。"
| "或任务停止时" : principle "A3.6" "§5.3.2 在停止点之后只许清理，后面的默认式同样是用户代码。"
| "固定形参就绪后" : fact ActualPrefix FreshDefaults
| "（**即使余参" : fact FreshDefaults

clause "4.1.1.1b2" "7c64979ab56f"
| "**`Option` 与 `Result`" : principle "A3.6" "§3.5.2 列的是普通方法。消息、默认值与函数值都是显式实参，和 d.get(k, default) 一样即使不用也先求值。"
| "再按接收者标签" : principle "A3.6" "分支由 §3.5.2 两种接收类型的标签决定，不能把求出函数值和调用该函数混作一次操作。"
| "（成功侧" : principle "A3.6" "取成功载荷的四个入口都交付同一层的值。"
| "`None`/`Err` 上" : principle "A7.2" "没有成功载荷也没给替代值，不能向调用者交付 T。"
| "`unwrap_or(d)` 交" : principle "A3.6" "带默认值的入口交现成的 d，带生成函数的入口只在需要替代值时调一次，Result 的失败分支还提供错误载荷（§3.5.2）。"
| "`map`/`and_then`" : principle "A3.6" "和单项的 map 一样，在有 T 的分支对载荷调用一次。§3.5.2 前者回调返回 U，需构造成功分支，后者已返回完整分支。"
| "`filter`" : principle "A3.6" "沿用 §4.5.1 的谓词语义，有项才试一次，谓词为真保留原项。"
| "`ok_or`" : principle "A3.6" "同 unwrap_or 两种默认值来源，只在没有 T 时取现成的 E 或调一次生成函数来造 Err。"
| "/`or`/`or_else`" : principle "A3.6" "沿用同组 unwrap_or、unwrap_or_else 的接收者优先与失败才调用规则，按 §3.5.2 交付整个分支。"
| "`map_err`" : principle "A3.6" "与 map 对称，只有 Err 带有可交付给该回调的 E。"
| "`ok`/`err`" : principle "A3.2" "命中所取分支才有载荷，须另包一层 Some，以便区分载荷为 None 和分支未命中。"
| "`flatten`" : principle "A3.6" "与 and_then 传回内层原值相同，外层为空时没有可交付的内层分支。"

clause "4.1.1.1c" "3eada789ac1d"
| "值限定静态成员" : fact StaticQualifier TypedStatic
| "`expr.STATIC_MEMBER`" : worded "只对静态变量、方法和运行时才查到的成员求限定式。静态已知的常量和枚举项可以直接替换为值。§2.3 第 5 点与 §3.6.3 第 3 点统一保留限定式的副作用，避免仅补返回类型就删掉一次调用（DynamicQualifier）。" "class C:\n\tconst K := 3\n\tenum { V = 5 }\n\tenum N { X = 6 }\nfunc mk() -> C:\n\tprint(\"mk\")\n\treturn C.new()\nfunc f() -> void: print(mk().K, mk().V, mk().N.X)" unlike FoldedQualifier

clause "4.1.1.1d" "5ee32bd15547"
| "字典字面量" : fact LiteralOrder
| "全部求完后" : fact LiteralOrder RepeatedKeys
| "（若靠后的表达式" : fact LiteralOrder
| "插入时" : principle "A3.6" "§4.4.4 在插入时冻结，前面求得的仍是 §4.2.1 的共享值。字面量和逐项写入在这一步相同。" unlike KeysOut

clause "4.1.1.2" "a75a374473df"
| "**短路与早返**" : names

clause "4.1.1.2a" "1b4b00db04b9"
| "`a and b`" : fact EvalBranch
| "`a or b`" : fact EvalBranch
| "`a if c else b`" : fact EvalBranch

clause "4.1.1.2b" "cd21ba090f73"
| "后缀 `e?`" : principle "A3.6" "单目运算仍遵守操作数只求一次。"
| "遇到 `None`" : principle "A3.6" "按 §3.4.4 将空分支或转换后的错误分支交给所属函数的返回出口，与写出 return 同义。"
| "外围表达式" : principle "A3.6" "返回后没有继续执行该函数子表达式的路径。"

clause "4.1.1.3" "03bfca01f7ba"
| "**构建条件" : names

clause "4.1.1.3a" "e73ff23b18b6"
| "**编辑器与调试构建**" : fact DebugSteps
| "仅当 `cond`" : worded "通过也求消息。把消息留给失败分支可避免一次成功的检查因生成诊断而改变状态。" "func msg() -> String:\n\tprint(1)\n\treturn \"bad\"\nfunc f() -> void: assert(true, msg())" unlike DebugSteps
| "并触发 `ProgramError`" : principle "A7.2" "已启用的断言失败是可定位的运行期违约，不能用返回类型的默认值继续调用链。" unlike DebugSteps DebugNoMessage
| "`breakpoint` 在" : principle "A1.2" "沿用调试器的暂停与继续协议。6b1d992 modules/gdscript/gdscript_vm.cpp:3902-3910 只在活动时请求可恢复的中断，接入时未实跑。"
| "未接入调试器" : fact DebugSteps

clause "4.1.1.3b" "b6ded7431d7d"
| "**发布构建**" : principle "A1.2" "6b1d992 modules/gdscript/gdscript_compiler.cpp:2182-2213 只在 DEBUG_ENABLED 生成两条语句和断言的两个表达式。发布构建未实跑。"
| "**除这两项外" : principle "A7.2" "违约拦截和内存安全不分构建。6b1d992 modules/gdscript/gdscript_vm.cpp:1078-1102,1421-1432 的调试限定检查不能照搬，发布构建未实跑。"

clause "4.1.2.1" "bc9d6eea2d9a"
| "**先验后提交**" : principle "A7.1" "目标与输入都是这一次操作的前提，整批满足才可动手。" unlike SortVisible
| "输入或前提" : principle "A7.1" "包括最后一项失败。不能先把前面合格的键值并入。" unlike MergeBadKey MergeBadValue
| "求值或回调交权后" : principle "A6.3" "如 SealBeforeWrite、ReadOnlyAfterFormat、ResizeIndex，先前可写或在界内都不能证明提交时仍然如此。"
| "位置与写权" : worded "两项都失败时先报只读，如 GDScript。这里先确定写的是哪个位置，再核验能否写它（d6e5baa5）。" "var a := [0]\na.make_read_only()\na[9] = 1" unlike PlaceFirst
| "求值过程中" : principle "A7.1" "SideEffect 中下标函数追加元素是另一次已经提交的操作。"

clause "4.1.2.2" "6d77ac8ecae0"
| "**重入底线**" : principle "A6.2" "增减到阈值即可进入脚本、扩展或绑定回调（6b1d992 core/object/ref_counted.cpp:74-108），析构、访问器和高阶调用也都交权。"
| "每次交出" : principle "A7.2" "回调能当场重入，未发布完的内部状态也不能破坏下一次操作的前提。"
| "控制权返回后" : principle "A6.3" "别名可以换缓冲区、缩短容器或释放对象，旧观察只管到交权前。" unlike FilterChanged

clause "4.1.2.3" "1396e4bf7caf"
| "**批量采集**" : principle "A7.1" "本次操作要用整段，就须先定范围和顺序，不能一边改目标一边取余项。"
| "收齐一次浅层内容" : principle "A3.6" "§4.2.1 同样适用于每个输入，取出一次不深复制所指实体。采集规定读什么，所收序列由谁持有、何时放手见 §4.3.1.1b 的空缺。"
| "再开始该操作" : principle "A6.3" "起始段是后续步骤共用的证据，例如二分的各次比较必须针对同一序列（§4.5.1）。逐轮查找不要求起始段。" unlike BinaryReplaced TableLoop
| "源与目标" : principle "A7.1" "采集结束才开始追加，目标中新加的项不在原段内。BatchWrites 的自追加也只多出一份。"
| "收齐后原容器" : fact CallvItems
| "嵌套共享值" : fact CallvItems
| "按轮读取" : names

clause "4.1.2.3a" "2147f0cdbb32"
| "若采集本身" : worded "一旦察觉采集期间有修改即中止。这里每项只要求读到时成立，与 §4.5.3 的非原子观察一致。" "func take(xs: Array[Resource]) -> void:\n\tvar dst: Array[Resource] = []\n\tdst.append_array(xs)\n\tprint(dst)\n# 首项的宿主增持回调替换了第二项。"
| "键值必须" : principle "A6.1" "拿到一项的键和另一项的值不足以证明有这个条目。"
| "**必需项" : principle "A7.2" "所需输入已不存在，不能把少取当成完整交付。"
| "也不得反复重试" : principle "A7.2" "必需输入一旦缺失便要受控失败。交权后反复从头取可永久重复同一修改，不能保证失败时交还。"
| "没有此类干扰" : principle "A7.2" "原段仍在时应完整交付。"

clause "4.1.2.3b" "6bd62077bb47"
| "采集只确定输入" : principle "A3.1" "记下原始表示不等于已经向脚本交付了一个有类型的值。"
| "短路查找" : principle "A6.3" "只对会用作 T 的项要求证据，判短路后不使用余项（§4.5.3）。"
| "批量写入" : principle "A7.1" "写入要用到整批，每项都是提交的前提。" unlike MergeBadValue
| "跨界交付" : principle "A5.3" "接手的是共享存储本身，不能用早先收齐的一份内容担保其现状。"

clause "4.1.2.4" "9d79f0b5f7de"
| "**提交期间的重入**" : worded "推迟释放全部换出值到整批替换结束，让析构只见完整结果。此处只要求每次交权时状态合法。" "var xs := [Item.new(\"a\"), Item.new(\"b\")]\nxs.clear()\n# a 的析构经别名观察 xs.size()。"
| "若外方另行修改" : worded "检测到同一目标被改就停止本批并报错，保留已经完成的写入" "var a := [Item.new(\"x\"), Item.new(\"y\")]\nvar b: Array[Item] = []\na.assign(b)\n# x 的析构经别名往 a 追加一项。"
| "交还后若" : principle "A6.3" "若下一步依赖的证据已失效就不能继续，按该步失败协议清理（A7.2）。"
| "没有干扰" : principle "A7.2" "前提成立须交付完整结果。"
| "`sort_custom` 比较回调或 `resize`" : principle "A6.3" "回调期间外方可调用 make_read_only()，交权前的可写证据在提交前必须复核（A7.2）。" unlike SortSealed
| "仍可写时" : worded "提交时一律用排好的起始快照或拼接好的新段整体覆盖目标数组（或一旦回调改动目标数组即报 ProgramError）" "var a: Array[int] = [3, 1, 2]\na.sort_custom(func(x: int, y: int) -> bool:\n\tif a.size() == 3: a.append(0)\n\treturn x < y)\nprint(a)" unlike SortReplace
| "但须保证内存安全" : principle "A7.2" "未指定结果顺序不豁免内存安全与容器元素的静态类型契约（A3.2）。"

clause "4.1.2.4a" "556ff281ebe8"
| "**析构回调回读同一槽**" : worded "对这三类成员和静态槽也一律保证读到新值。宿主可能仍指着拆解中的存储，不能把该指针的内容定为答案（6b1d992 core/variant/array.cpp:56-83、core/variant/dictionary.cpp:302-317、core/variant/variant.cpp:1145-1165,2686-2694）。4.8 单跑用两项替换一项的 Array，析构中 size() 得 0，随后得 2。core/templates/cowdata.h:257-274 明说析构中访问没有定义（A1.3），不拿该数值作保证。" "class_name Holder\nstatic var a: Array = []\nclass Watch:\n\tfunc _notification(n: int) -> void:\n\t\tif n == NOTIFICATION_PREDELETE: print(Holder.a.size())\nfunc f() -> void:\n\ta = [Watch.new()]\n\ta = [2, 3]"
| "回读仍须" : principle "A7.2" "只豁免这次读值的确定性，不能豁免安全，更不能传播悬空引用。"
| "不得通过回读" : principle "A6.3" "没有有效持有便无从证明引用在使用时有效，不能从正在拆解的存储再取引用。"

clause "4.1.3.1" "0e41963ed7a9"
| "**错误边界**" : names

clause "4.1.3.1a" "30cf65c23dc6"
| "`ProgramError` 在" : principle "A6.1" "§5.3.2 要在多条路径上传回同一次失败、选最早的原错误，栈位置相同也可能是两次失败，不能以接收次序替代发生次序。"
| "记录源码坐标" : principle "A7.2" "错误必须能定位到源码。"
| "（出错的那一步" : worded "只记整条语句。按失败的操作定位可分清一条链的几次读与写，写和读同样指向对应一环（37c2abf3）。" "func f(xs: Array[Array[int]]) -> void: xs[0][1] = 3"
| "运算符是它自己" : worded "二元运算与复合赋值都只标运算符。复合赋值同时有读、算、写，给运算标整句可与左侧读写失败区分。" "func f(xs: Array[int], z: int) -> void: xs[0] /= z"
| "所需条件" : worded "只记违约类别和位置，省略预期与实际状态" "func f(xs: Array[int], i: int) -> int: return xs[i]"
| "（不重新调用" : principle "A6.2" "诊断本身不能靠再次交权取得出错时的旧事实，getter 可改值或再次出错。EntryGetter 中诊断未调用其他 getter 或显示方法。"
| "及调用栈" : worded "只标失败行，省略调用路径。ErrorRelease 在日志回调里还能指出失败的函数，便于区分同一操作的不同调用者。" "func g(z: int) -> int: return 1 / z\nfunc f() -> int: return g(0)"
| "编译错误与运行期" : worded "只写最内层类名，运行时再加原生基类名。同名内部类会难以区分。" "# res://a.pet 与 res://b.pet 都声明 class Item\nfunc f(xs: Array[A.Item]) -> void: xs.append(B.Item.new())" unlike StepType
| "例外只有一种" : worded "同文件也写完整路径。诊断位置已有文件名，内部名称沿用文件中的写法（56d2d110）。" "class Outer:\n\tclass Inner: pass\nfunc f(x: Outer.Inner) -> Node: return x" unlike CompileType
| "如果写法的第一个名字" : worded "只在同一条诊断里同时出现两个同名类型时才写全名（56d2d110）" "# 工程另有全局类 Order\nclass Order: pass\nfunc f(x: Order) -> int: return x"

clause "4.1.3.1b" "692b8a5e7c32"
| "**报告与重入**" : principle "A7.2" "日志回调可立即重入，必须与其他交权点一样先恢复一致。"
| "若已确定" : principle "A3.6" "§5.3.2 第一阶段对整批撤票，报告也会交权。否则日志或析构发信号可使已决定停止的子任务继续执行（33c54815）。" unlike ReportReenter
| "错误在释放之前报告" : fact ErrorRelease ErrorArrayDrop
| "再按 §4.3.1" : principle "A3.6" "§8.2.2 ⑤ 报告后才答复，释放从答复之后开始。§8.2.1 按入口区分，普通 call 先逆序清理再退回调用方，其 end 不带 hand（§8.2.3 第 5 点）。沿链退到最终出口，才按 §5.3.2 先收子任务、再放入口帧。撤票不等于释放睡眠帧。"
| "由宿主触发" : worded "指向宿主进入脚本的入口；触发核验时可能没有用户调用点，改指被检查的声明（09fc8491）。" "extends Node\n@export var target: Node\n# 场景首次入树仍未提供 target。"
| "每个独立错误" : worded "各条等待路径都重新报告，日志可能把同一个根因算多次" "async func f(t: Task[int]) -> void: print(await t)\n# 两个 f 同时等待同一个失败任务。"
| "进入报告回调前" : principle "A6.2" "回调可能重入同一传播路径，若仍标成待报，不能保证只报一次。"
| "沿不同调用或等待路径" : principle "A6.1" "两条等待链只共有原始错误与来源，另一条链独有的经过位置不能当成本链的证据（§5.3.4）。"

clause "4.1.3.1c" "9f171fbba497"
| "**禁止当作数据捕获**" : worded "由调用点自动接收返回类型的默认值。这里把违约留在失败通道，避免默认结果冒充一次成功的调用。" "func f(z: int) -> int: return 1 / z\nfunc g() -> void: print(f(0) + 1)" unlike DispatchError
| "（`None`" : principle "A3.1" "缺值、业务失败、取消和宿主状态码各有独立来源，任何一个都不能证明发生了脚本违约。"

clause "4.1.3.1d" "9a8b3247184b"
| "**传播范围**" : worded "只停止出错的函数，给调用方默认值。直接调用与有签名的间接调用统一沿链退出，以免拿默认值继续运行。" "func bad(z: int) -> int: return 1 / z\nfunc f() -> void: print([0, 1].map(bad))" unlike CallErrors DispatchError CallbackErrors
| "直到遇到**当前异步任务边界**" : principle "A3.6" "§5.3.1 收养之后，连同步前缀和默认式也由新任务承担，失败进该任务的终局。"
| "或**当前宿主独立同步入口" : principle "A5.1" "回到宿主必须按该次入口答复，不能越过宿主替另一个入口作答。"
| "单个信号订阅者" : fact CallbackErrors SignalFailures
| "经按名动态调用" : principle "A5.1" "名字或裸句柄委托宿主分派，重新进入脚本才开始新的入口，涵盖默认式、正文和清理。"
| "被调脚本入口已接手后" : principle "A3.6" "§6.3.2 的失败答复适用于接手后的每一段，按名读写也一样。RawSet 的 setter 中止，外层仍继续。"
| "通用方法协议" : worded "给宿主结果类型的默认值。用 NIL 避免把违约伪装成有效整数，CALL_OK 表示分派已完成。" "class C:\n\t@reflect func g(z: int) -> int: return 1 / z\nfunc f() -> void: print(C.new().call(\"g\", 0))" unlike CallErrors
| "不按未找到回退" : principle "A6.1" "已经接手不能再答不存在，回退还可能重复已有副作用。"
| "唯有 `obj.call`" : principle "A7.2" "分派失败时没有成功的调用结果，必须在调用点截住。DispatchFailure 中两种 call 都中止。"
| "（裸 `c.callv`" : principle "A6.1" "6b1d992 core/variant/callable.cpp:72-85 只返回结果，无法从 NIL 推出分派失败。DispatchFailure 和 CallvCheck 失配后均只收到空值。"
| "首次类静态初始化" : principle "A3.6" "§5.2 的初始化所有者独立收尾，触发处必须取得它的成功或原始失败，不能当成普通反射方法的 NIL 答复。"

clause "4.1.3.2" "9ff206548f89"
| "**1024 层活动调用深度上限**" : names

clause "4.1.3.2a" "27dbfc7dcf0d"
| "同一线程" : worded "取虚拟机的 2048 层。这里固定取调试栈默认记录容量 1024，独立于调试器和项目设置。6b1d992 modules/gdscript/gdscript.cpp:2915、modules/gdscript/gdscript.h:469-490 仅向已接调试器报告该处溢出。modules/gdscript/gdscript_function.h:461、modules/gdscript/gdscript_vm.cpp:474-494 另限 2048。官方调试构建无调试器单跑，进入第 1025 和 2048 层，再调用才打印 Stack overflow，无返回标注的调用给 null，调用方继续。发布构建未跑。" "@reflect func f(n: int) -> int: return 0 if n == 0 else f(n - 1)\n# 宿主调用 f(1024)。"
| "（经宿主回调" : fact DepthReenter
| "协程挂起" : fact DepthSteps
| "同步调用、成员初值" : principle "A7.2" "一旦规定上限，就必须在进入之前截住。首次异步启动尚未收养，按 §5.3.1 此刻只有调用方能接收失败。"
| "严禁等待" : principle "A7.2" "不能用原生栈耗尽代替受控失败。"
| "**已挂起协程" : principle "A3.6" "§5.3.4 的唤醒是在原任务内恢复。其入口已存在，超深只能交回该任务，与收养前的失败分开。"
| "不打断触发" : principle "A3.6" "与其他任务自己的失败一样，唤醒方不是它的同步调用方。"

clause "4.1.3.2b" "8c06ccf8d6fe"
| "**计层粒度**" : names

clause "4.1.3.2b1" "fa796d899dbe"
| "真正进入用户函数体" : fact DepthSteps DepthInit DepthReenter
| "`_static_init`" : fact DepthStatic
| "异步函数首次启动" : fact DepthSteps

clause "4.1.3.2b2" "05ce8415842c"
| "独立求值一个成员初始化式" : worded "把整组初值算在构造者的一层里。独立的初值也能递归建对象，单独计层才覆盖没有显式 _init 的递归（DepthInit 也观察到一层）。" "class C:\n\tvar next: C = C.new()\nfunc f() -> void: C.new()"
| "该表达式求完" : principle "A3.6" "只计活动深度。下一字段开始时，前一字段的独立求值已经退出。"
| "它没有自己的调用点" : principle "A3.6" "与显式调用超深同样标出试图进入这一层的操作；宿主直接触发而无表达式时按第 1 点取声明。"

clause "4.1.3.2b3" "ac60558199b7"
| "**不计额外层数" : fact DepthSteps
| "`bind` 参数" : fact DepthSteps
| "**内建值方法" : principle "A3.6" "转发与 bind 一样，没有增加用户函数体，改取方法值不能凭空多一层。"
| "睡眠帧取消" : principle "A3.6" "停止路径不恢复正文。清理、调度与编译器拆块都没有进入另一个用户函数，若再回调用户函数则按上条另计。"

end Basis
