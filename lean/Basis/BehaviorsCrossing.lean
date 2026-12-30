import Basis.EngineCrossing
import Basis.EngineEvaluation

namespace Basis.Godot

behavior NumbersAtEntry "把 Variant 交给有类型的形参或局部变量时，小数转整数去掉小数部分，true 转成 1 或 1.0，1 转成 true，按名调用也会转换。"
  shown by TypedNumbers NumericLocals NamedNumbers
  open "只试了脚本方法、call 和 callv。大整数转浮点只试了 2^53 + 1。"
  upstream "数和 bool 互转的改动见 BuiltinAssign。"

behavior TextAtEntry "字符串 “3” 传给 int 形参或赋给 int 局部变量，在调试版都报错。"
  shown by TextArgument TextLocal
  open "6b1d992 modules/gdscript/gdscript_vm.cpp:552-564,1421-1435，形参两版都验，发布版局部赋值跳过 can_convert_strict，直接调构造器。未跑发布版。"

behavior NumbersByName "用 set 写脚本整数属性时，1.5 和 true 都存成 1，字符串 “x” 存成 0，整数 5 写入浮点属性得到 5.0。"
  shown by SetNumbers
  open "只试了没有 setter 的属性。6b1d992 modules/gdscript/gdscript.cpp:1553-1577 先试构造目标类型。"

behavior NumbersBySignal "按名发信号给 int 形参时，1.5 和 true 都送到 1，字符串 “x” 报错，接收函数没有收到这一项。"
  shown by SignalNumbers
  open "只试了一个同步连接。"

behavior EnumAtEntry "枚举局部变量、按名写入的枚举属性和枚举数组形参都接收了没有声明的编号 27。"
  shown by EnumSlots
  open "数组只试了 Array[int] 经 Callable.call 传入，两项枚举只声明 0 和 1。"

behavior IntegerAtLimit "形参、局部变量和经裸数组写入整数槽都把负零转成 0，能保住 -2^63 和 2^63 之前紧邻的浮点数，越界、无穷和 NAN 在这次运行中都得到最小整数。"
  shown by IntegerLimits
  open "只跑了官方 Linux x86_64 调试版。6b1d992 core/variant/variant.h:341-351、variant.cpp:1505-1507 直接做 C++ 转换，越界和非有限结果不可依赖。"

behavior PackedAtLimit "从普通数组构造紧凑数组时，字节会回绕，越过整数上下界的浮点数可能都变成最小整数，单精度会舍入 16777217，也会把过大的数变成无穷，单、双精度都保留了负零和 NAN。"
  shown by PackedLimits
  open "只试了字节、32 和 64 位有符号整数、32 和 64 位浮点。-2147483649.0 直接转 32 位所得结果不能当作先转 64 位再截窄。越界转换没有可依赖的结果。"

behavior WriteThroughBare "经裸数组写入带类型的数组时，整数能存成浮点数，true 能存成数，小数能截成整数，往整数数组追加或按下标写字符串会打印错误、跳过写入再继续执行。"
  shown by BareNumbers BareTextWrite
  open "只试了 append 和下标赋值。6b1d992 core/variant/container_type_validate.cpp:33-49 的种类转换在发布版也做。"

behavior ConvertMany "从裸容器追加、合并或整批赋值时，1.5 和 true 都能存成整数 1，经裸字典写入也能把键和值的小数部分一起去掉。"
  shown by BareBatches
  open "数组试了 append_array 和 assign，字典试了 merge、merged 和 assign，未试合并时覆盖旧键。"

behavior ArrayAtEntry "没有类型标签的数组即使只装了整数，也传不进 Array[int] 形参。外层声明只要求 Array 时，里面装着整数数组也能进。"
  shown by UntaggedArgument InnerArgument
  open "内层只试了 Dictionary[Node, Array]，形参检查见 6b1d992 modules/gdscript/gdscript_function.cpp:56-77。"

behavior ObjectAtEntry "null 和空对象传给 Node 形参都与 null 相等，前者的种类仍为 NIL，后者仍为 OBJECT。Array[Node] 中的 null 也能传进去。"
  shown by NullArgumentKinds MissingNode
  open "空对象取自没有贴图的 Sprite2D。没有试外部扩展。"

behavior RoundTrip "原生值经 Variant 形参原样返回时保留种类，is_same 也认得原来的对象、函数、信号和容器。"
  shown by NativeRoundTrip
  open "只试了脚本方法和信号、一个 PackedScene、若干标量和三种容器。"

behavior CallableTag "函数和信号的数组标签只写 Callable 和 Signal，经裸数组能放进收字符串的匿名函数。"
  shown by SignatureTags
  open "只问了两种标签和一次函数写入，没有试调用。"

behavior ReadOnlyEntry "只读的带类型数组和字典交给同类型形参后仍是只读的。"
  shown by ReadOnlyPass
  open "只试了两个空容器。"

behavior CurrentInstance "通过 Object 卸下脚本，对象和弱引用都还有效，数组里读出的对象已不属于原类，挂回同一脚本后又属于它，旧变量也能传给该类形参。"
  shown by BindingProbe NewBindingArgument
  open "只试了 RefCounted 的一个脚本类，没有在换绑期间调用旧方法。"

behavior HeldInput "弹出的末项作实参时，函数体读到另一数组的长度为 1，随后末项的删除通知把该数组清空。"
  shown by HeldThroughCall
  open "只试了 pop_back 交出最后一个强引用的直接调用，不能据此推断所有临时引用的释放点。"

behavior DeadInVariant "已释放的对象经元数据、Variant 属性、信号的形参和等待结果传递，is_same 仍能认出原对象，is_instance_valid 得假，和 null 比较却相等。"
  shown by DeadVariantPaths
  open "只试了两个已释放的 Node 和一次同步发射。is_same 对象比较见 6b1d992 core/variant/variant.cpp:3392-3400。"

behavior DeadInside "数组和字典里已有对象被释放，整个容器仍能交给带类型的形参，取出的元素、键和值都已失效。"
  shown by DeadInParameter DeadTableEntry
  open "只试了 Node 和单项容器，字典用 keys 和 values 取出。"

behavior DeadTypedLookup "调试版中按已释放的 Node 键查、取、删都报错，表仍有两项，keys 仍给两项，浅复制和深复制却都丢了死键。"
  shown by TypedDeadKeys
  open "6b1d992 core/variant/container_type_validate.cpp:54-78、dictionary.cpp:96-139,421-437,625-655。发布版跳过 ObjectDB，直接拿指针查类，不能依赖调试版的拒绝。未跑发布版。"

behavior TwoEmptyKeys "键标作 Node 的字典能同时存 null 和空对象，遍历能读出两项，改写或删除 null 不动空对象。"
  shown by EraseNull DoubleEmptyWalk
  open "两种插入次序都试了，空对象来自未设置的贴图。"

behavior KeyThroughHost "经 keys 取到数组、字典或紧凑数组键再修改，表内的键也会变，旧内容找不到原项。"
  shown by MutableKeys VariantEdit
  open "只试了含一个整数的 Array[int]、Dictionary 和 PackedInt32Array，Variant 键试了 Array[int]。"

behavior SignalAcrossScripts "同一对象卸下再挂回同一脚本，前后取出的同名信号相等，在带 Signal 标签的字典里也覆盖同一项。"
  shown by SignalKeyAgain
  open "只试了同一脚本的同名信号。6b1d992 core/variant/callable.cpp:502-504、variant.cpp:3000-3004 按对象编号和名字比较与哈希。"

behavior HeldKey "字典保活用作键的 RefCounted 对象，清空字典后，剩下的弱引用取不到它。"
  shown by RefKeyHeld
  open "只试了一个没有脚本的对象，没有引用环。"

behavior RootSize "数组、字典及十种紧凑数组作为空键插入后，从 keys 取回再扩成一项，表内键的大小也都变成了 1。"
  shown by EditedRoot
  open "普通数组只试了 Array[int]，字典只插入一项。6b1d992 core/variant/dictionary.cpp:401-418、variant.cpp:2786-2823 按 Variant 赋值，容器根仍共享。"

behavior EqualArraysAsKeys "另造的同内容整数数组和紧凑整数数组都能查回原键。"
  shown by EqualBeforeEdit
  open "只试了未改写的单项 Array[int] 和 PackedInt32Array。"

behavior WeakAfterDeletion "对已经释放的节点调用 is_instance_valid 得假，取弱引用再读取得到 null。"
  shown by WeakAfterFree
  open "只试了 Node。6b1d992 core/variant/variant_utility.cpp:816-833 在建弱引用时先取有效对象。"

behavior DeadMember "调试版对已释放的节点读写 name、调用方法或取方法值都会报错。"
  shown by ReadAfterFree WriteAfterFree MethodAfterFree GoneMethod
  open "6b1d992 modules/gdscript/gdscript_vm.cpp:1186-1208,1238-1253,2039-2051，发布版不检查按名读写的 valid，写入无效，读取会拿到错误字符串（core/variant/variant_setget.cpp:251-258,281-288），原生方法调用直接取指针。未跑发布版。"

behavior PackedToTyped "把紧凑数组传给 Array[int] 形参时，整数数组被复制，字符串数组转换失败会报错，函数体仍收到空数组。"
  shown by PackedArgumentCopy PackedArgumentLoss
  open "只试了两项的 PackedInt32Array 和一项的 PackedStringArray。6b1d992 modules/gdscript/gdscript_vm.cpp:571-574、core/variant/array.cpp:900-905,250-264 先建定型数组，再尝试赋值。"

behavior ScriptMethodCarrier "把脚本实例的方法值赋给 Callable 后，is_custom() 得假，仍可调用原方法。"
  shown by MethodCarrier
  open "只试了未绑定实参的同步实例方法。"

behavior AssignCollision "向整数键的字典 assign 时，源键 1.5 被截成 1，后一项的值覆盖前一项，整张表只留一项。"
  shown by AssignFractionKey
  open "只试了 1 在 1.5 之前的裸源表。6b1d992 core/variant/dictionary.cpp:491-505,574-578 先转换键，再依次插入。"

behavior BareDictionaryLookup "经裸字典访问整数键时，1.5 和 true 都能命中 1，1.9 能读到它，erase(1.2) 会删掉它，has 传字符串则打印错误并返回假。"
  shown by TaggedLookup
  open "只试了 has、下标、get 和 erase。6b1d992 core/variant/dictionary.cpp:96-100,177-181,228-232,261-267 在查表前按实际标签转换键。"

behavior BareArrayLookup "经裸数组访问整数数组时，has 和 find 能用小数找到截断后的整数，erase 也会删掉它。"
  shown by ArrayLookup
  open "只试了单项 Array[int] 和正小数。"

behavior EmptyKeyCopies "同时有 null 和空对象键的字典经浅复制、深复制、merge、assign 和 merged 后仍有两项，各自的值不变。"
  shown by TwoEmptyCopies
  open "只试了 Texture2D 键，先插 null。merge 和 assign 写进空表，merged 开启覆盖并以同内容的表为目标。"

behavior PathAndRidKeys "相同的 NodePath 和 RID 能查回原项，绝对路径与相对路径分开，两个节点的画布项 RID 也分开。"
  shown by PathRidLookup
  open "试了 a/b 与 /a/b、空 RID 和两个 Node2D 的画布项。6b1d992 core/variant/variant.cpp:2980-2982,2989-2991,3384-3389、variant_op.cpp:511-512 按各自的哈希和相等运算查找。"

behavior WholeToEnum "JSON 中的 3 读成浮点数后，传给枚举形参得到整数 3。"
  shown by WholeEnumArgument
  open "只试了声明了编号 3 的脚本枚举，表外编号见 EnumAtEntry。"

behavior ScriptToVariant "脚本对象释放后或卸下脚本后都能装进 Variant，种类仍是 OBJECT，前者已失效，后者仍存活。"
  shown by DeadScriptCarrier
  open "只试了 Node 派生的脚本类和局部赋值，没有把失效对象传给会解引用的引擎方法。"

end Basis.Godot
