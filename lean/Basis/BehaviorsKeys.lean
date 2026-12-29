import Basis.Behaviors
import Basis.EngineKeys

namespace Basis.Godot

behavior WholeEdges "4.8 官方 Linux x86_64 构建中，64 位整数在所试边界回绕，最小值除以 -1 得原值，余数为零。"
  shown by IntEdges IntWraps
  open "只试了上下界处加减一、最小值取反、乘二和除以 -1。6b1d992 core/variant/variant_op.cpp:218,243,256,353,398,456 和 variant_op.h:54,66,78,145,275,386 直接用 C++ 有符号运算。构建脚本未见 -fwrapv，不能据此保证其他构建的溢出或最小值除以 -1 的结果。"
  upstream "6b1d992 doc/classes/int.xml:7,15-16 明说超出 64 位有符号范围会回绕，举的是最大值加一。"

behavior WholePowers "整数幂先用浮点数算再转回整数，大结果可能失去低位，大指数可能失去奇偶性。"
  shown by IntPowers IntPowerZero
  open "只试了小幂、3 的 34 次幂和一个大负奇数次幂。零的负次幂这次得到最小整数，越界转整数无可依赖的结果（6b1d992 core/variant/variant_op.h:87-96）。"

behavior VectorDivision "整数向量除以整数或取余时先查零，再把除数截成 32 位，最小分量除以 -1 回绕。"
  shown by VectorByInt VectorByBig VectorDivZero VectorModZero VectorSmallest
  open "6b1d992 core/variant/variant_op.h:135-153,265-276、core/math/vector2i.h:203-204,216-217。Vector2i(1,2) 对 4294967296 的除法、取余单跑均 SIGABRT，不放进同一进程。"

behavior NumberStores "写进较窄的整数位置只留低位，写进单精度位置取最近值，正好居中时取偶数。"
  shown by NarrowInts NarrowFloats
  open "只试了字节、32 位整数和浮点数组、Rect2i、Vector4i 与标准精度的 Vector2。"

behavior FloatAnswers "浮点加法在 2 的 53 次方附近遇中点取偶，常量与运行时结果一致，浮点幂和数学函数给浮点结果。"
  shown by FloatMath FloatIs64
  open "只比较了一次常量加法，只试了开平方和零的正弦，未比较不同平台的舍入。"

behavior CompareOperands "关系运算从左到右各取一次操作数，整数和浮点数比较大小时会先舍入整数。"
  shown by CompareOnce NumberOrder
  open "顺序试了 >、<=、!=、>=，舍入试了负大整数和最大整数。"

behavior CompareNan "正负零相等且互不小于，NAN 与数比大小都得假，但两个各装一个 NAN 的数组用 <= 和 >= 都得真。"
  shown by Unordered
  open "数组只试了一项，未试紧凑数组。"

behavior ConvertKeys "带类型的字典先把实参转为键类型再查写，甚至能用 1.5 找到整数键 1。"
  shown by TypedKeys InTypedConverts
  open "写入、取值和删除只试了浮点键，整数键只试了 has。"

behavior EmptyKeys "空对象和 null 作键时是两项，键类型写 Object 也一样，作数组项或字典值时也不相等。"
  shown by NullKeys
  open "只试了 Sprite2D 未设置的贴图，未试外部改写。"

behavior FloatingKeys "正负零是一个键，不同符号或载荷的 NAN 也是一个键。"
  shown by NanKeys
  open "只另造了一个双精度 NAN 的位型。"

behavior KeysInside "普通数组作键时，即使键类型写 Array，也区分里面的字符串与同文的 StringName。作键的字典也区分值的文本种类。另造的 [NAN] 找不到原键，复制并只读也一样。"
  shown by NestedKeys RawCopyKey CompareTextKeys TypedTextKeys
  open "只试了无环的一项数组或字典。"

behavior ComponentKeys "带 NAN 的向量能当键查回，两个数组里的这种向量也能相等，紧凑浮点数组里的 NAN 作键时能匹配。"
  shown by KeyComponents NestedKeys
  open "还试了 Rect2、Plane 和 Transform2D 的自查，未穷举数学类型、位型和分量。"

behavior TextCodes "字符串按码点顺序比较，前缀在先，和同文的 StringName 共用一个键，不合并不同码点写成的重音字母。"
  shown by UnicodeOrder
  open "只试了一个组合重音和几个跨平面的字符，没有问两个 StringName 的地址顺序。"

behavior KeysOfObjects "对象、信号和方法按来源查键，bind 绑定同样多的参数时不区分参数值，Signal 和 Callable 不能用 <。"
  shown by HandleKeys SignalNoOrder FunctionNoOrder
  open "只试了同一个脚本类的两个实例和一个绑定实参。"

behavior KeysAfterFree "两个已释放对象即使比较相等，作键仍可能各自查回原值。"
  shown by ReleasedKeys
  open "没有构造相同哈希的对象，不能据此保证死键可区分（6b1d992 core/variant/variant.cpp:2983-2985,3384-3389）。"

behavior ContainerMarks "容器的类型标签和子数组是否共用不影响这些容器相等或互相查键。"
  shown by KeyLabels SharedChildren
  open "只试了整数数组、字符串到整数的字典和两项共用子数组。"

behavior NestedTables "字典相等时也可能因插入顺序不同而哈希不同，作键能占两项，交换这两项的值会影响外表判等。"
  shown by TableKeys
  open "只换了两个整数键的次序。"
  upstream "6b1d992 doc/classes/Dictionary.xml:378 写明插入顺序可影响哈希。"

behavior LoopAnswers "两个自指数组在自引用前有不同整数时判为不等，只有自引用时比较到递归上限会报错并算相等。用同文异种的首项和自引用作数组键，存查都报递归错误，查找返回假。"
  shown by CircleEqual CycleLeaves CycleTextKeys
  open "报错后的结果不能说明如何判环。不同长度的自指数组用 < 单跑 SIGSEGV（6b1d992 core/variant/array.cpp:162-177、core/variant/variant.cpp:896-904），未问互环字典。"

behavior CollisionAnswers "哈希相同的 false 和 null 在字典中仍各自取值。"
  shown by HashCollision
  open "只试了这一对碰撞。"

behavior ArrayKeyAliases "keys、find_key 和迭代给出作键的原数组，改它以后新旧内容都可能查不到。"
  shown by KeysOut KeyChanged
  open "只通过 keys 修改了一层。"

behavior KeptKey "覆盖保留首次存入的键、表示和顺位，查询删除不冻结实参。"
  shown by FirstKey KeyKindDeep
  open "覆盖试了同文异种、正负零，嵌套表示试了名字、负零和内表顺序。"

behavior OuterReadOnly "make_read_only 只保护外层，仍能改内层数组，对只读外层 append 打印错误并继续。"
  shown by ReadOnlyOutside ReadOnlyWrite
  open "未逐一试写方法，也没有试只读字典的写入。"

behavior PackedAliases "紧凑数组作键后仍能通过 keys 修改，只读数组或字典经浅复制、切片或 values 也可能交出原来的紧凑数组。"
  shown by PackedRoot ReadOnlyPackedCopies CopyPackedFields
  open "只试了 PackedInt32Array。只读是对外层设的，未用脚本常量。"

behavior HostPackedAlias "Expression 从只读数组或字典键中取出的紧凑数组仍与原件共享，修改它能使原键失查。"
  shown by PackedThroughHost PackedThroughKeys
  open "只试了 PackedInt32Array，分别经 x[0] 和 x.keys()[0] 读取（6b1d992 core/math/expression.cpp:1285-1302、core/variant/variant.cpp:1275-1280、core/variant/dictionary.cpp:401-418）。"

end Basis.Godot
