import Basis.Engine
import Basis.EngineTypes
import Basis.EngineConvert
import Basis.EngineAble
import Basis.EngineInfer
import Basis.EngineOps
import Basis.EngineMatch
import Basis.EngineConstruct

/-
Godot 的一般规律。脚本只问了一两个例子，条文却把它当作对所有情形都成立的规律来用。这一步写在这里，由人来看：
它是不是 Godot 的规律，上游会不会改它。`open` 是脚本没有覆盖到的情形。`upstream` 是上游的态度，查于 2026-12-23，
出处是 4.8-stable 的文档、手册、测试和公开的议题。godot#N 是引擎的议题或 PR，proposals#N 是 godot-proposals 的提案。
`python tools/claims.py --behaviors` 把它们和靠它们的条文列成一张表。
-/

namespace Basis.Godot

/-! ## 赋值与转换 -/

behavior BuiltinAssign "引擎自带的 37 种类型之间，有 48 对能直接赋值并自动转换，如 `int` 赋给 `float`。其余的编译时报错。"
  shown by Takes IntToArray
  open "逐对只问了给写明类型的局部变量赋值，没有逐对问传参、返回值和写进带类型的数组。"
  upstream "有争议。5.0 拟去掉其中 25 对：`Array` 与 `Packed` 数组互转、`int` 到 `Color`、`bool` 与数互转。4.x 只加警告。proposals#15544、godot#112695"

behavior AssignLoses "自动转换装不下原值时会改掉它，程序照常执行。例如小数赋给 `int` 时去掉小数部分，太大的整数赋给 `float` 时变成最接近的那个数，两个一样近时取偶数。"
  shown by Loses RoundsToEven
  open "每一对类型只试了一两个值。取偶数只在 `int` 到 `float` 上试过。小数赋给 `int` 默认有警告，其余损失没有，脚本没有看警告。"
  upstream "劝阻。小数去掉小数部分写在文档里，默认有警告。没有要改的提案。"

behavior AssignKeeps "下面这些自动转换不丢东西，两个不同的值，转换后仍然不同：`bool` 到 `int` 和 `float`，`String` 与 `StringName` 互转，`Basis` 和 `Transform2D` 到 `Transform3D`，`Transform3D` 到 `Projection`。"
  shown by BoolKept Kept BoolToNumber TransformWiden TransformBits TextOfCodes
  open "`bool` 全试过。其余是抽样：每种变换先试十万个，再逐位比过两万个，其中含有 NAN。文本是由 `a`、`/`、`:`、`.` 组成的 1,365 段，和六段带有不成字符的编码的。"
  upstream "`bool` 到数有争议，有 PR 要去掉，没有里程碑。其余只是实现如此，文档没有说不丢东西。godot#40336、godot#112695"

behavior PathToText "`NodePath` 能直接赋给 `String`，得到它的文字。从字节读回来的路径可以有一段名字本身就是 `a/b`，它与分成 `a`、`b` 两段的不相等，转成文字却相同，也转不回来。节点自己不会叫这样的名字：`/` 和 `:` 会被换成 `_`。"
  shown by PathOfBytes TextToText NodeNames
  open "除了读字节，引擎还有没有别的途径给出这样的路径，没有查。"
  upstream "手册写着可以与 `String` 互相赋值，没有提这种情形。动向未查。"

behavior PackedCopies "普通数组和 `PackedInt32Array` 这类数组互相赋值，得到的是一个新数组，改它不影响原来的。"
  shown by Copies
  open "每种数组只试了一个元素的情形。"
  upstream "在改。4.9 起默认警告，已合并。5.0 拟禁止自动互转，写明的 `Array(p)` 保留。godot#89853、proposals#15544"

behavior NullToObject "`null` 可以赋给对象类型的变量和 `Variant`，不能赋给 `int`。"
  shown by NullToObject NullToTyped
  open "只问了 `Node`、`Variant` 和 `int`，没有问脚本类。"
  upstream "写明。5.0 有提案改成对象默认不可为空。proposals#11054"

behavior EnumIsInt "枚举值就是整数。它能直接赋给 `int` 和 `float`，整数也能赋给枚举变量或用 `as` 转成枚举，不检查有没有这一项。没有写数值的项比上一项大一。"
  shown by EnumNumbers EnumToNumber NumberToEnum NumberAsEnum
  open "枚举赋给其他类型（如 `bool`、`String`）没有问。引擎自带的枚举没有问，只试了脚本里的。"
  upstream "写明。整数不写 `as` 就赋给枚举默认有警告。4.x 不会改。godot#94728"

/-! ## Variant -/

behavior VariantHolds "引擎自带的 37 种类型都能放进 `Variant`，放进去后种类不变，数组还是原来那个数组。"
  shown by IntoVariant VariantKeepsKind PackedInVariant
  open "每种只试了默认值。对象、枚举和带类型的数组没有逐一问。同一个数组这一点只试了 `PackedInt32Array`。"
  upstream "写明。没有要改的提案。"

behavior VariantOut "`Variant` 赋给这 37 种类型的变量，编译都通过，运行时才看里面的值：能转换就转换，不能就报错。"
  shown by OutOfVariant OutOfVariantLooks
  open "运行时只试了返回 `int` 的函数。那里报错后函数给出 `0`，调用它的函数继续执行。"
  upstream "有争议。5.0 拟要求先写出转型。4.x 不变。proposals#15821"

behavior VariantDot "对 `Variant` 写 `v.x`，运行时才按名字去找，对象、字典和 `Vector2` 都可以。找不到就报错并中止这个函数。"
  shown by VariantMember VariantNoMember
  open "只试了读取。给 `v.x` 赋值和调用 `v.f()` 没有问。"
  upstream "写明。5.0 拟对写明是 `Variant` 的值禁止这样写，没写类型的仍可以。proposals#15821"

/-! ## 数与没有返回值 -/

behavior IntWraps "`int` 最大的数加一，得到最小的数，不报错。"
  shown by IntWraps
  open "没有试减、乘、取负和移位。"
  upstream "写明，适用于所有超出范围的情形。没有要改的提案。"

behavior FloatIs64 "`float` 能准确表示每一个到 2 的 53 次方为止的整数，再大就开始有缺口，这是 64 位浮点数的精度。"
  shown by FloatIs64
  open "只看了两个边界上的加法，没有看除法、极小的数和舍入方向。"
  upstream "写明是 64 位。没有要改的提案。"

behavior VoidIsNothing "`void` 只能写成返回类型。直接调用没有返回值的函数，不能把它赋给变量、当参数、放进数组，也不能从要给出值的函数里 `return` 出去。"
  shown by VoidNoParam VoidNoVariable VoidNoElement NothingToVariable NothingToReturn NothingToValue NothingToArgument NothingToItem NothingAlone
  open "没有问三元表达式和字典里的值。"
  upstream "写明，有测试。没有要改的提案。"

behavior ReturnNothing "写明 `-> void` 的函数和 lambda，以及重写 `-> void` 方法而没写返回类型的方法，里面可以 `return g()`，只要 `g` 也没有返回值。`return await g()` 不行。"
  shown by NothingFromNothing NothingFromInherited NothingFromLambda NothingFromAwait
  open "引擎自带的函数没有放进脚本。"
  upstream "有测试，维护者要保留它。`await` 的一半未查。godot#115579"

behavior AwaitGives "`await` 没有参数的信号，或 `await` 没有返回值的函数，都给出 `null`。`await` 有两个参数的信号，给出一个可以改写的数组。"
  shown by AwaitNothing AwaitMany
  open "有一个参数的信号没有问。"
  upstream "未查。"

/-! ## 写出来的转换 -/

behavior IntOf "`int(x)` 对小数去掉小数部分，对字符串挑出其中的数字，读不出数字时给 `0`，不报错。对 `Variant` 按里面实际的值来转，没有这种转换时运行中报错。"
  shown by IntOf IntOfVariant IntOfNull IntOfVector
  open "字符串只试了四个。`Variant` 只试了装着小数、数字文本、`null` 和 `Vector2` 的。"
  upstream "写明。没有要改这几点的提案。"

behavior IntOfNone "`int(x)` 对 NAN、无穷和 `1e30` 这样太大的数给出什么，C++ 没有规定。在 64 位 Windows 上给出最小的整数，不报错。"
  shown by IntOfNone
  open "只在一台 64 位 Windows 上问过。有人报告 32 位 Android 上得到别的数。"
  upstream "4.8 的文档写明结果没有定义。成员对要不要改意见不一，没有 PR。godot#121812、godot#101417"

behavior WrittenConversion "写出来的转换 `T(x)`，`x` 本来就能赋给 `T`，或者 `T` 有一个收这种值的构造函数时，能编译。`x` 是 `Variant` 时，按里面实际的值来转。"
  shown by Constructs OfVariant CallableOfVariant PackedOfPacked VariantNotCalled
  open "只问了引擎自带的 37 种类型、一个参数的写法。编译通过的不一定能运行：不同的 `Packed` 数组之间互转、装着 `5` 的 `Callable(v)` 都在运行时报错。没有 `Variant(x)` 这种写法。"
  upstream "未查。"

behavior ArrayOf "`Array(x)` 对 `PackedStringArray` 这类数组给出一个新数组，对普通数组给出原来那个，不复制。`x` 是 `Variant` 时按里面实际的值来定。反过来 `PackedStringArray(xs)` 也给出新数组，各项的次序不变。"
  shown by ArrayOfPacked PackedOfArray ArrayOfArray ArrayOfVariant ArrayOfVariantPacked
  open "`Packed` 数组只试了字符串和 32 位整数两种。"
  upstream "写明。没有要改写明的构造的提案。"

behavior PackedOfAny "用普通数组构造 `PackedInt32Array` 时，每一项都改成整数，改不了的变成 `0`，不报错。"
  shown by PackedOfAny
  open "只试了 32 位整数。字符串数组会把别的值写成文字，没有放进脚本。"
  upstream "自动转换时的这种结果有争议，写明的构造没有查。proposals#15544"

behavior NameNotCalled "类名和枚举名不能像 `int(x)` 那样当函数用来转换，编译报错。"
  shown by ClassNotCalled EnumNotCalled
  open "只问了 `Node` 和脚本里的一个枚举，没有问脚本类。"
  upstream "只是实现如此。没有人提议允许。godot#74873"

/-! ## 类和对象 -/

behavior ClassUp "子类的对象可以直接当父类用，还是同一个对象。没有写 `extends` 的类继承 `RefCounted`。两个类成员一样而没有继承关系，不能互相代替。"
  shown by BelowBase DefaultBase NotBySameMembers UpKeepsObject SceneIsResource
  open "同一个对象这一点只试了赋给局部变量。"
  upstream "写明。没有要改的提案。"

behavior FreedPassed "已释放的对象从一个写明类型的局部变量赋给另一个，或由函数返回，都不报错，还是原来那个对象。当参数传给写明类型的函数，或写进写明类型的成员变量，运行中报错并中止这个函数。"
  shown by UpDoesNotLook UpLooksAtArgument UpLooksAtField
  open "从没写类型的变量赋过来也会报错，经 `Callable` 传参也报错，这两种没有放进脚本。"
  upstream "在改。有 PR 放宽传参时的检查，4.x，还没有合并。godot#87296"

behavior WeakRef "`weakref(x)` 能取回对象，但不会让它继续活着。对象没了以后取到 `null`。它声明的返回类型是 `Variant`，所以 `var w := weakref(x)` 默认报错，要写明 `var w: WeakRef`。"
  shown by WeakRefs WeakInferred WeakOfNode
  open "只试了一个 `RefCounted` 和一个 `Node`。"
  upstream "写明。有 PR 只给它加类型参数。godot#109268"

behavior SceneMakesNode "`PackedScene` 的 `instantiate()` 声明给出 `Node`，可以直接当 `Control` 用，不能当 `RefCounted`。场景是空的时，报错并给出 `null`。"
  shown by SceneRoot SceneNotOther SceneMakesNode SceneEmpty
  open "场景的根与写明的类型不符时会怎样，没有问。"
  upstream "写明。有几个让类型更具体的提案，没有里程碑。proposals#6694"

behavior ScriptOnDerived "脚本可以挂在比它所继承的类更具体的节点上。例如继承 `Control` 的脚本挂在 `Button` 上，这时两种 `is` 都为真。两边都有 `text` 时，不管变量写的是哪个类型，`.text` 读到的都是脚本里的那个。"
  shown by ScriptOnDerivedIs MemberOfScript
  open "只试了 `Button`，没有试给 `.text` 赋值和同名的方法。"
  upstream "没有写进文档，成员意见相反。5.0 有三条路线，其中两条使它不可能，都没有定。proposals#14652、proposals#15448"

behavior ScriptChanged "给对象换上别的脚本，或去掉脚本以后，`is` 按它现在的脚本来判断，写明类型的旧变量也一样。"
  shown by BoundAgain SureUntilUnscripted
  open "只试了 `RefCounted`。换过脚本后再读写旧变量的成员，没有问。"
  upstream "`is` 的结果未查。有提案要弃用 `set_script()`。proposals#15451"

behavior FreedObject "对已释放的对象用 `is`、`as`、`is_instance_of(x, 脚本)` 或调用它的静态函数，运行中报错并中止这个函数。`is_instance_of(x, TYPE_OBJECT)` 仍为真，`is_instance_valid(x)` 为假。"
  shown by IsOnFreed SureOfFreed AsOfFreed KindOfFreed InstanceOfScriptFreed StaticOfFreed
  open "读写它的变量、调用普通方法、用 `==` 比较没有问。"
  upstream "在改。有 PR 让 `is` 得 `false`，`as` 仍报错，4.x，还没有合并。godot#87296"

/-! ## `is` 与 `as` -/

behavior IsLooksNow "`is` 看对象实际的类，或 `Variant` 里那个值实际的种类，不做转换，所以装着 `1` 的 `Variant` 不是 `float`。`null` 不是任何类。`is not` 恰好相反。"
  shown by IsSure IsNot IsNullFalse IsByClass IsByKind
  open "这几个脚本没有问脚本类。"
  upstream "写明，有测试。"

behavior InstanceOf "`is_instance_of(x, T)` 的 `T` 可以是类、脚本或 `TYPE_INT` 这样的常量，不能是 `int` 这个名字。`is` 在编译时就拒绝的类，它给出 `false`。"
  shown by IsInstanceOf InstanceOfName InstanceOfNever InstanceOfScript
  open "`T` 是装着别的东西的变量时会怎样，没有问。"
  upstream "未查。"

behavior IsNever "编译时就看得出不可能的 `is` 和 `as` 报错，如 `Node2D` 是不是 `Control`，`int` 是不是 `String`。它只看写明的类，所以把继承 `Control` 的脚本当作不可能是 `Button`，而运行时它可以是。"
  shown by IsNeverValue IsNeverNumber IsNeverClass AsNeverClass ScriptOnDerived AsOnDerived
  open "两边都是脚本类的没有问。带类型的数组不在此列，见 AsLeavesArray。"
  upstream "在改。两位维护者各有 PR 去掉 `is` 的这个错误，4.x，还没有合并。`as` 的保留，但会放过挂着脚本的情形。godot#125966、godot#83559"

behavior AsConverts "`as` 对数和数组会做转换：`1.9 as int` 得 `1`，`PackedInt32Array` 转成 `Array` 得到新数组，对 `Variant` 里的数也一样。对象的类不符时给 `null`，`Variant` 里装的根本不是对象时报错。"
  shown by AsConverts AsCopies AsInVariant IsByClass AsOnOther
  open "只试了 `int`、`float` 和一种 `Packed` 数组。文字 `as int` 没有问。"
  upstream "写明。5.0 拟让 `as` 不再转换，不符时报错而不是给 `null`。4.x 只加警告。proposals#15711"

behavior AsLeavesArray "`xs as Array[float]` 不看元素类型：带着别的元素类型的数组、装着字符串的普通数组，都原样给回。写明类型的字典也一样。"
  shown by AsLeavesLabel
  open "把结果赋给写明类型的变量时会报错，没有放进脚本。"
  upstream "在改。有 PR 让不符时报错，4.x，还没有合并。godot#124662"

/-! ## 带类型的数组和字典 -/

behavior TypedFixed "带类型的数组和字典，元素类型不同就不能互相赋值，哪怕一种元素是另一种的子类。"
  shown by ArrayFixed ArrayFixedDown DictFixed DictionaryChecked
  open "只问了 `Node` 与 `Node2D`、`int` 与 `float`、`int` 与 `String`。"
  upstream "写明。没有要放宽的提案。"

behavior TypedToBare "带类型的数组赋给普通 `Array` 或 `Array[Variant]` 时，还是同一个数组，改一处两处都变，它也还记着自己的元素类型。字典赋给普通 `Dictionary` 也还是同一个。"
  shown by ArrayToBare ArrayShared LabelStays AnyIsBare AnyIsBareDict
  open "字典没有试改动后两处是否都变。"
  upstream "写明是唯一的例外。5.0 拟取消，4.x 可能先加警告。proposals#15546"

behavior DictionaryLetIn "值写成 `Variant` 的字典，经 `Variant` 传给要求 `Dictionary[String, int]` 的参数时不报错，函数里会读到不是整数的值。"
  shown by DictionaryLetIn
  open "键写成 `Variant` 的没有问。直接传而不经 `Variant` 的没有问。"
  upstream "未查。"

behavior TypedIs "`v is Array[int]` 只看数组自己记着的元素类型，要完全一样才为真。没有记类型的数组，里面全是整数也不算。任何数组都算 `Array[Variant]`。里面有 `null` 或已释放的对象不影响结果。"
  shown by LabelNeeded LabelShows LabelExact LabelVariant LabelHoldsNull
  open "字典没有问，元素是脚本类的没有问。`Array[Variant]` 只试了记着 `int` 的数组。"
  upstream "有测试。`Array[Variant]` 那一句以后还成不成立，提案没有说。proposals#15546"

behavior TypedHolds "数组记着的元素类型只有一层，写不出 `Array[Array[int]]`，`Array[Array]` 里可以同时放整数数组和字符串数组。元素是枚举时记的是 `int`，所以能写进不是枚举项的数。"
  shown by LabelOneLevel LabelNested LabelOfEnum
  open "字典没有问。"
  upstream "在改。有草稿 PR 加嵌套类型，4.x。其余有测试。godot#107556"

behavior TypedRefuses "记着元素类型的数组和字典放不进类型不对的值。没有记类型的数组可以同时放整数和 `null`。用 `append()` 写入时打印错误，数组不变，函数继续执行。用下标写入时报错并中止这个函数。"
  shown by NullAmongInts NullInDictionary NullInBare
  open "只试了把 `null` 写进 `int` 的位置。`append()` 只试了数组，下标只试了字典。"
  upstream "写明。`append()` 不中止有讨论。godot#86851"

behavior ArrayOrder "两个数组用 `<` 比较时，从头逐项比，第一处不同的项决定结果。前面都相同时，短的小。"
  shown by ArrayOrder
  open "只试了整数的数组。元素种类不同，如 `[1] < [\"a\"]`，没有问。"
  upstream "写明。"

behavior NameKeys "`{a = 1}` 这种写法的键是 `StringName`，放进 `Dictionary[String, int]` 时变成 `String`。`{\"a\": 1}` 的键是 `String`。键类型写 `NodePath` 时，前一种写法放不进去，运行时报错，后一种可以。`var d := {a = 1}` 推断出的是不带类型的 `Dictionary`。"
  shown by NameKeyInferred NameKeyText NameKeyName NameKeyBare NameKeyVariant NameKeyOfVariants TextKeyBare TextKeyByName NameKeyPath TextKeyPath NameKeyArgument
  open "传参只试了一种键类型，返回值没有试。"
  upstream "手册没有说这种键是 `StringName`。动向未查。"

/-! ## 不写类型时 -/

behavior InferNothing "Godot 不从各项推断元素类型：`var a := [1, 2]` 得到不带类型的数组，后面还能放进字符串，字典也一样。两边类型不同的 `1 if c else 2.0` 和 `null` 不能写在 `:=` 后面。没写类型的变量可以先后放不同类型的值。"
  shown by InferredBare InferredMixed InferredNull InferredEmpty UntoldVariable
  open "只试了 `int`、`float` 和字符串。"
  upstream "未查。"

behavior UntoldTypes "参数写 `x := 1` 时，类型按默认值定为 `int`。重写时没写类型的参数收任何值，没写的返回类型沿用父类的，`2.5` 会变成 `2`。别处没写返回类型的函数，结果没有类型，不能写在 `:=` 后面。"
  shown by DefaultType UntoldParameter InheritedResult UntoldResult
  open "只试了 `int` 和字符串。"
  upstream "返回类型沿用父类的，是 4.7 起的改动。其余未查。godot#115763"

behavior ReturnPaths "写了返回类型的函数，每一条走得到的路都要给出值，否则编译报错，`while true:` 后面没有 `return` 也算。没写返回类型的函数可以有的地方给出值，有的地方不给。"
  shown by MixedReturns MissingReturn EndlessLoop
  open "`match` 和 `if` 的其他写法没有问。"
  upstream "未查。"

behavior RestParameter "`...xs` 的类型只能是普通 `Array`，里面可以是任何值。"
  shown by RestIsArray RestTyped RestOfItems
  open "没有问不写类型的 `...xs`。"
  upstream "未查。"

/-! ## 直接写出来的数组 -/

behavior LiteralToPlace "直接写出来的数组放进写明类型的变量、参数或 `Packed` 数组时，每一项各自转成那种类型：`Array[int]` 里的 `1.5` 变成 `1`，编译时就看得出不行的报错。`as Array[int]`、`+= [2]` 和 `x: float = 1 if c else 2.0` 的两边也这样转。"
  shown by ItemsToPlace ArmsToPlace ItemsRounded ItemsRefused ItemsWithin CastLiteral AddedInPlace
  open "字典只在键上问过，见 NameKeys。"
  upstream "数组写进 `Packed` 数组这一种，5.0 以后留不留还没有定。proposals#15544"

behavior LiteralAtRun "数组里的一项要到运行时才知道不合适时，打印错误，那个位置放 `0`，函数继续执行。项是已释放的对象时也打印错误，数组仍有这一项。"
  shown by ItemsLooked ItemsFreed
  open "已释放的对象那一项里放的是什么，没有问。"
  upstream "未查。"

behavior LiteralInOperators "直接写出来的数组用在 `==` 和 `+` 旁边时，不跟着另一边的类型走：`Array[float]` 的 `[1.0] == [1]` 为假，`[1.0] + [2]` 得到不带类型的 `[1.0, 2]`。"
  shown by ComparedLiteral AddedLiteral
  open "只试了 `int` 与 `float`。"
  upstream "未查。"

behavior FindsByKind "`1 in [1.0]` 为假，`1` 放进 `Array[float]` 里找却为真。`\"a\"` 与 `&\"a\"` 算相同。"
  shown by HasByValue
  open "`has()` 只试了带类型的数组，`find()`、`count()` 没有问。"
  upstream "未查。"

behavior LoopItems "`for x: float in [1, 2.0]` 把每一项转成 `x` 的类型，`1.5` 给 `int` 时变成 `1`，类不符的编译报错。不写类型时，每一项原来是什么就是什么。"
  shown by LoopItems LoopItemsRefused LoopItemsPlain
  open "只试了直接写出来的数组。"
  upstream "未查。"

/-! ## 运算 -/

behavior Arithmetic "两个整数相除向零取整，余数与被除数同号，`2 ** 3` 是整数。有一边是小数，结果就是小数。枚举在每种运算里都当整数用，两个不同枚举的项数值相同就算相等。除以零在运行中报错并中止。"
  shown by IntArithmetic EnumCounts DividedByZero
  open "没有试余数除以零，和最小的整数除以 `-1`。"
  upstream "整数除法与余数写明。枚举部分见 EnumIsInt。动向未查。"

behavior VectorArithmetic "`Vector2i` 除以整数或取余时，每个分量各自向零取整。除数只留低 32 位：除以 4294967298 等于除以 2。`Vector2i` 乘小数得到 `Vector2`。"
  shown by VectorByInt VectorByBig VectorArithmetic
  open "矩阵和其他向量没有问。"
  upstream "未查。"

behavior BitOperators "位运算只收整数和枚举，右移时符号跟着走。移动的位数超出 0 到 63 时不报错，只取它的低 6 位：移 64 位等于没有移。"
  shown by Bits BitsOfFloat ShiftBeyond
  open "只在 64 位 Windows 上问过，超出范围的移位在 C++ 里没有定义。常量写负的位数编译报错，没有放进脚本。"
  upstream "未查。"

behavior TruthOfAnything "条件里什么都能写：`0`、空数组、空字符串、`null` 和已释放的对象算假，`5` 算真。"
  shown by TruthOfAnything TruthOfFreed
  open "没有问空字典和 `Vector2()`。"
  upstream "未查。"

behavior VariantOperators "`Variant` 可以直接参与运算、比较和下标，运行时才看里面的值，合不上就报错并中止。"
  shown by VariantInOperators VariantNotFit
  open "只试了加、小于和下标。"
  upstream "未查。"

behavior EqualValues "整数与小数比较时，整数先转成小数，所以 9007199254740993 与 9007199254740992.0 相等。`bool` 不能与数比较。`String` 与 `StringName` 同文相等。NAN 不等于自己，装着它的数组也不等于自己。`Variant` 里的数也这样比，所以 JSON 读出的 `2.0` 等于 `2`。`Variant` 里的数与字符串、`bool` 与数、`Vector2` 与 `Vector2i` 比较时报错并中止。"
  shown by NumbersEqual BoolNoNumber TextsEqual NotANumber VariantsEqual VariantsRounded JsonNumbers VariantsApart VariantBool VariantVectors
  open "别的两种不同的值没有逐一问。"
  upstream "未查。"

behavior EqualReferences "两个对象是同一个才相等，写明的类型不相干也能比。都已释放的两个对象相等，也都等于 `null`，但不等于还活着的对象。`Callable` 要同一个对象的同一个方法才相等。"
  shown by ObjectsEqual ClassesApart FreedEqual FreedBesideAlive FunctionsEqual
  open "两段一样的 lambda 不相等，没有放进脚本。"
  upstream "未查。"

behavior EqualNull "什么类型都能与 `null` 比较，从不为空的 `int` 也可以，结果是假。"
  shown by NullEqual
  open "只试了 `int` 和 `Node`。"
  upstream "未查。"

behavior EqualContainers "两个数组逐项比较，项的种类不同就不相等，所以 `[1]` 不等于 `[1.0]`，字典的键和值也这样比。都带类型时，类型不同就不相等。字典不看各项的次序。"
  shown by ArraysEqual KindsWithin DictionariesEqual
  open "带类型的字典没有问。"
  upstream "未查。"

behavior OrderOperators "数、两个 `String`、两个 `StringName`、`bool` 和向量能用 `<` 比大小。`String` 与 `StringName` 之间、`bool` 与数之间、字典和对象不能，编译报错。"
  shown by TextsInOrder TextsMixedOrder BoolNoOrder BoolsInOrder VectorsInOrder DictionariesNoOrder ObjectsNoOrder
  open "其他引擎类型没有逐一问。"
  upstream "未查。"

behavior ItemsLookedFor "`in`、`has()`、`find()`、`rfind()`、`count()`、`erase()` 和 `find_key()` 在不带类型的容器里按种类找，`1` 找不到 `1.0`，直接写出来的数组也一样。容器带类型时，要找的值先变成项的类型，所以 `Array[float]` 里能用 `1` 找到 `1.0`，`Array[int]` 里用 `1.5` 也能找到 `1`。"
  shown by ItemsByKind ItemsByType ItemsCut
  open "`erase()` 只试了不带类型的数组。带类型的字典只试了 `find_key()`。"
  upstream "未查。"

behavior InOperator "`x in 字典` 按键的种类找，`1` 找不到 `1.0`，字符串能找到同文的 `StringName`。`x in 字符串` 找子串，`x` 只能是文本。`x in 对象` 看有没有这个名字的属性，方法不算。对象已释放时打印错误并给出假，函数继续执行。"
  shown by InDictionary InText NumberInText InObject InFreed
  open "带类型的字典没有问。"
  upstream "未查。"

behavior TextOperators "两段文本相加得到 `String`。`%` 右边是普通数组时逐项填入，是 `PackedInt32Array` 时只算一项。项数对不上时打印错误，给出没有填过的原文，函数继续执行。"
  shown by Concat Formats FormatShort FormatLong
  open "`%d` 收到字符串时会怎样，没有放进脚本。"
  upstream "未查。"

/-! ## `match` -/

behavior MatchValues "`match` 的值要种类相同才算对上：`1.0` 对不上 `1`，字符串对得上同文的 `StringName`，`Variant` 写成的样子也按种类比，NAN 对不上 NAN，已释放的对象对不上 `null`。写变量名时，用它当时的值来比。没有分支对上就什么也不做。"
  shown by MatchNone MatchKinds MatchFloatByInt MatchVariantPattern MatchVariable MatchNoNumber MatchFreed
  open "`Vector2` 和对象没有问。"
  upstream "未查。"

behavior MatchBinds "`var x` 收下任何值，包括 `null`，`when` 里可以用它。一个分支用逗号写几种样子时，不能带 `var x`。名字不能与外面的变量相同。"
  shown by MatchNull MatchGuard MatchBindOr MatchShadow
  open "没有问同一个分支里写两次 `var x`。"
  upstream "未查。"

behavior MatchContainers "`[1, 2]` 要项数相同，末尾写 `..` 就只看前面几项，里面还能再写一层。带类型的数组一样，`PackedInt32Array` 对不上。`{\"a\": 1}` 要键的个数相同，末尾写 `..` 就只看写出的键，只写键就只问有没有。同一个键写两次算两个，只有一项的字典就对不上，末尾写了 `..` 也一样。"
  shown by MatchArray MatchTyped MatchPacked MatchWithin MatchDictionary MatchKeyTwice
  open "只试了整数的项和字符串的键。"
  upstream "未查。"

behavior MatchNotCounted "Godot 不数分支够不够：`true` 和 `false` 都写了，或枚举的每一项都写了，它仍认为可能一个也对不上。少写一项也不提醒。只有 `_` 或 `var x` 算全部收下，`[..]` 不算。写在 `_` 后面的分支不报错，永远轮不到。"
  shown by MatchTruthValues MatchEnumCases MatchMissing MatchElse MatchOpenAll MatchAfterAll
  open "后面的分支有没有警告，没有看。"
  upstream "未查。"

/-! ## 重写 -/

behavior OverrideTypes "重写方法时，写明的固定参数类型只能相同或更宽，返回类型只能相同或更窄。父类比子类宽，`Variant` 最宽，`int` 比枚举宽，`Array` 比 `Array[int]` 宽。要改动值才能转换的不算，如 `int` 与 `float`。`Variant`、枚举和数组的值传进去时不变。"
  shown by OverResultDown OverResultUp OverParamUp OverParamDown OverResultWiden OverParamWiden OverPairs OverVoidByValue OverValueByVoid
    OverParamVariant OverResultVariant OverEnum OverArray OverAsync OverAsyncSame
  open "45 种类型两两问过能否编译，都不是协程。协程只问了 `int` 与 `float`、`Node2D` 与 `Node`。"
  upstream "写明，有测试。`Array` 比 `Array[int]` 宽这一点会随 5.0 的提案变。proposals#15546"

behavior OverrideLooks "重写时有几处编译不拦，调用时才看值：`int` 参数收窄成枚举，`Array` 收窄成 `Array[int]`，没写类型的参数收窄成 `int`，父方法写 `...args` 而子方法在那个位置写了 `int` 参数。值不合适时报错并中止，只有收窄成枚举的不报错。"
  shown by OverPairs OverEnumNarrow OverArrayNarrow OverUntypedNarrow OverRestNarrow
  open "后两种只试了 `int`。返回类型的一侧没有问。"
  upstream "没有文档。数组的一种会随 5.0 的提案变，其余没有查到要改的。proposals#15546"

behavior OverrideAsync "子类的方法用了 `await`，父类的没有，也能重写。经父类类型调用时没写 `await`，运行中报错并中止。引擎的回调 `_ready()` 里也能用 `await`。"
  shown by OverOneAsync OverHookAwaits
  open "父类用 `await`、子类不用的方向没有放进脚本。"
  upstream "有提案把是否协程算进签名。proposals#15822"

behavior OverrideCounts "重写的方法要能收下原方法能收的每一种参数个数，可以在末尾多加能省略的参数。省略的参数用实际运行的那个方法写的默认值。"
  shown by OverMoreOptional OverMoreRequired OverLessOptional OverMoreRest OverOwnDefault
  open "两边默认值不同的情形只试了一个参数。"
  upstream "写明，有测试。用哪边的默认值没有文档。"

behavior OverrideOnlyMethods "子类不能重新声明父类的变量和信号。重写引擎类里不是回调的方法，如 `get_name()`，默认报错。这个错误可以关掉，关掉以后直接调用运行的仍是引擎的，只有 `call(\"get_name\")` 运行脚本的。"
  shown by OverField OverSignal OverNative OverNativeAnyway
  open "只试了 `get_name()`。"
  upstream "手册强烈反对关掉它，master 注明 5.x 改成不能关掉的错误。godot#124869"

behavior DeclaredAgain "子类重新声明父类的名字时，只允许方法对方法、静态函数对静态函数。变量、常量、信号、枚举都不行。例外是内部类：两层都有同名的内部类时，各看见自己的。引擎的类也一样：`_process()` 这类由引擎调用的方法可以重写，`name`、`ready`、常量不能重新声明。引擎的其他方法重写时按警告拒绝，如 `get_name()`，工程可以关掉这个警告。但是种类不同时可以同名，如 `func ready()`、`var get_name`。"
  shown by DeclaredAgain ClassAgain StaticByInstance OverByStatic OverEngine OverEngineTaken
  open "内部类与父类的变量、方法同名也能编译，没有放进脚本。"
  upstream "枚举和变量对函数有测试。有提案允许改父类的变量，没有里程碑。proposals#338"

behavior OverrideHooks "重写 `_process()` 这类引擎回调时，参数个数、参数类型和返回类型都要合引擎的要求，参数可以放宽成 `Variant`。`_get_property_list()` 写成返回普通 `Array` 仍能编译，引擎调用时才报错。"
  shown by OverHookMore OverHookNarrow OverHookResult OverHook OverHookLoose
  open "只问了 `_process()`、`_input()`、`_get_configuration_warnings()` 和 `_get_property_list()`。"
  upstream "有测试。旧的返回类型注明以后可能去掉。"

/-! ## 属性的 `set` 与 `get` 函数 -/

behavior NamedSetter "`set = s` 的函数 `s` 恰好收一个参数，写入的值照传参那样转换：`int` 属性可以配收 `float` 的。编译时把类的方向弄反了：`Node` 属性可以配收 `Node2D` 的，写入别的节点时报错。`Node2D` 属性不能配收 `Node` 的。"
  shown by OverSetter SetterConverts SetterNarrow SetterWide SetterMore
  open "类只试了 `Node` 与 `Node2D`。"
  upstream "没有文档。源码里两个类型的位置是反的，没有查到议题。"

behavior NamedGetter "`get = g` 的函数给出的值原样就是属性的值：`float` 属性配返回 `int` 的，读到的是整数。`Node2D` 属性不能配返回 `Node` 的。`g` 可以带 `...args`。"
  shown by GetterConverts GetterNarrow GetterRest
  open "只试了这两对类型。"
  upstream "未查。"

/-! ## 静态函数、`super` 与 `_init` -/

behavior StaticVarShared "静态变量整个继承链只有一份，用子类名去读写也是父类的那一个。"
  shown by StaticVarShared
  open "只试了一层继承。"
  upstream "写明，手册有同样的例子。"

behavior StaticAgain "子类可以重新声明父类的静态函数，对参数和返回类型的要求与重写相同。写类名调用时用那个类的。静态函数里直接写名字，用写它的那个类的。通过对象调用、在普通方法和成员变量的初值里直接写名字，用对象实际的类的。"
  shown by StaticByClass StaticByObject StaticInMembers StaticFitsResult StaticFitsParams StaticVariant
  open "参数和返回类型的要求只问了三个例子，没有像普通方法那样两两问。"
  upstream "有争议。一位成员要静态函数里的名字跟着子类走，另一位要经对象调用的按写明的类。没有 PR。经对象调用默认有警告。godot#72973、godot#77895"

behavior StaticAsValue "从对象取出的静态函数，运行的是对象实际的类的，也跟着这个对象：对象没了，它就不再有效。"
  shown by StaticAsValue StaticValueOfFreed
  open "从类名取出的没有问。"
  upstream "未查。"

behavior StaticInClosure "在 lambda 里直接写静态函数的名字时，lambda 用到了对象的别的东西，就按对象实际的类，否则按写它的类。"
  shown by StaticInClosure
  open "只试了用到一个变量的情形。"
  upstream "只是实现如此，没有任何地方提到。静态函数里的名字若改了走法，它会跟着变。godot#72973"

behavior SuperBySource "`super.m()` 从写它的那个类的上一层开始找，不管对象实际是哪个类。在 lambda、静态函数、成员变量的初值、参数的默认值和 `get` 里也一样。静态函数和静态变量的初值里只能找到静态函数。被它调用的方法再调用别的方法时，仍按对象实际的类。"
  shown by SuperBySource SuperStaysVirtual SuperInLambda SuperInStatic SuperInMembers SuperInDefaults SuperInStaticMember SuperToStatic SuperNoInstance
  open "继承最多试了三层。"
  upstream "写明，有测试。没有要改的提案。"

behavior SuperOnlyCalls "`super` 只能用来调用，不能取成 `Callable`，也不能读父类的变量。不带名字的 `super()` 不能写在 lambda 和成员变量的初值里，可以写在参数的默认值里。上一层没有写函数体时，编译报错，如 `super._ready()`。"
  shown by SuperNoValue SuperNoField SuperShortInLambda SuperShortInMember SuperHook SuperAbstract
  open "引擎回调只问了 `_ready()`。"
  upstream "在改。有 PR 让 `super()` 能调到引擎用 C++ 写的回调，4.x，还没有合并。取成 `Callable` 有提案，没有里程碑。godot#123141、proposals#15274"

behavior InitAgain "普通方法里能写 `super._init(…)`，它再次运行上一层的 `_init()`，上面的类都没有写 `_init` 时编译报错。直接写 `_init(…)` 运行的是对象实际的类的，参数个数对不上时运行中报错。"
  shown by SuperInit SuperInitNone OwnInit OwnInitArguments
  open "`self._init(…)` 和对别的对象写 `x._init(…)` 没有放进脚本。"
  upstream "只是实现如此。有 PR 要求构造函数里必须调用 `super()`，不涉及再次运行。godot#85481"

/-! ## 问答工具自己 -/

behavior ToolReads "工具写进脚本的字符串，Godot 读回来还是原来的字，引号、换行、反斜杠和中文都不变。只有编码为 0 的字符会变成另一个字符。`Engine.get_version_info()` 说出回答的是哪一版。"
  shown by Writes WritesNoZero Version
  open "只试了 13 段文字。"
  upstream "写明。"

end Basis.Godot
