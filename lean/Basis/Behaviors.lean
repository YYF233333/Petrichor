import Basis.Engine
import Basis.EngineTypes
import Basis.EngineConvert
import Basis.EngineAble
import Basis.EngineInfer
import Basis.EngineConstruct

/-
Godot 的一般规律。脚本只问了一两个例子，条文却把它当作对所有情形都成立的规律来用。这一步写在这里，由人来看：
它是不是 Godot 的规律，上游会不会改它。`open` 是脚本没有覆盖到的情形。上游的态度查清后写在 `upstream` 后面。
`python tools/claims.py --behaviors` 把它们和靠它们的条文列成一张表。
-/

namespace Basis.Godot

/-! ## 赋值与转换 -/

behavior BuiltinAssign "引擎自带的 37 种类型之间，只有固定的一些对子能直接赋值并自动转换，如 `int` 赋给 `float`。其余的编译时报错。"
  shown by Takes NullToTyped IntToArray
  open "只问了给局部变量赋值，没有逐对问传参、返回值和写进带类型的数组。"

behavior AssignLoses "自动转换装不下原值时悄悄改掉它，不报错也不警告。例如小数赋给 `int` 时去掉小数部分，太大的整数赋给 `float` 时变成最接近的那个数，两个一样近时取偶数。"
  shown by Loses RoundsToEven
  open "每一对类型只试了一两个值。取偶数只在 `int` 到 `float` 上试过，没有在向量上试。"

behavior AssignKeeps "下面这些自动转换不丢东西，不同的值转换后仍然不同：`bool` 到 `int` 和 `float`，`String` 与 `StringName` 互转，`NodePath` 到 `String`，`Basis` 和 `Transform2D` 到 `Transform3D`，`Transform3D` 到 `Projection`。"
  shown by BoolKept Kept BoolToNumber TextToText TransformWiden
  open "`bool` 全试过。其余是抽样：每种变换十万个，文本是由 `a`、`/`、`:`、`.` 组成的 1,365 段。含 NAN 的变换与自己也不相等，抽样看不出它们。"

behavior PackedCopies "普通数组和 `PackedInt32Array` 这类数组互相赋值，得到的是一个新数组，改它不影响原来的。"
  shown by Copies
  open "每种数组只试了一个元素的情形。"

behavior NullToObject "`null` 可以赋给对象类型的变量和 `Variant`。"
  shown by NullToObject
  open "只问了 `Node` 和 `Variant`，没有问脚本类。"

behavior EnumIsInt "枚举值就是整数。它能直接赋给 `int` 和 `float`，任何整数也能赋给枚举变量或用 `as` 转成枚举，不检查有没有这一项。没有写数值的项比上一项大一。"
  shown by EnumNumbers EnumToNumber NumberToEnum NumberAsEnum
  open "枚举赋给其他类型（如 `bool`、`String`）没有问。引擎自带的枚举没有问，只试了脚本里的。"

/-! ## Variant -/

behavior VariantHolds "任何值都能放进 `Variant`，放进去后种类不变，数组还是原来那个数组。"
  shown by IntoVariant VariantKeepsKind PackedInVariant
  open "逐一问了引擎自带的 37 种类型，且都是默认值。对象、枚举和带类型的数组没有逐一问。同一个数组这一点只试了 `PackedInt32Array`。"

behavior VariantOut "`Variant` 赋给任何类型的变量，编译都通过。里面的值合不合适，运行时才知道。"
  shown by OutOfVariant
  open "只看了能否编译。值不合适时运行起来会怎样，没有问。"

behavior VariantDot "对 `Variant` 写 `v.x`，运行时才按名字去找，对象、字典和 `Vector2` 都可以。找不到就报错并中止这个函数。"
  shown by VariantMember VariantNoMember
  open "只试了读取。给 `v.x` 赋值和调用 `v.f()` 没有问。"

/-! ## 数与没有返回值 -/

behavior IntWraps "`int` 是 64 位有符号整数，算出来超范围时绕回另一头，不报错。"
  shown by IntWraps
  open "只试了最大的整数加一，没有试减、乘、取负和移位。"

behavior FloatIs64 "`float` 是 64 位浮点数。"
  shown by FloatIs64
  open "只看了一个加法的结果。"

behavior VoidIsNothing "`void` 只能写成返回类型。没有返回值的函数，调用它只能单独成一句，不能把它赋给变量、当参数、放进数组或再 `return` 出去。"
  shown by VoidNoParam VoidNoVariable VoidNoElement NothingToVariable NothingToReturn NothingToArgument NothingToItem NothingAlone
  open "没有问在同样没有返回值的函数里写 `return g()`，也没有问 `await`、三元表达式和字典里的值。"

/-! ## 写出来的转换 -/

behavior IntOf "`int(x)` 对小数去掉小数部分，对字符串挑出其中的数字，读不出数字时给 `0`，不报错。对 `Variant` 按里面实际的值来转，没有这种转换时运行中报错。"
  shown by IntOf IntOfVariant IntOfNull IntOfVector
  open "字符串只试了四个。`Variant` 只试了装着小数、数字文本、`null` 和 `Vector2` 的。"

behavior IntOfNone "`int(x)` 对 NAN、无穷和超出 64 位的数不报错，给出最小的整数。"
  shown by IntOfNone
  open "只在 64 位 Windows 上问过。这在 C++ 里没有定义，别的处理器可能给出别的数。"

behavior WrittenConversion "写出来的转换 `T(x)` 只有两种能编译：`x` 本来就能赋给 `T`，或者 `T` 有一个收这种值的构造函数。`x` 是 `Variant` 时都能编译。"
  shown by Constructs CallableOfVariant PackedOfPacked
  open "只问了引擎自带的 37 种类型、一个参数的写法。编译通过的不一定能运行：不同的 `Packed` 数组之间互转、装着 `5` 的 `Callable(v)` 都在运行时报错。"

behavior PackedOfAny "用普通数组构造 `PackedInt32Array` 这类数组时，每一项都改成那种类型，改不了的变成 `0`，不报错。"
  shown by PackedOfAny
  open "只试了 32 位整数。字符串数组会把别的值写成文本，没有放进脚本。"

behavior ArrayOf "`Array(x)` 对 `PackedStringArray` 这类数组给出一个新数组，对普通数组给出原来那个，不复制。`x` 是 `Variant` 时按里面实际的值来定。"
  shown by ArrayOfPacked ArrayOfArray ArrayOfVariant ArrayOfVariantPacked
  open "`Packed` 数组只试了字符串和 32 位整数两种。"

behavior NameNotCalled "类名和枚举名不能像 `int(x)` 那样当函数用来转换，编译报错。"
  shown by ClassNotCalled EnumNotCalled
  open "只问了 `Node` 和脚本里的一个枚举，没有问脚本类。"

/-! ## 类和对象 -/

behavior ClassUp "子类的对象可以直接当父类用，还是同一个对象，也不检查它是否已释放。没有写 `extends` 的类继承 `RefCounted`。两个类成员一样而没有继承关系，不能互相代替。"
  shown by BelowBase DefaultBase NotBySameMembers UpKeepsObject UpDoesNotLook SceneIsResource
  open "同一个对象和不检查这两点，各只试了一个类。"

behavior WeakRef "`weakref(x)` 能取回对象，但不会让它继续活着。对象没了以后取到 `null`。"
  shown by WeakRefs
  open "只试了 `RefCounted`，没有试用 `free()` 释放的节点。"

behavior SceneMakesNode "`PackedScene` 的 `instantiate()` 给出的是 `Node`，不能当作不是节点的类。"
  shown by SceneRoot SceneMakesNode
  open "被拒的那个脚本里同时写了 `Control` 和 `RefCounted`，没有分开问是哪一个被拒。"

behavior ScriptOnDerived "脚本可以挂在比它所继承的类更具体的节点上。例如继承 `Control` 的脚本挂在 `Button` 上，这时两种 `is` 都为真。"
  shown by ScriptOnDerivedIs
  open "只试了 `Button`。"

behavior FreedObject "对已释放的对象用 `is` 或调用它的函数，运行中报错并中止这个函数。它仍算是对象类型，`is_instance_valid()` 为假。"
  shown by IsOnFreed KindOfFreed StaticOfFreed
  open "只试了 `is`、`is_instance_of()` 和一个静态函数。读写它的变量、用 `==` 比较没有问。"

/-! ## `is` 与 `as` -/

behavior IsLooksNow "`is` 看对象实际的类，或 `Variant` 里那个值实际的种类，不做转换，所以装着 `1` 的 `Variant` 不是 `float`。`null` 不是任何类。"
  shown by IsSure IsNullFalse IsByClass IsByKind IsInstanceOf
  open "没有问脚本类。`is_instance_of()` 只试了用 `TYPE_…` 常量的写法。"

behavior IsNever "编译时就看得出不可能的 `is` 和 `as` 报错，如 `Node2D` 是不是 `Control`，`int` 是不是 `String`。"
  shown by IsNeverValue IsNeverNumber IsNeverClass AsNeverClass ScriptOnDerived
  open "它只看写明的类，所以把继承 `Control` 的脚本 `is Button` 也当作不可能，而运行时它可以为真。"

behavior AsConverts "`as` 对数和数组会做转换：`1.9 as int` 得 `1`，`PackedInt32Array` 转成 `Array` 得到新数组，对 `Variant` 里的值也一样。对象的类不符时给 `null`。"
  shown by AsConverts AsCopies AsInVariant IsByClass
  open "只试了 `int`、`float` 和一种 `Packed` 数组。转不了的情形，如文本 `as int`，没有问。"

/-! ## 带类型的数组和字典 -/

behavior TypedFixed "带类型的数组和字典，元素类型不同就不能互相赋值，哪怕一种元素是另一种的子类。"
  shown by ArrayFixed ArrayFixedDown DictFixed
  open "只问了 `Node` 与 `Node2D`、`int` 与 `float`。"

behavior TypedToBare "带类型的数组赋给普通 `Array` 时，还是同一个数组，改一处两处都变，它也还记着自己的元素类型。"
  shown by ArrayToBare ArrayShared LabelStays
  open "字典只问了能否编译，没有试改动后两处是否都变。"

behavior TypedIs "`v is Array[int]` 只看数组自己记着的元素类型，要完全一样才为真。没有记类型的数组，里面全是整数也不算。任何数组都算 `Array[Variant]`。"
  shown by LabelNeeded LabelShows LabelExact LabelVariant
  open "字典没有问，元素是脚本类的没有问。`Array[Variant]` 只试了记着 `int` 的数组。"

behavior TypedHolds "数组记着的元素类型只有一层，写不出 `Array[Array[int]]`。元素是枚举时记的是 `int`，所以能写进不是枚举项的数。元素是对象时可以放 `null`。"
  shown by LabelOneLevel LabelOfEnum LabelHoldsNull
  open "字典没有问。"

behavior TypedRefuses "记着元素类型的数组和字典放不进类型不对的值。用 `append()` 写入时打印错误，数组不变，函数继续执行。用下标写入时报错并中止这个函数。"
  shown by NullAmongInts NullInDictionary
  open "只试了把 `null` 写进 `int` 的位置。`append()` 只试了数组，下标只试了字典。"

behavior ArrayOrder "两个数组用 `<` 比较时，从头逐项比，第一处不同的项决定结果。前面都相同时，短的小。"
  shown by ArrayOrder
  open "只试了整数的数组。元素种类不同，如 `[1] < [\"a\"]`，没有问。"

behavior NameKeys "`{a = 1}` 这种写法的键是 `StringName`，放进 `Dictionary[String, int]` 时变成 `String`。`{\"a\": 1}` 的键是 `String`。键类型写 `NodePath` 时，前一种写法放不进去，运行时报错，后一种可以。`var d := {a = 1}` 推断出的是不带类型的 `Dictionary`。"
  shown by NameKeyInferred NameKeyText NameKeyName NameKeyBare NameKeyVariant NameKeyOfVariants TextKeyBare TextKeyByName NameKeyPath TextKeyPath NameKeyArgument
  open "传参只试了一种键类型，返回值没有试。"

/-! ## 重写 -/

behavior OverrideTypes "重写方法时，参数类型只能相同或更宽，返回类型只能相同或更窄。父类比子类宽，`Variant` 最宽，`int` 比枚举宽，`Array` 比 `Array[int]` 宽。要改动值才能转换的不算，如 `int` 与 `float`。值传进去时不变。属性的 `set` 函数也按这条。"
  shown by OverResultDown OverResultUp OverParamUp OverParamDown OverResultWiden OverParamWiden OverPairs OverVoidByValue OverValueByVoid
    OverParamVariant OverResultVariant OverEnum OverArray OverSetter
  open "45 种类型两两问过能否编译。运行起来值不变，只在 `Variant`、枚举和数组上试过。用 `await` 的方法没有问。"

behavior OverrideLooks "Godot 还允许把 `int` 参数收窄成枚举，把 `Array` 收窄成 `Array[int]`，编译时不提醒。"
  shown by OverPairs
  open "传进不合适的值时运行起来会怎样，没有问。"

behavior OverrideCounts "重写的方法要能收下原方法能收的每一种参数个数，可以在末尾多加能省略的参数。省略的参数用实际运行的那个方法写的默认值。"
  shown by OverMoreOptional OverMoreRequired OverLessOptional OverMoreRest OverOwnDefault
  open "两边默认值不同的情形只试了一个参数。"

behavior OverrideOnlyMethods "子类不能重新声明父类的变量和信号，也不能重写引擎类里不是回调的方法，如 `get_name()`。"
  shown by OverField OverSignal OverNative
  open "常量、枚举和内部类没有问。重写引擎普通方法是一条默认当作错误的警告，工程设置里可以关掉。"

behavior DeclaredAgain "子类重新声明父类的名字时，只允许方法对方法、静态函数对静态函数。变量、常量、信号、枚举都不行。例外是内部类：它可以用父类的任何名字，两层各看见自己的。"
  shown by DeclaredAgain ClassAgain
  open "内部类对别的成员只试了能否编译，两边都是内部类时才看了运行结果。"

behavior OverrideHooks "重写 `_process()` 这类引擎回调时，参数个数、参数类型和返回类型都要合引擎的要求，参数可以放宽成 `Variant`。"
  shown by OverHookMore OverHookNarrow OverHookResult OverHook
  open "只问了 `_process()`、`_input()` 和 `_get_configuration_warnings()`。"

/-! ## 静态函数、`super` 与 `_init` -/

behavior StaticVarShared "静态变量整个继承链只有一份，用子类名去读写也是父类的那一个。"
  shown by StaticVarShared
  open "只试了一层继承。"

behavior StaticAgain "子类可以重新声明父类的静态函数，对参数和返回类型的要求与重写相同。写类名调用时用那个类的，通过对象调用时用对象实际的类的，取成 `Callable` 也一样。静态和非静态的不能互相重写。"
  shown by StaticByClass StaticByObject StaticAsValue StaticFitsResult StaticFitsParams StaticVariant StaticByInstance OverByStatic
  open "参数和返回类型的要求只问了三个例子，没有像普通方法那样两两问。"

behavior StaticInClosure "在 lambda 里直接写静态函数的名字时，lambda 用到了对象的别的东西，就按对象实际的类，否则按写它的类。"
  shown by StaticInClosure
  open "只试了用到一个变量的情形。"

behavior SuperBySource "`super` 从写它的那个类的上一层开始找，不管对象实际是哪个类。在 lambda 和静态函数里也一样。静态函数里只能找到静态函数。被它调用的方法再调用别的方法时，仍按对象实际的类。"
  shown by SuperBySource SuperStaysVirtual SuperInLambda SuperInStatic SuperToStatic SuperNoInstance
  open "继承最多试了三层。"

behavior SuperOnlyCalls "`super` 只能用来调用，不能取成 `Callable`，也不能读父类的变量。上一层没有写函数体时，编译报错，如 `super._ready()`。"
  shown by SuperNoValue SuperNoField SuperHook SuperAbstract
  open "引擎回调只问了 `_ready()`。"

behavior InitAgain "任何方法里都能写 `super._init(…)`，它再次运行上一层的 `_init()`。直接写 `_init(…)` 运行的是对象实际的类的，参数个数对不上时运行中报错。"
  shown by SuperInit OwnInit OwnInitArguments
  open "`self._init(…)` 和对别的对象写 `x._init(…)` 没有放进脚本。"

/-! ## 问答工具自己 -/

behavior ToolReads "工具写进脚本的字符串，Godot 读回来还是原来的字，引号、换行、反斜杠和中文都不变。`Engine.get_version_info()` 说出回答的是哪一版。"
  shown by Writes Version
  open "只试了 12 段文字。"

end Basis.Godot
