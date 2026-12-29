import Basis.Operators
import Basis.EngineOps
import Basis.EngineInfer
import Basis.EngineAble

/- The claims of 03 §3.5.1. -/

namespace Basis
open Godot

clause "3.5.1" "10e9f8e15cf3"
| "算术、位运算、逻辑与关系运算" : worded "look at what is in a `Variant` when the program runs, as GDScript does" "func f(v: Variant) -> Variant:\n\treturn v + 1" unlike VariantInOperators VariantNotFit VariantIndexed VariantNoIndex
| "（仅支持与空字面量判空" : names
| "无载荷枚举参与算术" : fact EnumCounts
| "结果类型由相应运算决定" : principle "A3.2" "the number that comes out need not be a case"
| "例如 `enum E { A = 1 }`" : fact EnumCounts
| "判等和大小比较时" : fact EnumCounts
| "同一枚举的值之间" : fact SameEnum
| "不同枚举的值之间既" : principle "A3.3" "the same number is not the same case" unlike EnumCounts

clause "3.5.1a" "8fc5f7cfaab8"
| "**算术**：一元" : fact IntArithmetic
| "`int` 与 `float` 之间也有" : fact MixedArithmetic
| "这是运算本身的规则" : principle "A3.4" "what an operator takes is one question, and what a value may become by itself another. So the conversion can go and this stays (owner, 12-30)"
| "整数 `%` 得 `int`" : fact IntArithmetic MixedRemainder
| "`**` 两整数得" : fact IntArithmetic MixedArithmetic
| "原生向量/矩阵与标量" : fact VectorArithmetic

clause "3.5.1b" "7a564f7d569b"
| "**整数向量对 `int`" : principle "A4.1" "the divisor would become another number by itself, and 4294967296 would be 0" unlike VectorByBig
| "先按 64 位求每个" : principle "A4.1" "said there: the divisor stays what it is" unlike VectorByBig

clause "3.5.1c" "806f76875ac9"
| "**位与移位**" : fact Bits BitsOfFloat
| "（移位量须在" : principle "A7.2" "the engine shifts in C++, where this is undefined" unlike ShiftBeyond
| "左移补零，右移算术" : fact Bits

clause "3.5.1d" "b5e8a3e74d4f"
| "**严格布尔条件与逻辑**" : worded "take a number, a container or an object for a truth value, as GDScript does" "func f(n: Node?) -> void:\n\tif n:\n\t\tprint(n)" unlike TruthOfAnything TruthOfFreed  TruthOfMore

clause "3.5.1e" "e98a18e0375c"
| "**相等、大小与包含**" : names

clause "3.5.1e1" "11a4bece33ce"
| "**一侧是容器字面量的比较**" : principle "A2.4" "the other side says what is written here" unlike ComparedLiteral
| "比较本身再按以下" : names
| "两侧都是新写的时" : names
| "xs == [1.5]" : principle "A3.6" "an item goes to its place as an assignment does"  unlike ComparedLiteral

clause "3.5.1e2" "9c20030c7f39"
| "`==`、`!=` 返回 `bool`" : names
| "两个空字面量相等" : fact NullEqual
| "空字面量仅允许与可空类型" : principle "A2.2" "an `int` is never empty, so the question shows a mistake" unlike NullEqual
| "（可空类型只查最外层" : principle "A3.2" "the outermost layer is the one that is asked about"
| "② 两侧都不是" : follows wrap_unique from "A6.1" "A4.1"
| "最内层载荷允许在任意数值间" : principle "A4.1" "9007199254740993 is another number than the one below it" unlike NumbersEqual
| "`bool` 不是数值" : fact BoolNoNumber
| "无载荷枚举与数值间" : fact EnumCounts  unlike EnumRounded
| "`String` 与 `StringName` 间" : fact TextsEqual
| "任意两对象/接口引用间" : fact ObjectsEqual ClassesApart
| "两个不同失效对象仍不等" : principle "A3.2" "a reference stays what it was when its object is gone" unlike FreedEqual
| "同型值间" : principle "A2.3" "one type, one meaning"
| "不同类型参数的可写容器" : worded "compare them item by item whatever they were made for, as GDScript does" "func f(a: Array[int], b: Array[float]) -> bool:\n\treturn a == b" unlike ArraysEqual LabelsEqual
| "以及 **`Variant` 与具备" : fact VariantsEqual
| "两边装的都是数" : fact VariantsEqual JsonNumbers
| "按精确数学值比较，如" : principle "A4.1" "the same as without a `Variant`" unlike VariantsRounded
| "`String`/`StringName` 同文相等，其余" : fact VariantsEqual
| "其余异种不等" : principle "A2.3" "each side is a value, and they are not the same one" unlike VariantsApart VariantBool VariantVectors
| "容器内容按 §4.4.2 比较" : fact KindsWithin LabelsEqual unlike SameContainer DeepEqual DictionaryTexts
| "`x: int? = None` 与装着" : follows equal_by_form from "A3.6" "A4.1"
| "裸 `Array` 或裸 `Dictionary` 与" : fact ArraysEqual LabelsEqual
| "裸 `Callable` 或裸 `Signal` 与" : fact FunctionsEqual SignalsEqual unlike SignalAgain BoundEqual StaticsApart

clause "3.5.1e3" "439f725bac09"
| "`<`、`<=`、`>`、`>=` 返回" : fact OrderFour DictionariesNoOrder ObjectsNoOrder
| "无载荷枚举与数值之间" : fact EnumCounts
| "文本（`String`/`StringName`）" : principle "A2.3" "both are texts, and texts have one order" unlike TextsMixedOrder  TextsMixedOther
| "支持排序的原生非对象值" : fact VectorsInOrder BoolsInOrder
| "以及字段/载荷/元素递归" : worded "none of them has an order" "struct P:\n\tvar x: int\nfunc f(a: P, b: P) -> bool:\n\treturn a < b"
| "与序列（`Array[T]`" : principle "A2.3" "items that have an order give their sequence one, whatever holds them, and a sequence of others has none" unlike ArrayOrder OrderTyped OrderMixed OrderNan OrderPacked OrderPackedText

clause "3.5.1e4" "571ebc0aa896"
| "`x in c` / `x not in c` 返回" : names
| "`c` 为字典时要求" : principle "A6.1" "a key of another type is in no such dictionary, so the question shows a mistake" unlike InTypedOther InTypedConverts
| "`c` 为文本时要求" : fact InText NumberInText
| "`c` 为对象时要求" : fact InObject InScript
| "看对象有没有叫这个名字的" : fact InObject
| "脚本里声明的只算" : principle "A3.5" "what others reach by a name is marked where it is declared" unlike InScript
| "例如 `\"ready\" in node`" : fact InObject

clause "3.5.1e5" "fc7354a55e6d"
| "字符串连接与格式化" : fact Concat
| "`fmt % arg`（`fmt` 为" : fact Formats
| "其余任意非 `void` 语言值" : principle "A2.3" "every value has a text (06 §6.4.2)"
| "运行期格式串与实参" : principle "A7.1" "the text that was asked for cannot be given, so none is" unlike FormatShort FormatLong FormatKind

clause "3.5.1e6" "13ce7b5ef228"
| "**一侧写出 `None` 的比较**" : principle "A2.4" "what is written stands in the place itself, and the other side says how many layers that has (§3.2.1)"
| "写出的 `None` 因此" : principle "A3.6" "as in a variable of that type, and as `None` alone"
| "补齐的只是层数。" : principle "A4.1" "a number is not rounded for its neighbour, as without a condition"
| "这一侧是新写的" : names
| "大小比较、逐项比较（" : principle "A3.6" "each of them asks the same of its two sides"
| "w == t" : principle "A2.3" "`w` has a type and a value before it is compared"
| "([1] if c else None) == v" : follows equal_by_form from "A3.6" "A4.1"

end Basis
