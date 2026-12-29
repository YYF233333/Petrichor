import Basis.Able
import Basis.Test
import Basis.Upcast
import Basis.EngineAble
import Basis.EngineConvert

/- The claims of 02 §2.7. GDScript has no type parameters, so few answers of Godot stand here. -/

namespace Basis
open Godot

clause "2.7" "b55977515f9a"
| "一般类型参数（泛型）" : given scope "泛型"
| "（句法见 §1.4.1）" : given spelling

clause "2.7.1.1" "9aa0505ed0fc"
| "**声明位置**" : given spelling

clause "2.7.1.1a" "fba6c8c4ee44"
| "泛型文件类必须写" : worded "a file without `class_name` has them behind `extends`, and `preload` names the class" "class_name Cache[K, V]\nvar items: Dictionary[K, V] = {}"

clause "2.7.1.1b" "da8647ebe6e5"
| "lambda、信号、常量" : principle "A2.1" "the scope does not ask for them, and each would have to say when its arguments are put in"
| "但可以使用外围声明" : principle "A2.3" "the parameters are in scope there"

clause "2.7.1.1c" "01d64c386960"
| "类型参数没有默认类型实参" : principle "A2.1" "not added: nobody has shown code that needs either"
| "参数化类型在类型参数上不变" : names

clause "2.7.1.2" "5e2a41231126"
| "**约束**" : given spelling
| "须同时满足" : follows bounds_derived from "A6.1"
| "每个约束是以下" : names

clause "2.7.1.2a" "9f907951ac9d"
| "类或接口，写作带" : follows bounds_derived from "A6.1"
| "它给出名义上界" : follows bound_steps_once from "A6.1"

clause "2.7.1.2b" "0c84503bef93"
| "下表的五个预置名之一" : follows bounds_derived from "A6.1"
| "它要求类型实参具备" : follows bounds_apart from "A6.1"

clause "2.7.1.2b1" "53784649ec90"
| "| `Default` |" : given spelling
clause "2.7.1.2b2" "26313de11ea4"
| "| `Ord` |" : given spelling
clause "2.7.1.2b3" "699cda6c68ff"
| "| `Native` |" : given spelling
clause "2.7.1.2b4" "c75f34b608c6"
| "| `ToVariant` |" : given spelling
clause "2.7.1.2b5" "ce9190c650ba"
| "| `NativeKey` |" : given spelling

clause "2.7.1.2c" "5a12a6f13bbd"
| "其他类型作约束时" : pending "`func pick[U, T: U](x: T) -> U: return x` would take any `T` below `U`, and `[T: int]` only `int`"

clause "2.7.1.2d" "e60223adfce6"
| "判等与作字典键不需要" : principle "A2.1" "every type has `==`, so a bound for it would say nothing"
| "§4.4.2 对每一类值" : names

clause "2.7.1.3" "3d3c1bb4de1c"
| "**预置名的查找**" : principle "A3.6" "one rule finds every name"

clause "2.7.1.3a" "9edc3b2008a2"
| "查到更近的同名声明" : principle "A3.6" "the nearest declaration counts, as for every name"

clause "2.7.1.3b" "74a79a054892"
| "在被遮蔽的范围内" : worded "a way to write the outer name" "class Default:\n\tpass\nfunc keep[T: Default](x: T) -> T:\n\treturn x"

clause "2.7.1.3c" "10c489eb3a2c"
| "约束名遮蔽了预置名时" : worded "the error alone, and nothing of the declaration that hides the name" "class Ord:\n\tpass\nfunc least[T: Ord](a: T, b: T) -> bool:\n\treturn a < b"
clause "2.7.1.3c1" "3987a3682198"
| "类型实参不满足这个约束" : principle "A3.6" "the hidden name is told wherever it makes an error, here where a type is put in"
clause "2.7.1.3c2" "8f71792c6d4a"
| "定义体需要该预置名" : principle "A3.6" "and here where the body needs what the hidden name says"

clause "2.7.1.3d" "4499c03000c8"
| "查到的是预置名本身时" : principle "A2.1" "nothing says what its values would be"

clause "2.7.1.4" "472e05d0140c"
| "**约束的范围**" : principle "A6.1" "the parameters of a method are open where the class is written"
| "但不能为所属声明的" : pending "`class Stack[T]` with a method that asks for `T: Ord`, as the `sort()` of `Array[T]` does. What it means is settled there. `static func sort[T: Ord](s: Stack[T])` does the same, and no real code shows that it is not enough"
| "§2.7.3 第 2 项所说" : names

clause "2.7.2.1" "3b74375c6e90"
| "**写法**" : given spelling

clause "2.7.2.1a" "9f388a5eabdb"
| "写出的类型实参个数" : principle "A6.1" "a parameter without an argument stays open, and nothing is guessed"

clause "2.7.2.1b" "e24377e77536"
| "每个类型实参都须满足" : follows checked_once bounds_derived from "A6.1"

clause "2.7.2.1c" "cc4678cc206b"
| "类型实参表里的每一项" : principle "A3.6" "a type is written in one way everywhere"

clause "2.7.2.2" "45e1a6cb15db"
| "**类型位置写全**" : principle "A6.1" "in a type there is nothing to infer from"
| "内建的裸 `Array`、" : names

clause "2.7.2.3" "9d67c4a89f9f"
| "**表达式位置可省略**" : principle "A2.3" "where one answer follows it is taken"
| "推断不出唯一结果时" : principle "A6.1" "and where none does, none is guessed"

clause "2.7.2.4" "b110d0c30d67"
| "**函数值**" : principle "A6.1" "who calls the value later gives arguments and no types"

clause "2.7.2.4a" "b9a9e205b67d"
| "类型实参可以写出" : principle "A2.3" "the same as at a call"
| "没有函数目标又未写出时" : principle "A6.1" "a later call is another place, and what is taken here does not wait for it"

clause "2.7.2.4b" "162963f2afae"
| "取得的函数值是代入后" : follows checked_once from "A6.1"
| "语言没有带类型参数的函数类型" : principle "A2.1" "not added: the scope does not ask for it"

clause "2.7.2.5" "5aa2404836a7"
| "**值位置**" : worded "one `Script` for all of them. The engine compares the script of an object with the one that an array keeps, and has no other sign of the class, so an `Array[Stack[int]]` would take a `Stack[String]`" "func f(s: Stack[int], t: Stack[String]) -> bool:\n\treturn s.get_script() == t.get_script()"
| "`Stack[int]` 实例的" : principle "A3.6" "the engine asks both for the script of the instance, so they cannot tell two things"

clause "2.7.2.5a" "712b25bf6911"
| "**写全类型实参**" : principle "A2.3" "each of these classes has one script, so its name as a value means that one, as the name of any other class does"

clause "2.7.2.5b" "3900bf734616"
| "**单写名字**" : principle "A2.3" "the file is one resource to the engine, whatever arguments the program puts in"
| "它没有类型实参，不能实例化" : principle "A6.1" "nothing says which class the object would be of"
| "，是每一组那一份的 base script" : worded "the script of the base class with its arguments, so that `is_instance_of(s, Stack)` is false" "func f(s: Stack[int]) -> bool:\n\treturn is_instance_of(s, Stack)"
| "例如 `s.get_script() == Stack`" : names

clause "2.7.2.5c" "44ece74b8f6f"
| "**继承**" : principle "A3.6" "a test by a script and one by the class ask one question"

clause "2.7.2.6" "9936e3525596"
| "**别名**" : principle "A3.6" "an alias of a type is one as for any other"

clause "2.7.2.6a" "4f3256d9f82d"
| "别名指向写全类型实参" : principle "A3.6" "the alias is the type"
| "它后面不能再接" : principle "A2.1" "no parameter is left"

clause "2.7.2.6b" "8443e544ae76"
| "别名指向泛型声明本身" : principle "A3.6" "the alias is the declaration"

clause "2.7.2.6c" "2e04ee3c8e8a"
| "别名可以用外围声明" : principle "A2.3" "the parameters are in scope there"

clause "2.7.2.7" "0de9f0cab44e"
| "**非泛型子类**" : principle "A2.3" "with its arguments the base is a type like any other"

clause "2.7.3.1" "8a8ece240df0"
| "**参数身份与界限**" : names

clause "2.7.3.1a" "acea9e7f89d1"
| "每个类型变量 `X` 由" : principle "A3.1" "the parameters of two declarations vary apart, whatever they are called"

clause "2.7.3.1b" "4b48bc07c367"
| "类或接口约束给出上界" : follows bound_steps_once from "A6.1"
| "一个类型参数可以有多个上界" : follows bounds_derived from "A6.1"
| "各上界之间不得按" : follows bases_derived from "A6.1" "A2.2"
| "多个上界提供同名成员时" : principle "A3.6" "the rule for an interface with several parents (§2.1.3)"
| "没有唯一项时" : principle "A6.1" "which member is meant is open"

clause "2.7.3.1c" "4736e9700d10"
| "形如 `X ≤ I[X]`" : follows bound_steps_once from "A6.1"

clause "2.7.3.1d" "cb8f175a02b9"
| "无上界的 `X` 代表" : follows open_proves_nothing from "A6.1"

clause "2.7.3.2" "97855fc5bc84"
| "**定义处一次检查**" : names

clause "2.7.3.2a" "e7da55a17bad"
| "泛型定义体仅依据" : follows checked_once from "A6.1"
| "不允许推迟到实例化时" : principle "A6.1" "the body has one meaning, and it is settled where it is written"
| "类型实参代入不改变" : principle "A6.1" "what the body may use is settled with it, where it is written"

clause "2.7.3.2b" "e9a3c1ec8baf"
| "凡在体内需要 `X`" : follows open_proves_nothing bounds_apart from "A6.1"
| "能力指 §3.6.1" : names

clause "2.7.3.3" "abe1b06bfef6"
| "**代入与具体类静态状态隔离**" : names

clause "2.7.3.3a" "23a2613a9dd9"
| "实例化时将全部类型实参" : worded "put them in one after the other: `Pair[B, A]` would become `Pair[A, A]`" "struct Pair[A, B]:\n\tvar first: A\n\tvar second: B\nfunc turn[A, B](p: Pair[A, B]) -> Pair[B, A]:\n\treturn Pair(first = p.second, second = p.first)"

clause "2.7.3.3b" "b5a2bd737a68"
| "类型身份包含外层声明" : follows same_derived from "A6.1"
| "嵌套在参数化声明内部" : worded "one nested type for all arguments of the outer one" "class Cache[T]:\n\tstruct Entry:\n\t\tvar value: T\nfunc f(e: Cache[String].Entry) -> Cache[int].Entry:\n\treturn e"

clause "2.7.3.3c" "c1243c9e5655"
| "**参数化类的每一组" : follows array_fixed from "A6.1"
| "通过类型别名或子类继承" : principle "A3.6" "an alias is the type, and a class below uses the variable of the one above (`StaticVarShared`)"

clause "2.7.3.3d" "394951a0604a"
| "单纯书写或代入" : principle "A2.1" "a class starts at its first use (05 §5.2.1), and a type that is written uses nothing"

end Basis
