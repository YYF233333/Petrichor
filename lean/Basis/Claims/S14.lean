import Basis.Syntax

/- The claims of 01 §1.4.1. -/

namespace Basis
open Lexical

clause "1.4.1" "fe20e238fb3a"
| "文件与声明" : names
| "file = " : fact HeadForms HeadNotes FileAnnotations
| "file_head = " : fact HeadForms HeadWrong
| "[ interfaces ] ;" : principle "1.4" "what a class serves stands in its head"
| "global_name = " : fact HeadForms
| "[ type_params ]" : principle "1.4" "a class with type parameters has a global name too"
| "head = " : fact InnerHead
| "base = " : fact HeadForms BasePath
| "string_lit ) ;" : contradicts "4.231: behind the path Godot takes a class within that file (BasePath). `extends \"res://a.pet\".Inner`"
| "interfaces = " : principle "1.4" "what a class serves stands in its head"
| "note = " : fact HeadNotes
| "type_params = " : principle "1.4" "type parameters have to be written somewhere"
| "type_param = " : principle "1.4" "a parameter without a bound could call nothing"
| "member = " : fact Members
| "[ \"pub\" ]" : principle "7.231" "said there"
| "| struct_decl | interface_decl" : principle "1.4" "an interface has to be declared; for a struct `4.13` stands behind it: README, scope item 3"
| "| { annotation } warning_range" : fact RegionForms
| "| string_lit ;" : contradicts "4.231: Godot takes an annotation before a text and gives it to the next member (TextAnnotated). `@export \"a\"` above `var b: int = 1`"
| "struct_member = " : principle "4.13" "README, scope item 3: values that are copied, with fields and methods"
| "interface_member = " : principle "1.4" "what is asked for: a property, a method, a signal"
| "storage_or_func = " : fact Members StaticClass
| "func_decl = " : fact Members BodyMissing
| "[ \"async\" ] \"func\" id [ type_params ]" : principle "7.4" "a task begins where a function is marked, and 1.4 for the type parameters"
| "lambda_expr = " : fact LambdaForms
| "signature = " : fact LambdaForms TypeForms
| "param_list = " : fact ParamsOrder Trailing
| "param = " : fact ParamsOrder Inferred
| "| \"...\" ) ]" : worded "a parameter without a value in an abstract method cannot be left out" "@abstract func g(a: int = ...)"
| "var_decl = " : fact Members Inferred
| "const_decl = " : fact Members Inferred ConstEmpty
| "signal_decl = " : fact SignalForms
| "class_decl = " : fact InnerHead
| "struct_decl = " : principle "4.13" "README, scope item 3"
| "interface_decl = " : principle "1.4" "one interface can ask for all of another"
| "enum_decl = " : fact Members EnumBrace
| "\"{\" enum_case {" : contradicts "4.231: Godot takes an enum without a name in it (EnumEmpty). `enum E {}`"
| "enum_case = " : fact Members
| "| \"(\" field_list" : principle "4.13" "README, scope item 1 names patterns that take a case with values apart"
| "field_list = " : fact SignalForms
| "field = " : principle "1" "a signal brings values of known types; Godot takes `signal a(b)` (SignalUntyped)"
| "accessors = " : fact AccessorForms AccessorsInLine
| "| block( named_acc" : principle "4.22" "each accessor in a line of its own needs no comma; Godot asks for one (AccessorNoComma)"
| "named_acc = " : fact AccessorForms
| "annotation = " : fact AnnotationLines AnnotationArguments AnnotationWrong
| "\"@\" id" : unreasoned "blanks separate words, so `@ export` is an annotation; Godot refuses it (AnnotationWrong)"
| "export_group = " : fact RegionForms RegionLine
| "warning_range_directive" : fact RegionForms RegionLine
| "annotation_arg = " : fact AnnotationArguments
| "path = " : unreasoned "no production uses it"
| "type_path = " : fact TypeForms
| "type_args = " : fact TypeForms
| "member_name = " : fact AfterDot

clause "1.4.1.1" "d768291b4778"
| "**类头排列" : names

clause "1.4.1.1a" "9d32a504dfb1"
| "文件头的 `class_name`" : fact HeadForms HeadWrong
| "`class_name` 与 `extends`" : fact HeadForms
| "它们的前后和中间" : fact HeadNotes
| "内部类（`class`）" : fact InnerHead InnerHeadWrong
| "写在类块开头时" : principle "4.22" "as in the head of a file; Godot refuses it here (InnerHeadText)"

clause "1.4.1.1b" "f21858c75246"
| "文件起始处的" : fact FileAnnotations

clause "1.4.1.1c" "e10c85310a84"
| "文件起始处的 `@abstract`" : fact AbstractInner AbstractFile
| "例如文件以" : worded "both belong to the method, as in Godot, where they are an error (AbstractTwice)" "@abstract @abstract func f()"

clause "1.4.1.1d" "a191deb29c9f"
| "其余非类头注解" : fact AnnotationLines
| "文件头到第一条" : fact MemberAnnotationHead
| "（如 `@export`、" : fact MemberAnnotationHead
| "`@warning_ignore`）" : contradicts "4.231: Godot takes `@warning_ignore(\"unused_variable\")` above `extends Node` (WarningBeforeHead)"

clause "1.4.1.1e" "4e6403e88323"
| "警告指令前的注解" : contradicts "4.231: Godot takes any annotation there and before a group, and gives it to the next member (RegionBehindOther). `@export` above `@export_group(\"A\")`"
| "归属警告指令之后" : fact RegionForms
| "`export_group` 前" : contradicts "4.231: the same (RegionBehindOther)"
| "两者之后都须换行" : fact RegionLine
| "`@warning_ignore` 与" : fact AnnotationWrong

clause "1.4.1.1f" "86dd85e2ec01"
| "`@parent` 与 `@owner`" : principle "3.32" "`Node2D` is written like a value and like a type, and which one it is has to be known before the names are; 02 §2.5 says what the two take"
| "其余注解的实参" : fact AnnotationArguments

clause "1.4.1.2" "1300528226b4"
| "**块内成员种类**" : names

clause "1.4.1.2a" "0c95d6f4591c"
| "类体（文件顶层" : fact Members
| "普通字符串字面量单独" : fact TextLine TextLineWrong
| "`pass` 可以写在" : fact Members
| "空的类体" : fact EmptyBody
| "块内只写 `extends`" : fact InnerHead

clause "1.4.1.2b" "bbc4206f045b"
| "`enum` 的 `{`" : fact EnumBrace EnumBraceDeep

clause "1.4.1.2c" "2531b1f3eefc"
| "`struct` 块内" : principle "4.13" "README, scope item 3: what a struct is"
| "（`var id [: T] [= e]`" : principle "7.12" "a value is its fields, and an accessor would make one that is none of them"

clause "1.4.1.2d" "d66ad0474640"
| "`interface` 块内" : principle "1.4" "it says what is asked for and gives nothing"
| "，或 `pass`" : unreasoned "a text as a comment, which a class and a struct can have, is not among them"

clause "1.4.1.2e" "16de268e3c81"
| "类的成员变量" : fact GetMember GetMemberAccessor
| "只有类的成员变量" : fact GetElsewhere

clause "1.4.1.2f" "a963788b9a9c"
| "无函数体的方法" : fact BodyMissing BodyAbstract BodyAbstractWrong
| "其余函数必须带" : fact BodyMissing
| "（仅含文档字符串或" : contradicts "4.231: Godot takes a function with a text alone (BodyText), and a region of warnings alone is none there as well (BodyRegion). Whether a lambda or an accessor is a function here is not said. `func g():` with `\"later\"` in it"

clause "1.4.1.3" "592ee9f59077"
| "**形参修饰**" : names

clause "1.4.1.3a" "5f94258d7402"
| "`:=` 仅允许在" : fact Inferred InferredTyped
| "`:` 与 `=` 之间" : fact Inferred

clause "1.4.1.3b" "23432e155595"
| "接口要求和抽象方法" : fact BodyAbstract BodyAbstractWrong
| "可省形参用" : worded "a value there, as Godot takes it though nothing ever uses it (AbstractDefault)" "@abstract func g(a: int = 1)"
| "须写出类型" : principle "3" "without a value nothing says of which type it is"
| "有体函数的可省形参" : principle "4.21" "a call that leaves it out would have no value for it"

clause "1.4.1.3c" "929654b1fef3"
| "函数/方法/lambda 形参表" : fact ParamsOrder ParamsWrong
| "变长尾参数" : fact ParamsOrder ParamsWrong

clause "1.4.1.4" "a13b2057d6b8"
| "**类型句法**" : fact TypeForms
| "| \"(\" type \")\" )" : worded "another way to write an option of a function" "var f: ?func() -> int"
| "{ \"?\" }" : principle "7.111" "`T?` and `T??` are said there"
| "| [ \"async\" ] \"func\"" : principle "3" "a bare Callable promises nothing of its arguments"
| "type_list = " : fact TypeForms
| "func_param_types= " : principle "3" "the same"
| "func_param_type = " : principle "3" "a call that leaves an argument out needs a type that says it can"

clause "1.4.1.4a" "7d637ef6bcf4"
| "函数类型省略" : worded "a type without a result says nothing about one, as in a declaration in Godot" "var f: func() = func() -> int: return 1"

clause "1.4.1.4b" "bcc535dd1fbd"
| "后缀 `?` 紧绑右侧" : worded "a `?` at the end is for the whole function" "var f: func() -> int? = None"

clause "1.4.1.4c" "c4aabeb7e9e8"
| "类型路径的每一段" : principle "1.4" "a class within a class with type parameters depends on them"

clause "1.4.1.5" "9c747e171514"
| "**类型参数表**" : names

clause "1.4.1.5a" "eea7544f2d5f"
| "类型参数表紧跟" : worded "between the word and the name" "func[T] first(items: Array[T]) -> T?"

clause "1.4.1.5b" "44ef8f3f07e2"
| "约束写在" : worded "a clause of its own behind the head" "func f[T](x: T) -> void where T: Node"

clause "1.4.1.5c" "52d403edcd46"
| "基类的类型实参" : principle "1.4" "a class goes on from one class and not from a family of them"
| "路径字符串形式" : unreasoned "why a path cannot have type arguments. `extends \"res://pool.pet\"[Bullet]`"

end Basis
