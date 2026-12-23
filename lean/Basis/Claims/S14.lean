import Basis.Syntax

/- The claims of 01 §1.4.1. -/

namespace Basis
open Lexical Order

clause "1.4.1" "c09b2ab6bd52"
| "文件与声明" : names
| "file = " : fact HeadForms HeadNotes FileAnnotations
| "file_head = " : fact HeadForms HeadWrong HeadOneLine
| "| base { note } global_name" : principle "4.22" "a directive says nothing about the head, so it can stand there as a text can" unlike HeadRegion
| "[ interfaces ] ;" : principle "1.4" "what a class serves stands in its head"
| "global_name = " : fact HeadForms
| "[ type_params ]" : principle "1.4" "a class with type parameters has a global name too"
| "head = " : fact InnerHead
| "base = " : fact HeadForms BasePath
| "string_lit { " : fact BasePath
| "[ type_args ] } ) ;" : principle "1.4" "a class within a file can have type parameters, and nothing else would name it with its arguments"
| "interfaces = " : principle "1.4" "what a class serves stands in its head"
| "note = " : fact HeadNotes
| "type_params = " : principle "1.4" "type parameters have to be written somewhere"
| "type_param = " : principle "1.4" "a parameter without a bound could call nothing"
| "member = " : fact Members
| "[ \"pub\" ]" : worded "every member can be used from everywhere, as in GDScript, so that nothing marks one" "pub var x := 1"
| "| struct_decl" : given scope "结构体"
| "| interface_decl" : principle "1.4" "an interface has to be declared"
| "| { annotation } warning_range" : fact RegionForms RegionBehindOther
| "| string_lit ;" : pending "`@export \"a text\"` or `@export pass` above `var b: int`, where the annotation is about the variable. None of 128,556 scripts of 1,636 projects is refused for it" unlike NoteReachesOver
| "struct_member = " : given scope "结构体"
| "interface_member = " : principle "1.4" "what is asked for: a property, a method, a signal"
| "storage_or_func = " : fact Members StaticClass
| "func_decl = " : fact Members BodyMissing
| "[ \"async\" ] \"func\" id [ type_params ]" : principle "7.4" "a task begins where a function is marked, and 1.4 for the type parameters"
| "lambda_expr = " : principle "7.4" "a lambda can be marked `async` as a function can"
| "\"func\" [ id ] signature" : fact LambdaForms
| "signature = " : fact LambdaForms TypeForms
| "param_list = " : fact ParamsOrder Trailing
| "param = " : fact ParamsOrder Inferred ParamColonAlone
| "| \"...\" ) ]" : worded "a parameter without a value in an abstract method cannot be left out" "@abstract func g(a: int = ...)"
| "var_decl = " : fact Members Inferred
| "const_decl = " : fact Members Inferred ConstEmpty
| "signal_decl = " : fact SignalForms
| "class_decl = " : fact InnerHead ClassInLine
| "[ type_params ] head" : principle "1.4" "type parameters have to be written somewhere"
| "\":\" ( block( base" : fact InnerHead ClassInLine
| "struct_decl = " : given scope "结构体"
| "interface_decl = " : principle "1.4" "one interface can ask for all of another"
| "enum_decl = " : fact Members EnumBrace
| "[ type_params ] ] \"{\"" : principle "1.4" "what a case carries can be of a type that the enum leaves open"
| "\"{\" [ enum_case {" : fact EnumEmpty
| "enum_case = " : fact Members EnumNumbers
| "| \"(\" field_list" : given scope "带载荷枚举"
| "field_list = " : fact SignalForms
| "field = " : principle "1" "a signal brings values of known types. 2,263 of 128,556 scripts leave one out, in 509 of 1,636 projects" unlike SignalUntyped
| "accessors = " : fact AccessorForms AccessorsRead AccessorsInLine
| "| block( named_acc" : principle "4.22" "each accessor in a line of its own needs no comma" unlike AccessorBetween
| "[ \",\" ] | \"get\"" : principle "4.22" "as in every other list that goes over several lines" unlike AccessorCommaLast
| "| \"get\" [ \"(\"" : principle "4.22" "a name for one and a body for the other have their meaning already. In Godot they cannot be mixed" unlike AccessorMixed
| "named_acc = " : fact AccessorForms
| "annotation = " : fact AnnotationLines AnnotationArguments AnnotationIndented
| "\"@\" id" : unreasoned "blanks separate words, so `@ export` is an annotation" unlike AnnotationSpace
| "export_group = " : fact RegionForms RegionLine
| "warning_range_directive" : fact RegionForms RegionLine AnnotationNoArguments
| "annotation_arg = " : fact AnnotationArguments
| "type_path = " : fact TypeForms
| "type_args = " : fact TypeForms TypeInner
| "member_name = " : fact AfterDot
| "| reserved_word" : principle "4.22" "also `true`, `false` and `null` (1.3.1b)" unlike AfterDotValue InPathValue

clause "1.4.1.1" "d768291b4778"
| "**类头排列" : names

clause "1.4.1.1a" "9d32a504dfb1"
| "文件头的 `class_name`" : fact HeadForms HeadWrong
| "、`implements` 可分布" : principle "1.4" "what a class serves stands in its head as well"
| "`class_name` 与 `extends`" : fact HeadForms HeadOneLine
| "它们的前后和中间" : fact HeadNotes
| "与警告指令（`note`）" : principle "4.22" "as a text can: neither says anything about the head" unlike HeadRegion
| "内部类（`class`）" : fact InnerHead InnerHeadWrong InnerHeadNote
| "与 `implements` 写在" : principle "1.4" "what a class serves stands in its head as well"
| "写在类块开头时" : principle "4.22" "as in the head of a file" unlike InnerHeadText InnerHeadRegion

clause "1.4.1.1b" "f21858c75246"
| "文件起始处的" : fact FileAnnotations FileAnnotationLate
| "、`@parent`" : principle "4.22" "they are about the class of the file, as the three before them"

clause "1.4.1.1c" "e10c85310a84"
| "文件起始处的 `@abstract`" : fact AbstractInner AbstractFile
| "遇到另一条注解即停" : unreasoned "`@abstract`, `@warning_ignore(...)` and `class A`, one below the other: in Godot `A` is abstract, and here the class of the file is, without a word" unlike AbstractInner
| "紧接 `[pub]" : fact AbstractInner
| "例如文件以" : worded "both belong to the method, as in Godot, where they are an error (AbstractTwice)" "@abstract @abstract func f()" unlike AbstractTwice

clause "1.4.1.1d" "a70e405ca271"
| "其余非类头注解" : fact AnnotationLines MemberAnnotationLate
| "文件头到第一条" : fact MemberAnnotationHead
| "（如 `@export`）" : fact MemberAnnotationHead
| "`@warning_ignore(...)` 例外" : fact WarningBeforeHead WarningBeforeHeadOver WarningAlone WarningLast WarningInHead

clause "1.4.1.1e" "347cb729e68a"
| "警告指令与 `export_group`" : fact RegionForms RegionBehindOther
| "归属它们之后" : fact NoteReaches NoteReachesNot
| "后面没有声明时" : fact NoteWithoutMember AnnotationAlone
| "两者之后都须换行" : fact RegionLine
| "`@warning_ignore` 与" : fact AnnotationNoArguments

clause "1.4.1.1f" "86dd85e2ec01"
| "`@parent` 与 `@owner`" : principle "3.32" "`Node2D` is written like a value and like a type, and which one it is has to be known before the names are; 02 §2.5 says what the two take"
| "其余注解的实参" : fact AnnotationArguments

clause "1.4.1.2" "1300528226b4"
| "**块内成员种类**" : names

clause "1.4.1.2a" "0c95d6f4591c"
| "类体（文件顶层" : fact Members
| "普通字符串字面量单独" : fact TextLine TextLineWrong
| "`pass` 可以写在" : fact Members
| "或结构体里" : given scope "结构体"
| "空的类体" : fact EmptyBody
| "块内只写 `extends`" : fact InnerHead
| "或 `implements` 的内部类" : principle "4.22" "as one that only has its `extends`"

clause "1.4.1.2b" "0b9ec4e51a8d"
| "`enum` 的 `{`" : fact EnumBrace EnumBraceDeep ParenBelow ParenDeep

clause "1.4.1.2c" "2531b1f3eefc"
| "`struct` 块内" : given scope "结构体"
| "（`var id [: T] [= e]`" : principle "7.12" "a value is its fields, and an accessor would make one that is none of them"

clause "1.4.1.2d" "d66ad0474640"
| "`interface` 块内" : principle "1.4" "it says what is asked for and gives nothing"
| "，或 `pass`" : unreasoned "a text as a comment, which a class and a struct can have, is not among them"

clause "1.4.1.2e" "16de268e3c81"
| "类的成员变量" : fact GetMember GetMemberAccessor
| "否则是类型名" : principle "4.22" "with no `=` behind it nothing begins an accessor, so `var x: get` can only be a type" unlike GetMemberAlone
| "只有类的成员变量" : fact GetElsewhere GetMemberOther

clause "1.4.1.2f" "006e43804b09"
| "无函数体的方法" : principle "1.4" "an interface asks for a method, and does not give one"
| "或标有 `@abstract`" : fact BodyMissing BodyAbstract BodyAbstractWrong
| "其余函数必须带" : fact BodyMissing
| "（仅含警告指令" : fact BodyRegion BodyRegionPass
| "仅含字符串字面量" : fact BodyText

clause "1.4.1.3" "592ee9f59077"
| "**形参修饰**" : names

clause "1.4.1.3a" "d280df2a06a8"
| "`:=` 仅允许在" : fact Inferred InferredTyped InferredNot
| "`:` 与 `=` 之间" : fact Inferred InferredHolds
| "形参的 `:` 后面" : fact ParamColonAlone

clause "1.4.1.3b" "23432e155595"
| "接口要求" : principle "1.4" "an interface asks for a method, and does not give one"
| "和抽象方法均无" : fact BodyAbstract BodyAbstractWrong
| "可省形参用" : principle "4.21" "a value there would say what a call without it gets, and what it gets is the value of the method that runs. 52 of 128,556 scripts have one, 39 of them copies of the addon gdUnit4, and need `= ...`" unlike AbstractDefault AbstractDefaultUsed
| "须写出类型" : principle "3" "without a value nothing says of which type it is"
| "有体函数的可省形参" : principle "4.21" "a call that leaves it out would have no value for it"

clause "1.4.1.3c" "929654b1fef3"
| "函数/方法/lambda 形参表" : fact ParamsOrder ParamsWrong
| "与函数类型形参表中" : given scope "有签名的函数类型"
| "，**所有必需固定参数" : fact ParamsWrong
| "变长尾参数 `...xs: Array[T]`" : principle "4.22" "the type of the array says what each argument is. Godot refuses it as something that it does not support yet" unlike RestTyped
| "或 `...xs: Array`" : fact ParamsOrder ParamsWrong

clause "1.4.1.4" "a13b2057d6b8"
| "**类型句法**" : fact TypeForms TypeInner
| "| \"(\" type \")\" )" : worded "another way to write an option of a function" "var f: ?func() -> int" unlike TypeFunction
| "{ \"?\" }" : given scope "可空类型 `T?`"
| "| [ \"async\" ] \"func\"" : given scope "有签名的函数类型"
| "type_list = " : principle "4.22" "a type that has arguments is a type, so it can be one of them" unlike TypeNested
| "func_param_types= " : given scope "有签名的函数类型"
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
| "类型参数表紧跟" : given spelling

clause "1.4.1.5b" "44ef8f3f07e2"
| "约束写在" : given spelling

clause "1.4.1.5c" "1b82e6976b16"
| "基类的类型实参" : principle "1.4" "a class goes on from one class and not from a family of them"
| "路径字符串后面" : fact BasePath
| "路径字符串 `extends" : unreasoned "why a path cannot have type arguments. `extends \"res://pool.pet\"[Bullet]`"

end Basis
