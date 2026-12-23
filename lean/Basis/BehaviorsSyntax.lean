import Basis.EngineLexical
import Basis.EngineRanks

/-
第 1 章所依据的 Godot 规律：什么样的写法收，什么样的写法拒，以及先后怎样算。写法同 Behaviors.lean。
-/

namespace Basis.Lexical
open Order

/-! ## 文件与行 -/

behavior FileBytes "脚本文件是 UTF-8，开头可以有一个 BOM。有两个 BOM 或不是 UTF-8 时读不了。换行可以是 LF 或 CRLF，注释之外单独的 CR 报错。最后一行可以没有换行。"
  shown by FileBom FileTwoBoms FileLatin CrLf CrAlone CrInComment NoBreakAtEnd
  open "不是 UTF-8 的只试了注释里的一个 Latin-1 字母。BOM 只在运行时用 `load()` 试过，没有在编辑器里试。"

behavior CommentToEnd "从 `#` 到行尾是注释，字符串里的 `#` 不算。"
  shown by Comments
  open "`##` 说明哪一项声明，脚本问不出来，是生成文档后看的。"

behavior LinesInBrackets "圆括号、方括号、花括号里可以随意换行，行首的空白和注释都不管。类型是例外：`Array[` 后面不能换行。"
  shown by BracketLines MixedInBrackets BracketLinesType
  open "例外只问了变量的类型 `Array[int]`，没有问参数和返回类型。"

behavior SlashJoins "行末的 `\\` 把下一行接上来，跳过中间的空行和注释行。`\\` 后面同一行里不能再有空格或注释。接成一行后不成立的写法照样报错，如 `if a: b() \\` 的下一行写 `else`。文件最后一行的 `\\` 不起作用，但后面还有空行或注释时报错。"
  shown by SlashThen SlashOver SlashFirst SlashLast SlashLastThen SlashWrong SlashInBrackets SlashElse MixedBehindSlash
  open "只在变量声明、`return`、数组和一行的 `if` 里试过。"

behavior SemicolonSplits "语句之间、类的成员之间可以用 `;` 隔开写在一行，行末也可以有。连写几个 `;` 与一个相同。一行可以只有 `;`，跟在另一条语句或成员的下一行，除此以外一行不能以 `;` 开头。`if a: b(); c()` 里的 `c()` 属于 `if`，lambda 的同行函数体也这样。"
  shown by Semicolon SemicolonLast SemicolonTwice SemicolonTwiceMembers SemicolonAlone SemicolonLine SemicolonBody SemicolonBeforeIf SemicolonMembers SemicolonHead CompoundNotLast LambdaSemicolon
  open "`;` 那一行跟在缩进块后面时报错，没有写成脚本。没有问一行里 `if` 前面已有几条语句时 `else` 怎么归。访问器和 `match` 的分支之间另有规律。"

behavior NestsDeep "括号和缩进块套很多层也能编译，没有碰到上限。"
  shown by Deep DeepBlocks
  open "只试了 300 层括号和 90 层块。更深时编辑器会不会崩溃，没有问。"

/-! ## 缩进与块 -/

behavior IndentBlocks "缩进只看有代码的行，空行和注释行不算。整个文件只用制表符或只用空格，混用报错。第一行顶格。同一块的各行对齐，每块缩进多少可以不同，退回时要与外面某一层对齐。"
  shown by BlankLines MixedInLine MixedInFile Spaces FirstLine AllLinesDeep BlockByDepth IndentAlone DedentWrong
  open "一行里混用只试了先制表符后空格。"

behavior BodyInLineOrBlock "`if`、`while`、`for`、`match` 分支和 `get`、`set` 的冒号后面，可以在同一行接着写，也可以换行写成缩进块。什么都不做时要写 `pass`，只有注释不行。同一行里可以再写一个 `if`。"
  shown by Bodies EmptyBody CompoundInLine
  open "同一行里只试了 `if` 套 `if`，没有试套 `for`、`while` 和 `match`。"

behavior ElseTakes "`else` 要另起一行，不能写在 `if a: b()` 的同一行后面。一行里有几个 `if` 时，下一行的 `else` 归最靠后、还没有 `else` 的那个 `if`，不管缩进看上去像哪一个。lambda 里一行写完的 `if` 也一样，`else` 与 lambda 所在的语句对齐。"
  shown by ElseSameLine ElseOne ElseTwo LambdaElse LambdaElseDeeper LambdaElseBare
  open "`elif` 没有单独问。lambda 里只试了一个 `if`。"

behavior ClassOneLine "`class A: pass` 可以写在一行，冒号后面只有一项属于这个类。`;` 后面的一项，以及 `static` 或注解后面的那一项，都不在这个类里，也不报错。"
  shown by ClassInLine ClassFuncInLine ClassLineRest
  open "它们去了哪里没有问。从 Godot 的源码看，是归了外面的类。"

behavior MatchShape "`match x:` 的分支要另起一行写成缩进块，`x` 可以带括号。分支之间可以单独一行写 `pass`，分支前可以写 `@warning_ignore(…)`，别的注解不行，后面没有分支也不行。"
  shown by MatchStatement MatchInLine MatchBranches MatchPass MatchPassAmong MatchOther MatchNoteLast
  open "别的注解只试了 `@export` 和 `@warning_ignore_start`。"

/-! ## lambda -/

behavior LambdaForm "lambda 可以有名字、参数类型、默认值、`...rest` 和返回类型，必须有函数体，不能单独成一句。要直接调用，先用括号括起来再写 `.call()`。"
  shown by LambdaForms LambdaNoBody LambdaAlone LambdaCallable
  open "名字起什么作用没有问。"

behavior LambdaInLine "写在一行里的 lambda，函数体读到行尾，或读到外面的逗号、闭括号、冒号或 `else` 为止。里面的几条语句之间可以不写 `;`，`if a: b() else: c()` 也能写在一行。函数体里自己的括号没有关上时，接着读下一行。行末的 `\\` 把下一行接进函数体。函数体后面不能写点号或运算符，末尾的 `;` 后面不能紧接外面的逗号。"
  shown by LambdaToComma LambdaNoSeparator LambdaToColon LambdaToAccessor LambdaNotBehind LambdaSemicolonLast LambdaLineInBrackets LambdaInnerBrackets LambdaSlash LambdaSlashInBrackets
  open "冒号和 `else` 只在字典、三元表达式、`if`、`match` 和访问器前试过，最后一句只试了 `pass` 和 `return`。"

behavior LambdaInBlock "lambda 的函数体可以换行写成缩进块，在括号里也按缩进读，只要比所在的语句深。一行写完的函数体，最后一句也可以是带缩进块的 `if`。块在外面的逗号或闭括号前结束，它们可以写在最后一句后面，也可以另起一行。结束后不能在下一行接 `.bind(1)` 或 `if … else`。"
  shown by LambdaBlock LambdaBlockBelow LambdaEnds LambdaBetween LambdaGoesOn LambdaCommaDeep LambdaMatchComma
  open "块里只试了 `return`、`if` 和 `match`。"

behavior LambdaMatchTail "lambda 的最后一句是 `match` 里写在一行的分支时，外面的逗号不能写在它后面，要另起一行。"
  shown by LambdaCommaInMatch LambdaMatchComma
  open "只试了 `return 8, 3` 这一种。外面是闭括号时没有问。"

behavior LambdaThenAccessor "成员变量的值是写成缩进块的 lambda 时，`: set = s` 可以写在块的下一行。值是别的东西时不能另起一行。"
  shown by LambdaSetter ValueSetter
  open "别的值只试了一个整数。只试了 `set`。"

/-! ## 名字、数与字符串 -/

behavior NameLetters "名字由各种文字的字母、数字和 `_` 组成，不以数字开头。大小写不同就是不同的名字。哪些字符算字母和数字，按 Unicode 18.0 的 `XID_Start` 和 `XID_Continue`。箭头、不换行空格、表情符号都不行。"
  shown by Names NameLetters NamesGoOn NamesRefused
  open "形似关键字的名字也会报错，如用西里尔字母 `а` 写的 `аs`，没有写成脚本。看上去相同而编码不同的两个名字，没有问。"

behavior WordsReserved "`if`、`class`、`signal` 等 32 个关键字不能当名字，`void`、`preload`、`yield`、`namespace`、`trait` 和单独的 `_` 也不行。`get`、`set`、`when`、`match` 可以，但语句不能以名字 `match` 开头。`async`、`pub`、`struct`、`interface`、`implements`、`None` 在 GDScript 里都是普通名字。"
  shown by Reserved ReservedMore Contextual NameNone MatchName PatternWhenName
  open "只试了用作变量名，没有试函数名、参数名和类名。"

behavior WordsAfterDot "点号后面和 `$A/if` 这种节点路径里可以用关键字，`true`、`false`、`null` 除外。"
  shown by AfterDot AfterDotValue InPath InPathValue
  open "节点路径只试了 `if`、`class` 和 `true`。"

behavior WholeNumbers "整数写成十进制、`0x` 十六进制或 `0b` 二进制，前面的零不起作用。每个数字后面可以写一个 `_`，末尾也行。连写两个，或写在 `0x`、小数点、`e` 后面，都报错。能写的最小整数是 `-9223372036854775808`。"
  shown by WholeNumbers NumbersRefused UnderscoreLast LiteralLeast
  open "`0o17` 这种八进制写法没有问。"

behavior NumberTooLarge "写出来的数太大时不报编译错误，换成别的数：十六进制得最大的整数，十进制得最大的整数或绕成负数，小数得无穷大。"
  shown by LiteralOver LiteralBits FloatOver
  open "二进制没有问。十进制只试了两个，一个绕成负数，一个得最大的整数。"

behavior FloatSteps "有小数点或 `e` 的数是小数，小数点的一边可以不写数字。位数多或指数大的小数，读出来不一定是最接近的那个数，可能差最后一位，极小的数变成 0。"
  shown by Floats FloatNearest
  open "脚本里只有两个例子。另外每类随机试了五千个：不超过 12 位又没有指数的，全是最接近的数；17 位的有 1,344 个不是；指数在 30 以内的有 474 个不是；指数在 100 以上的有 2,684 个不是，其中 328 个差得更远或成了 0。"

behavior NumberEnds "数字后面不能紧接字母，如 `1if`。小数和 `0x`、`0b` 开头的数后面也不能紧接点号。`..` 是一个符号，如 `[1, ..]`。"
  shown by NumberTouch NumberPoint TwoPoints
  open "`1..` 和 `1e3.y` 怎样切分没有问。"

behavior TextForms "字符串用一对单引号或双引号，或两边各三个，都能直接跨行，里面的 CRLF 原样留下。引号前紧接 `&` 是 `StringName`，`^` 是 `NodePath`，`r` 是原样字符串，不能叠用，所以 `1 &\"a\"` 里的 `&` 不是运算符。里面不能有改变文字方向的字符。"
  shown by Texts TextLines Prefixes PrefixesTwo PrefixTouches TextDirection
  open "改变文字方向的字符只试了 U+202E。"

behavior TextEscapes "`\\` 后面可以写 `a`、`b`、`f`、`n`、`r`、`t`、`v`、`\\`、引号、`u` 加四位或 `U` 加六位十六进制数，写别的报错。两个 UTF-16 半字符合成一个字，单独一半报错，但不存在的字 `\\U110000` 不报错。`\\` 后面直接换行时，两者都去掉，CRLF 留下一个换行。"
  shown by Escapes EscapesRefused Halves HalfAlone EscapeOver SlashLf SlashCrLf
  open "写错的只试了 `\\q`、`\\x41`、`\\0` 和位数不够的 `\\u12`。"

behavior TextRaw "原样字符串 `r\"…\"` 保留每一个 `\\`。`\\\"` 里的引号不结束它，所以它不能以单个 `\\` 结尾。"
  shown by Raw RawEnd
  open "只试了双引号的，和单引号的一个例子。"

behavior SignsLongest "相连的符号先取最长的，如 `2**3`、`1<<2`。没有 `--` 这个符号，所以 `5--3` 是 5 减负 3。不认识的符号、没有关上的引号、不成对的括号都报错。"
  shown by Longest Unknown
  open "连写只试了七种，不认识的符号只试了反引号和 `1 ? 2 : 3`。"

/-! ## 列表与访问器 -/

behavior CommaAtEnd "数组、字典、参数和枚举的末尾可以多写一个逗号。`(1,)`、`a[0,]`、`Array[int,]` 不行，不在括号里的也不行，如 `match` 的分支 `1, 2,:`。"
  shown by Trailing TrailingRefused TrailingType TrailingOutside
  open "类型只试了 `Array[int,]`。"

behavior Accessors "`get = a, set = b` 可以写在变量后面同一行，也可以另起一行写成缩进块，先后随意，两项之间必须有逗号。带函数体的 `get:` 和 `set(v):` 必须写在缩进块里，之间不能有逗号。这几种写法里都不能用 `;`。"
  shown by AccessorForms AccessorSemicolon AccessorSemicolonBetween AccessorNoComma AccessorCommaBody AccessorsInLine
  open "`;` 只在 `get = a` 后面试过。一个用名字、一个带函数体的混写没有问。"

behavior GetIsType "只有成员变量有访问器：`var x: get = …` 的 `get =` 在那里开启访问器。在函数里的变量、参数和常量后面，`get` 是一个类名。"
  shown by GetMember GetMemberAccessor GetElsewhere
  open "只试了 `get`，没有试 `set`。"

/-! ## 类头与注解 -/

behavior FileHead "`class_name` 和 `extends` 写在文件开头，先后随意，各写一次，都可以不写，写在成员后面不行。写在同一行时 `class_name` 在前。它们的前面和中间可以有单独的字符串和 `@warning_ignore_start(…)`。"
  shown by HeadForms HeadWrong HeadNotes
  open "中间写注释以外的其他东西，只试了字符串。"

behavior InnerClassHead "内部类的 `extends` 写在类名后面，或写成类里的第一项，只能写一次。写在类里时，前面不能有字符串。"
  shown by InnerHead InnerHeadWrong InnerHeadText
  open "前面有注解的情形没有写成脚本。"

behavior ExtendsPath "`extends \"res://a.gd\".Inner` 继承那个文件里的内部类。"
  shown by BasePath
  open "只试了一层内部类，只看了能否编译。"

behavior FileNotes "`@tool`、`@icon`、`@static_unload`、`@abstract` 和 `@warning_ignore` 可以写在文件最前面，`class_name` 和 `extends` 之前，彼此先后随意。写在 `class_name` 或 `extends` 后面就不行。一个文件可以只有 `@warning_ignore`。文件开头的 `@abstract` 后面是内部类时，归那个内部类。写了 `@export` 这类成员的注解以后，不能再写 `class_name` 或 `extends`。"
  shown by FileAnnotations FileAnnotationLate AbstractFile AbstractInner AbstractTwice WarningBeforeHead WarningBeforeHeadOver WarningAlone WarningInHead MemberAnnotationHead
  open "先后只试了 `@warning_ignore` 在前的几种。文件开头的 `@abstract` 后面是函数时归谁，只看到连写两个时报错。`@warning_ignore` 写在那里管住哪些警告，没有问。"

behavior Annotations "注解可以与它的声明同一行，也可以写在上面几行，中间可以有空行和注释，但要对齐。`@` 与名字之间不能有空格。注解的后面必须有声明，`pass` 不算。`@warning_ignore` 必须有参数。参数末尾可以多写一个逗号。"
  shown by AnnotationLines AnnotationWrong AnnotationArguments
  open "只试了 `@export` 一类和 `@warning_ignore`。"

behavior NotesAlone "`@export_group(…)` 和 `@warning_ignore_start(…)` 必须带括号，单独占一行，后面不能接别的，`;` 也不行。它们和单独的字符串前面可以有 `@export`，这个 `@export` 归后面的下一个变量。后面没有成员时报错。"
  shown by RegionLine RegionForms RegionBehindOther TextAnnotated NoteReaches NoteReachesNot NoteWithoutMember
  open "别的注解只试了 `@warning_ignore`。"

/-! ## 成员 -/

behavior ClassMembers "类里可以写信号、枚举、常量、变量、函数、内部类、`pass` 和单独的字符串，变量和函数可以加 `static`，内部类不行。单独的字符串后面要换行，不能接 `;`。"
  shown by Members TextLine TextLineWrong TextInClass StaticClass
  open "只看了能否编译。"

behavior EnumWritten "枚举可以没有名字，也可以一项都没有。`{` 可以写在下一行，但不能缩进。一项可以叫 `None`。"
  shown by EnumBrace EnumBraceDeep EnumEmpty EnumNone
  open "`{` 前面隔着空行或注释的情形没有问。"

behavior FunctionBody "函数必须有函数体，`@abstract` 的函数必须没有，静态函数不能是 `@abstract`。函数体可以只有一个字符串，只有 `@warning_ignore_start(…)` 不行。`@abstract` 函数的参数也能写默认值。"
  shown by BodyMissing BodyAbstract BodyAbstractWrong BodyText BodyRegion AbstractDefault
  open "`@abstract` 函数的默认值有没有用，没有问。"

behavior Inferred "变量、常量和参数都可以用 `:=` 让 Godot 推断类型，`:` 与 `=` 之间可以有空格。写了类型就不能再用 `:=`。常量必须有值。"
  shown by Inferred InferredTyped ConstEmpty
  open "只看了能否编译，没有问推断出什么类型。"

behavior Parameters "有默认值的参数排在没有的后面，`...rest` 只能放在最后，不能有默认值。参数的冒号后面可以什么都不写，如 `func f(a :)`。函数名后面的 `(` 可以写在下一行，但不能缩进。信号的参数可以不写类型。调用时不能写参数名。"
  shown by ParamsOrder ParamsWrong ParamColonAlone ParenBelow ParenDeep SignalForms SignalUntyped CallNamed
  open "没有问信号的参数能不能有默认值。写参数名只试了内建函数 `max`。"

behavior TypesWritten "类型写成名字、内部类 `A.B`、`Array[int]` 或 `Dictionary[int, String]`，没有返回值写 `-> void`。"
  shown by TypeForms
  open "`Array` 里写内部类没有问。"

/-! ## 语句 -/

behavior StatementsWritten "赋值是语句，不能连写，也不能放进表达式。复合赋值有 `+=`、`-=`、`*=`、`/=`、`%=`、`**=`、`<<=`、`>>=`、`&=`、`|=`、`^=`，没有 `a++`。`assert` 必须有括号，里面一项或两项。`for` 只有一个变量，循环没有 `else`，`elif` 不能写在 `else` 后面。一个 `var` 只声明一个变量，函数里不能写 `static var`。`return` 后面换行就是不带值返回。"
  shown by Statements StatementsWrong ReturnBare Assignments
  open "没有问 `breakpoint`。"

behavior StatementNotes "函数里的语句前可以写 `@warning_ignore(…)`，在同一行或上一行都行，不能写 `@export`。它后面没有语句也不报错，写在 `if a:` 的同一行后面也不报错。"
  shown by StatementAnnotation StatementAnnotationWrong StatementAnnotationLoose
  open "别的注解只试了 `@export`。写在 `if a:` 的同一行后面时，下一行的语句算不算在这个 `if` 里，没有问。"

/-! ## 表达式 -/

behavior ValuesWritten "值可以写成字面量、名字、`self`、括号、节点路径、数组、字典和 lambda。`true`、`false`、`null` 是固定的值。"
  shown by Atoms Values
  open "只看了每种的一个例子。"

behavior SuperWritten "`super` 后面必须直接是 `(…)` 或 `.m(…)`，加了括号的 `(super.m)(a)` 不行。"
  shown by SuperForms SuperWrong
  open "不带参数的没有问。"

behavior DictionaryWritten "字典有 `{\"a\": 1}` 和 `{a = 1}` 两种写法，一个字典里不能混用。后一种的键写成名字或字符串，字符串可以带括号，得到的键是 `StringName`。关键字、数字和 `&\"a\"` 不能这样当键。"
  shown by Dictionaries DictionariesWrong DictionaryParen
  open "只试了单独写出来的字典，赋给带类型的变量时见另一条。"

behavior NodePaths "`$A/B`、`$\"A\"/B`、`%A` 是节点路径，每段是名字或字符串，前面可以加 `%`，斜杠两边可以有空格。前面有值时 `%` 是取余。节点路径后面的 `/` 和 `%` 总是当作路径继续读，所以 `$A/2` 报错。`..` 要写在引号里。"
  shown by Paths PathsWrong
  open "只看了能否编译，没有问找到的是哪个节点。"

behavior CallsWritten "只有名字和 `x.m` 后面能直接写 `(…)` 来调用，它们可以带括号，如 `(f)(1)`。函数的返回值、数组里的函数和 lambda 要用 `.call(…)`，写 `f()()` 报错。"
  shown by Calls CallsWrong
  open "只试了脚本自己的静态函数和字符串的 `length()`。"

/-! ## 运算符 -/

behavior OperatorOrder "运算符从先到后是：`.x`、`(…)`、`[…]`；`await`；`is`；`**`；负号、正号、`~`；`*`、`/`、`%`；`+`、`-`；`<<`、`>>`；`&`；`^`；`|`；比较；`in`；`not`；`and`；`or`；`a if c else b`；`as`。同级的从左算起，`2 ** 3 ** 2` 得 64，只有 `if else` 从右算起。`not` 和负号可以写在更紧的运算符右边，如 `1 == not a == b`，它们收进右边所有更紧的运算。"
  shown by EachTwo InOperand PowerFromLeft MinusOfVariable ConditionNoAs CastThenChoice CastThenCast CastThenIs CastThenOperator ChoiceInCondition AwaitTakesLinks AwaitBeforeOperator
  open "两个运算符连写问过 727 对，用整数和布尔值试。没有哪组值能看出先后的对子没有问，如两个 `&`。三个连写只问了中间是 `not` 或负号的 157 种。"

behavior MinusTouches "紧挨着数字的负号是这个数的一部分，所以 `-2 ** 2` 得 4，`2.0 ** -1 ** 2` 得 0.25。中间有空格，或后面是变量时，先算乘方：`- 2 ** 2` 和 `x` 为 2 时的 `-x ** 2` 都得 -4。"
  shown by MinusOfNumber MinusOfVariable
  open "只在 `**` 前看得出差别。前面紧接一个值时，如 `1 -2`，没有写成脚本。"

behavior TypeTakesRest "`as` 后面的点号算在类型里，所以 `1 as int.x` 去找 `int` 里面的类 `x`。`x as A()` 报错。要用转换后的值，先加括号。写了元素类型的容器例外，类型到 `]` 为止，`[1, 2] as Array[int].size()` 得 2。"
  shown by TypeTakesPoint CastNotCalled CastContainer
  open "只试了 `as`，没有试 `is`。"

/-! ## `match` 的模式 -/

behavior PatternValues "`match` 的分支可以写值、常量、`_` 和 `var x`，几个之间用逗号，后面可以加 `when` 条件。有 `var x` 时不能再用逗号写别的。值要在编译时就能算出来，`Vector2(1, 2)` 可以，`abs(randi())` 不行。`([1])` 和 `({})` 不算编译时的值，报错。"
  shown by PatternsOfOne PatternCall PatternCallValue PatternParen PatternBindTwo
  open "`when` 条件只试了两个。引擎类型只试了 `Vector2`。"

behavior PatternParts "`[1, ..]` 匹配数组，`{\"a\": 1}` 匹配字典，字典里可以只写键。`..` 表示其余的，在数组里必须放最后，在字典里可以放前面，不能单独作一个分支。模式后面不能再接点号、下标或运算符，不能写类型，`{a = 1}` 这种写法不行。"
  shown by PatternsOfList PatternsOfDictionary PatternsWrong PatternRestFirst
  open "模式套模式只试了 `_` 和 `var x`。"

end Basis.Lexical
