import Basis.EngineLexical
import Basis.EngineRanks

/-
第 1 章所依据的 Godot 规律：什么样的写法收，什么样的写法拒，以及先后怎样算。写法同 Behaviors.lean。`upstream` 查于 2026-12-24。
-/

namespace Basis.Lexical
open Order

/-! ## 文件与行 -/

behavior FileBytes "脚本文件是 UTF-8，开头可以有一个 BOM。有两个 BOM 或不是 UTF-8 时读不了。换行可以是 LF 或 CRLF，单独的 CR 只能写在注释和字符串里。最后一行可以没有换行，但这一行的括号里有 lambda 时报错，如缩进块里的 `print(func(): pass)`。"
  shown by FilePlain FileLatin FileBom FileTwoBoms CrLf CrAlone CrInComment CrInText NoBreakAtEnd NoBreakLambda
  open "不是 UTF-8 的只试了注释里的一个 Latin-1 字母。BOM 只在运行时用 `load()` 试过，没有在编辑器里试。最后一行没有换行时，以 `\\` 接上来的一行也会报错，见另一条。"
  upstream "劝阻。风格指南要 UTF-8、不要 BOM、用 LF。最后一行有 lambda 时报错是记下的缺陷，有 PR 在修。godot#96228、godot#100550、godot#125858"

behavior CommentToEnd "从 `#` 到行尾是注释，字符串里的 `#` 不算。"
  shown by Comments
  open "没有试写在 `\\` 后面的注释，见另一条。"
  upstream "写明。"

behavior DocLines "`##` 开头的注释进入文档。写在成员或它的注解上面、紧挨着的几行，或写在成员同一行后面的一条，说明这个成员。第一个成员前面、不紧挨着它的第一段说明整个文件。两处都写时，这个成员用同一行后面的，写在第一个成员上面的归了整个文件。写在注解和成员之间的不说明这个成员：第一个成员的归了整个文件，别的成员的不见了。"
  shown by DocAbove DocOfFile DocBetween DocBoth DocBothFirst
  open "只试了 `@export` 和变量，没有试函数、信号和内部类。`@tutorial` 这类标记没有试。看的是 `--doctool` 写出来的文档，没有看编辑器里的提示。"
  upstream "写明。手册说，说明要写在成员或它的注解上面，注解要紧挨着成员。写在两者之间的那一种没有提。"

behavior LinesInBrackets "圆括号、方括号、花括号里可以随意换行，行首的空白和注释都不管。例外有两个。类型 `Array[` 的方括号里不能换行，除非外面还有括号，如写在函数的参数表里。访问器的 `set(` 后面也不能换行。"
  shown by BracketLines MixedInBrackets BracketLinesType BracketLinesParam BracketLinesSet
  open "类型只试了变量、返回值和 `as` 后面的。"
  upstream "写明。风格指南推荐用括号换行。两个例外没有文档，也没有人提。"

behavior SlashJoins "行末的 `\\` 把下一行接上来，跳过中间的空行和注释行。`\\` 后面同一行里不能再有空格或注释。接成一行后不成立的写法照样报错，如 `if a: b() \\` 的下一行写 `else`。文件最后一行的 `\\` 不起作用，但缩进块里的这一行后面还有空行或注释时报错。`\\` 后面必须有换行。缩进块里用它接上来的一行是文件最后一行时，这一行后面也必须有换行。"
  shown by SlashThen SlashOver SlashFirst SlashLast SlashLastBlock SlashLastThen SlashNoBreak SlashNoBreakTop SlashWrong SlashInBrackets SlashElse MixedBehindSlash
  open "只在变量声明、`return`、数组和一行的 `if` 里试过。最后一行没有换行的，只试了缩进块里的 `return`。"
  upstream "写明。`\\` 后面写注释报错是有意的。风格指南更推荐用括号。godot#41654、proposals#15418"

behavior SemicolonSplits "语句之间、类的成员之间可以用 `;` 隔开写在一行，行末也可以有。连写几个 `;` 与一个相同。`if a: b(); c()` 里的 `c()` 属于 `if`，lambda 的同行函数体也这样。前面已经有一条语句或成员时，下一行还可以用 `;` 开头，它把两行接成一行：`if a: b()` 的下一行写 `; c()`，`c()` 也属于这个 `if`。"
  shown by Semicolon SemicolonLast SemicolonTwice SemicolonTwiceMembers SemicolonAlone SemicolonLine SemicolonBegins SemicolonBeginsBody SemicolonBody SemicolonBeforeIf SemicolonMembers SemicolonHead CompoundNotLast LambdaSemicolon
  open "跟在缩进块后面的 `;` 行没有试。一行里 `if` 前面已有几条语句时 `else` 怎么归，没有问。访问器和 `match` 的分支之间另有规律。"
  upstream "有争议。5.0 拟禁止 `if a: b(); c()` 这样在同行的块里写几条，4.x 可能先加警告。其余写明。godot#115319"

behavior NestsDeep "括号和缩进块套很多层也能编译，没有碰到上限。"
  shown by Deep DeepBlocks
  open "只试了 300 层括号和 90 层块。再深时编辑器会不会崩溃，没有问。"
  upstream "有测试。极长的表达式会让引擎崩溃，记作缺陷。godot#118937"

/-! ## 缩进与块 -/

behavior IndentBlocks "缩进只看有代码的行，空行和注释行不算。整个文件只用制表符或只用空格，混用报错。第一行顶格。同一块的各行对齐，每块缩进多少可以不同，退回时要与外面某一层对齐。"
  shown by BlankLines MixedInLine MixedInFile Spaces FirstLine AllLinesDeep BlockByDepth IndentAlone DedentWrong
  open "括号里以逗号或闭括号开头、结束 lambda 的那一行也受这条限制，见 lambda 的一条。"
  upstream "有测试。风格指南要用制表符。"

behavior BodyInLineOrBlock "`if`、`while`、`for`、`match` 分支、函数和 `get`、`set` 的冒号后面，可以在同一行接着写，也可以换行写成缩进块。块里不能只有注释，要写 `pass`。只写一个字符串也行，`if` 的块里还可以只写 `@warning_ignore_start(…)`。同一行里可以再写 `if`、`while`、`for` 或 `match`。"
  shown by Bodies EmptyBody BodyOther CompoundInLine
  open "只有字符串或只有 `@warning_ignore_start(…)` 的块，只在 `if` 里试过。函数只写后者时报错，见另一条。"
  upstream "有争议。只有同一行里再写一个 `if` 这一句：提案要先警告、再禁止。其余写明，风格指南劝阻同行写。proposals#6924、godot#115319"

behavior ElseTakes "`else` 和 `elif` 要另起一行，不能写在 `if a: b()` 的同一行后面，只有 lambda 的函数体里可以。一行里有几个 `if` 时，下一行的 `else` 归最靠后、还没有 `else` 的那个 `if`，不管缩进看上去像哪一个。lambda 里一行写完的 `if` 也一样，`else` 与 lambda 所在的语句对齐。"
  shown by ElseSameLine ElseOne ElseTwo LambdaElse LambdaElseDeeper LambdaElseBare LambdaElseInLine
  open "`elif` 只试了两个 `if` 能接的一种。lambda 里只试了一个 `if`。"
  upstream "有争议。没有文档，维护者承认容易误解。改动会破坏兼容，没有 PR。godot#115319、godot#90016"

behavior ClassOneLine "`class A: pass` 可以写在一行，冒号后面只有一项属于这个类。`;` 后面的一项归了外面的类，`static` 或注解后面的那一项也是，都不报错。`class A: static func y()` 的 `y` 在外面还成了普通方法，不能当静态函数调用。这一项是函数时，`;` 后面的仍是它的函数体。"
  shown by ClassInLine ClassFuncInLine ClassLineRest ClassLineStatic ClassLineBody
  open "注解只试了 `@export`。"
  upstream "有测试的只有写一项的。多出来的归了外面的类，没有人提到。godot#52905"

behavior MatchShape "`match x:` 的分支要另起一行写成缩进块，`x` 可以带括号。分支之间可以单独一行写 `pass`，后面不能有 `;`。分支前可以写 `@warning_ignore(…)`，别的注解不行，后面没有分支也不行。"
  shown by MatchStatement MatchInLine MatchBranches MatchPass MatchPassAmong MatchOther MatchNoteLast
  open "别的注解只试了 `@export` 和 `@warning_ignore_start`。"
  upstream "写明。单独一行的 `pass` 没有文档。"

/-! ## lambda -/

behavior LambdaForm "lambda 可以有名字、参数类型、默认值、`...rest` 和返回类型，必须有函数体，不能单独成一句，加了括号也不能。要直接调用，先用括号括起来再写 `.call()`。"
  shown by LambdaForms LambdaNoBody LambdaAlone LambdaWithin LambdaCallable
  open "名字起什么作用见 LambdaName。"
  upstream "写明。proposals#8857 要让有名字的 lambda 单独成句，没有定。"

behavior LambdaName "lambda 的名字不能拿来用：在它的函数体和参数默认值里写这个名字，找到的是外面的同名变量，外面没有就编译报错。"
  shown by LambdaNameOutside LambdaNameUnknown
  open "外面的同名成员没有问。"
  upstream "未查。"

behavior LambdaInLine "写在一行里的 lambda，函数体读到行尾，或读到外面的逗号、闭括号、冒号或 `else` 为止。在括号里也在行尾结束，下一行不能再接 `.size()`。函数体里自己的括号没有关上时，接着读下一行。行末的 `\\` 把下一行接进函数体。几条语句之间要写 `;`。漏写时，`var g = func(): a() b()` 不报错，但 `b()` 不在 lambda 里，建 `g` 时就执行了。在括号里漏写报错。函数体后面不能写点号或运算符，末尾的 `;` 后面不能紧接外面的逗号。"
  shown by LambdaToComma LambdaNoSeparator LambdaNoSeparatorBrackets LambdaToColon LambdaToAccessor LambdaNotBehind LambdaSemicolonLast LambdaLineInBrackets LambdaLineGoesOn LambdaInnerBrackets LambdaSlash LambdaSlashInBrackets
  open "冒号和 `else` 只在字典、三元表达式、`if`、`match` 和访问器前试过，最后一句只试了 `pass` 和 `return`。"
  upstream "有测试的是到逗号、闭括号和行尾为止。其余只是实现如此，漏写 `;` 也不报错没有人提到。proposals#5925 要自动返回最后一个值，没有定。"

behavior LambdaInBlock "lambda 的函数体可以换行写成缩进块，在括号里也按缩进读，只要比所在的语句深。一行写完的函数体，最后一句也可以是带缩进块的 `if` 或另一个 lambda。块在外面的逗号或闭括号前结束，它们可以写在最后一句后面，也可以另起一行。另起一行时，这一行要与外面的语句或块里的某一层对齐，或者比最后一句更深，在两者之间就报错。结束后不能在下一行接 `.bind(1)` 或 `if … else`。"
  shown by LambdaBlock LambdaBlockBelow LambdaInLambda LambdaEnds LambdaClose LambdaCloseTwo LambdaBetween LambdaGoesOn LambdaCommaDeep
  open "另起一行的只试了闭括号和逗号，缩进用空格试了五种。"
  upstream "在改。对齐的要求当作缺陷，有 PR 让闭括号和逗号不看缩进，改了只多收写法。godot#111575、godot#71109"

behavior LambdaMatchTail "lambda 的最后一句是 `match` 时，外面的逗号和闭括号不能写在最后一个分支后面，另起一行时也不能与分支对齐，要再退出来。"
  shown by LambdaMatchTail LambdaMatchClosed
  open "分支里只试了 `return`。"
  upstream "在改。引擎的成员提了 PR，让分支后面可以写逗号，没有管闭括号。godot#122043、godot#85278"

behavior LambdaThenAccessor "成员变量的值是 lambda 时，访问器 `: set = s` 可以写在下一行，lambda 写在一行里或写成缩进块都行。值是别的东西、lambda 加了括号，或者变量在函数里，都不能另起一行。"
  shown by LambdaSetter LambdaLineGetter ValueSetter LambdaLocalSetter
  open "别的值只试了一个整数。"
  upstream "只是实现如此。"

/-! ## 名字、数与字符串 -/

behavior NameLetters "名字由各种文字的字母、数字和 `_` 组成，不以数字开头。大小写不同，或看上去相同而编码不同，都是不同的名字。箭头、不换行空格、表情符号都不行。整个名字看上去像关键字时也报错，如用西里尔字母 `а` 写的 `аs`。能用的字符与 Unicode 18.0 里 `XID_Start` 和 `XID_Continue` 的一样多。"
  shown by Names NamesSameLook NameLetters NamesGoOn NamesRefused NameLikeWord NameLikeOther
  open "字符只数了个数，没有逐个比。引擎源码写明它的表由 Unicode 18.0 的这两项生成，另加 `_`。形似别的关键字的名字没有逐个试。"
  upstream "写明，手册引用了 Unicode 的标准。形似关键字的报错有测试。"

behavior WordsReserved "`if`、`class`、`signal` 等 32 个关键字不能当名字，`void`、`preload`、`yield`、`namespace`、`trait` 和单独的 `_` 也不行。`get`、`set`、`when`、`match` 可以，但语句不能以名字 `match` 开头，连 `match(1)` 这样的调用也不行。`async`、`pub`、`struct`、`interface`、`implements`、`None` 在 GDScript 里都是普通名字。类的成员还不能叫 `int`、`Node` 这类类型的名字，函数里的变量可以。"
  shown by Reserved ReservedMore ReservedElsewhere Contextual ContextualFunctions NameNone MatchName PatternWhenName NameTypeMember NameTypeLocal
  open "函数名、参数名、类名、常量名、枚举项和信号名只试了 `if` 一个词。"
  upstream "在改。有 PR 要加 `let`、`xor` 和 `struct`，加了以后它们不能再当名字。手册说 `match` 和 `when` 也不能，与实际不符。godot#111089、godot#76191、godot#90356"

behavior WordsAfterDot "点号后面和 `$A/if` 这种节点路径里可以用关键字，`true`、`false`、`null` 除外。节点路径里它们要写成 `$A/\"true\"`。"
  shown by AfterDot AfterDotValue InPath InPathValue
  open "点号后面只试了从字典里取值。"
  upstream "有测试。"

behavior WholeNumbers "整数写成十进制、`0x` 十六进制或 `0b` 二进制，前面的零不起作用。每个数字后面可以写一个 `_`，末尾也行。连写两个，或写在 `0x`、`0b`、小数点、`e` 后面，都报错。没有八进制的 `0o17`。"
  shown by WholeNumbers NumbersRefused UnderscoreLast
  open "前面的零只试了十进制。"
  upstream "写明。有人要求允许 `0x_F`，维护者为现状辩护。godot#102699"

behavior NumberTooLarge "写出来的整数太大时不报编译错误，换成别的数：十六进制和二进制得最大的整数 9223372036854775807，十进制得这个数或绕到另一头，如 `9223372036854775808` 得最小的负数。绕过去的什么也不提示，其余打印一条引擎错误，程序照常执行。紧挨着写的 `-0x8000000000000000` 正好是最小的整数，三种进制都写得出它。中间有空格时，先算右边的数，得 -9223372036854775807。小数太大得无穷大。"
  shown by LiteralLeast LiteralOver FloatOver
  open "十进制试了三个，`9223372036854775808` 和 `-9223372036854775809` 绕过去，20 位的得最大的整数。从哪里开始变成后一种，没有问。"
  upstream "只是实现如此，没有文档。有提案要改成编译错误，维护者没有表态。proposals#8546"

behavior WholeToFloat "写在要小数的位置上的整数变成小数，`var x: float = 1` 得 1.0，`-0` 得 0.0，不是 -0.0。没有恰好相等的小数时换成最近的一个，什么也不提示。`var x: float = 1 / 2` 先按整数算，得 0.0。"
  shown by LiteralToFloat LiteralInexact LiteralsWorkedOut
  open "只试了变量的初值。"
  upstream "没有查。"

behavior FloatSteps "有小数点或 `e` 的数是小数，小数点的一边可以不写数字。位数多或指数大的小数，读出来不一定是最接近的那个数，可能差最后一位，极小的数变成 0。小数点后的零也占位数，`0.0000000000000000271` 得到的是 `2e-17`。指数超出 32 位整数时结果没有道理：`1e4294967296` 得 1.0，`0e400` 得 NAN。"
  shown by Floats FloatNearest FloatZeros FloatExponent
  open "脚本里只有几个例子。另外每类随机试了五千个：不超过 12 位又没有指数的，全是最接近的数；17 位的有 1,344 个不是；指数在 30 以内的有 474 个不是；指数从 100 到 299 的有 2,684 个不是，其中 328 个差得更远或成了 0。"
  upstream "有争议。有 PR 修小数点后的零，改了以后数会不声不响地变准。其余误差有人报告，维护者不确定算不算缺陷。godot#123839、godot#124516"

behavior NumberEnds "数字后面不能紧接字母、其他文字的数字或音标，如 `1if`。有小数点的数和 `0x`、`0b` 开头的数后面也不能紧接一个点号。`1e3.y` 是取成员 `y`，与 `(1e3).y` 一样。`..` 是一个符号，紧挨着数字也切得出来，如 `1..`。"
  shown by NumberTouch NumberTouchOther NumberPoint NumberExponentPoint TwoPoints NumberThenPoints
  open "音标和其他文字的数字各试了一个。"
  upstream "只是实现如此，每种情形都有专门的报错。"

behavior TextForms "字符串用一对单引号或双引号，或两边各三个，都能直接跨行，里面的 CRLF 原样留下。引号前紧接 `&` 是 `StringName`，`^` 是 `NodePath`，`r` 是原样字符串，不能叠用。所以 `a &\"b\"` 里的 `&` 不是运算符，隔一个空格或加括号才是。里面不能直接写 11 个改变文字方向的字符，U+200E、U+200F、U+202A 到 U+202E、U+2066 到 U+2069，各种写法的字符串都一样，写成 `\\u202E` 可以。"
  shown by Texts TextLines Prefixes PrefixesTwo PrefixTouches PrefixUntyped PrefixApart TextDirection TextDirectionForms TextDirectionOther
  open "同类的 U+061C 可以直接写。别的看不见的字符没有逐个试。"
  upstream "写明。改变文字方向的字符报错没有文档。加 `f\"…\"` 的提案只多出写法。proposals#157"

behavior TextEscapes "`\\` 后面可以写 `a`、`b`、`f`、`n`、`r`、`t`、`v`、`\\`、引号、`u` 加四位或 `U` 加六位十六进制数，写别的报错。两个 UTF-16 半字符合成一个字，单独一半报错。不存在的字 `\\U110000` 和 `\\u0000` 不报错，都变成 U+FFFD。`\\` 后面直接换行时，两者都去掉，CRLF 留下一个 LF。后面是单独的 CR 时不报错，但会丢掉 CR 后面的一个字。"
  shown by Escapes EscapesRefused Halves HalfAlone EscapeOver EscapeZero SlashLf SlashCrLf SlashCr
  open "写错的只试了 `\\q`、`\\x41`、`\\0` 和位数不够的 `\\u12`。`StringName` 和 `NodePath` 里没有试。"
  upstream "写明转义表。不存在的字没有文档。有 PR 改 `\\` 后面单独的 CR。godot#125858"

behavior TextRaw "原样字符串 `r\"…\"` 保留每一个 `\\`。`\\\"` 里的引号不结束它，所以它不能以单个 `\\` 结尾，用单引号或三个引号时也一样。"
  shown by Raw RawEnd
  open "里面跨行的没有试。"
  upstream "写明。"

behavior SignsLongest "相连的符号先取最长的，如 `2**3`、`1<<2`。中间隔一个空格就是另外的符号，`a ** = 2` 报错。没有 `--` 和 `++` 这两个符号，所以 `5--3` 是 5 减负 3。不认识的符号、没有关上的引号、不成对的括号都报错。"
  shown by Longest SignsJoined SignsApart Unknown
  open "不认识的符号只试了反引号和 `1 ? 2 : 3`。`:=` 是例外，`: =` 也收，见类型推断的一条。"
  upstream "有测试。加 `?.`、`??` 和整除的提案只会让现在报错的写法有意思。godot#119774、proposals#1321、proposals#11998"

/-! ## 列表与访问器 -/

behavior CommaAtEnd "数组、字典、参数、实参和枚举的末尾可以多写一个逗号。`(1,)`、`a[0,]`、`Array[int,]`、`Dictionary[int, String,]` 不行，不在括号里的也不行，如 `match` 的分支 `1, 2,:` 和访问器 `get = a, set = b,`。"
  shown by Trailing TrailingRefused TrailingType TrailingOutside AccessorCommaLast
  open "模式 `[1, 2,]` 和注解的参数见别的几条。"
  upstream "写明。风格指南推荐在数组、字典、枚举末尾多写逗号。"

behavior Accessors "`get = a, set = b` 可以写在变量后面同一行，也可以另起一行写成缩进块，先后随意，两项之间必须有逗号，最后一项后面不能有。带函数体的 `get:` 和 `set(v):` 必须写在缩进块里，之间不能有逗号。两种写法不能混用。`;` 只能写在最后一项后面，或带函数体的一项的行末。"
  shown by AccessorForms AccessorsRead AccessorSemicolon AccessorBetween AccessorCommaLast AccessorMixed AccessorCommaBody AccessorsInLine
  open "只有一项时的写法只试了 `get`。"
  upstream "写明，也写明不能混用。`;` 和末尾的逗号没有文档。"

behavior GetIsType "只有成员变量有访问器。那里的 `var x: get` 和 `var x: set` 总是开启访问器，即使有一个类叫这个名字，后面没有 `=` 就报错。在函数里的变量、参数和常量后面，`get` 和 `set` 是类名。"
  shown by GetMember GetMemberAlone GetMemberAccessor GetMemberOther GetElsewhere
  open "信号的参数和返回类型没有试。"
  upstream "只是实现如此。"

/-! ## 类头与注解 -/

behavior FileHead "`class_name` 和 `extends` 写在文件开头，先后随意，各写一次，都可以不写，写在成员后面不行。写在同一行时，`class_name X extends Y` 不用隔开，反过来要写 `;`。它们前面可以有单独的字符串和 `@warning_ignore_start(…)`，两者中间只能有字符串，写 `@warning_ignore_start(…)` 报错。"
  shown by HeadForms HeadWrong HeadNotes HeadOneLine HeadRegion SemicolonHead
  open "`@warning_ignore_restore(…)` 没有单独试。"
  upstream "先后随意等写明。中间的字符串在改：4.8 起默认警告，5.0 拟禁止。godot#121833、proposals#15279"

behavior InnerClassHead "内部类的 `extends` 写在类名后面，或写成类里的第一项，只能写一次。写在类里时，前面不能有字符串、`@warning_ignore(…)` 和 `@warning_ignore_start(…)`。"
  shown by InnerHead InnerHeadWrong InnerHeadText InnerHeadNote InnerHeadRegion
  open "前面有注释的没有试。"
  upstream "写在类名后面是写明的，写成第一项有测试用到。"

behavior ExtendsPath "`extends \"res://a.gd\".Inner` 继承那个文件里的内部类，可以再往里写一层。"
  shown by BasePath
  open "只试了两层。"
  upstream "写明。4.8 起不能用这种写法继承自己文件里的类。godot#121171"

behavior FileNotes "`@tool`、`@icon` 和 `@static_unload` 说明整个文件，必须写在 `class_name` 和 `extends` 之前。`@abstract` 和 `@warning_ignore` 也可以写在那里，彼此先后随意，写在后面时说明后面的成员。文件开头的 `@abstract` 后面先遇到内部类时，归那个内部类，中间隔着 `@warning_ignore(…)`、`@warning_ignore_start(…)`、`@export_group(…)` 或字符串也一样，隔着 `@tool` 时归整个文件。文件里除了 `@warning_ignore(…)` 什么都没有也可以，写在文件末尾而前面有别的就不行。写了 `@export` 这类成员的注解以后，不能再写 `class_name` 或 `extends`。"
  shown by FileAnnotations FileAnnotationLate MemberAnnotationLate AbstractFile AbstractInner AbstractTwice WarningBeforeHead WarningBeforeHeadOver WarningAlone WarningLast WarningInHead MemberAnnotationHead
  open "先后只试了 `@warning_ignore` 在前的几种。文件开头的 `@abstract` 后面是函数时归谁，只看到连写两个时报错。`@warning_ignore` 写在文件开头管住哪些警告，没有问。"
  upstream "写明。隔着什么时 `@abstract` 归谁，没有文档。"

behavior Annotations "注解可以与它的声明同一行，也可以写在上面几行，中间可以有空行和注释，但要对齐。`@` 与名字之间不能有空格。注解的后面必须有声明，`pass` 不算，会越过它找下一个。`@warning_ignore` 必须有参数。参数末尾可以多写一个逗号。"
  shown by AnnotationLines AnnotationSpace AnnotationIndented AnnotationAlone AnnotationNoArguments AnnotationArguments NoteReaches NoteReachesOver
  open "只试了 `@export` 一类和 `@warning_ignore`。文件里只有 `@warning_ignore(…)` 时不算没有声明，见另一条。"
  upstream "写明。让注解不看缩进的提案，维护者不赞成。proposals#10131"

behavior NotesAlone "`@export_group(…)`、`@export_category(…)`、`@export_subgroup(…)` 和 `@warning_ignore_start(…)`、`@warning_ignore_restore(…)` 必须有参数，后面要换行，写 `;` 也不行。同一行前面可以有别的成员。它们和单独的字符串前面可以有 `@export`，这个 `@export` 归后面的下一个变量，后面没有成员时报错。"
  shown by AnnotationNoArguments RegionLine RegionForms RegionBehindOther NoteReaches NoteReachesOver NoteReachesNot NoteWithoutMember
  open "前面的注解只试了 `@export` 和 `@warning_ignore`。`@export_group` 分出来的组没有看。"
  upstream "在改。有 PR 允许后面写 `;`。中间的字符串 5.0 拟禁止。godot#54852、proposals#15279"

/-! ## 成员 -/

behavior ClassMembers "类里可以写信号、枚举、常量、变量、函数、内部类、`pass` 和单独的字符串，变量和函数可以加 `static`，内部类不行。单独的字符串后面要换行，不能接 `;`。"
  shown by Members TextLine TextLineWrong TextInClass StaticClass
  open "只看了能否编译。"
  upstream "有争议。单独的字符串 4.8 起默认警告，5.0 拟禁止。有人想把 `static` 改成注解，4.x 不会动。其余写明。godot#121833、proposals#15279、proposals#12639"

behavior EnumWritten "枚举可以没有名字，也可以一项都没有。`{` 可以写在下一行，中间可以有空行和注释，但不能缩进。没有写数值的项比上一项大一，第一项是 0。一项可以叫 `None`。"
  shown by EnumBrace EnumBraceDeep EnumEmpty EnumNone EnumNumbers
  open "数值只试了整数字面量。"
  upstream "有争议。5.0 的提案要把花括号换成缩进块，没有共识。现状写明。proposals#4278"

behavior FunctionBody "函数必须有函数体，`@abstract` 的函数必须没有，静态函数不能是 `@abstract`。函数体可以只有一个字符串，返回 `null`。只有 `@warning_ignore_start(…)` 不行，再加一个 `pass` 就行。`@abstract` 函数的参数也能写默认值，但它不起作用，不带参数的调用用的是子类里写的默认值。"
  shown by BodyMissing BodyAbstract BodyAbstractWrong BodyText BodyRegion BodyRegionPass AbstractDefault AbstractDefaultUsed
  open "子类没有写默认值的情形没有问。"
  upstream "写明抽象函数没有函数体。只有一个字符串的函数体，4.8 起默认警告。默认值的事没有文档。"

behavior Inferred "变量、常量和参数都可以用 `:=` 让 Godot 从初值推断类型，之后不能再放别的类型的值。只写 `=` 时变量没有类型。`:` 与 `=` 之间可以有空格。写了类型就不能再用 `:=`。常量必须有值。"
  shown by Inferred InferredHolds InferredNot InferredTyped ConstEmpty
  open "只试了从整数推断。"
  upstream "写明。中间的空格没有文档。"

behavior Parameters "有默认值的参数排在没有的后面，`...rest` 只能放在最后，不能有默认值，类型只能不写或写 `Array`，写 `Array[int]` 报错。参数的冒号后面可以什么都不写，如 `func f(a :)`，它收任何值。函数名后面的 `(` 可以写在下一行，但不能缩进。信号的参数可以不写类型，不能有默认值。调用时不能写参数名。"
  shown by ParamsOrder ParamsWrong RestTyped ParamColonAlone ParenBelow ParenDeep SignalForms SignalUntyped SignalDefault CallNamed
  open "`...rest` 的类型只试了 `Array[int]`。"
  upstream "写明。按名字传参的提案，引擎的成员说难免影响速度。`func f(a :)` 没有人提到。proposals#902"

behavior TypesWritten "类型写成名字、内部类 `A.B`、`Array[int]` 或 `Dictionary[int, String]`，方括号里可以写内部类，不能再套带类型的容器。没有返回值写 `-> void`。没有函数类型和 `int?`，类型不能加括号。"
  shown by TypeForms TypeInner TypeNested TypeFunction
  open "方括号里没有试枚举。"
  upstream "写明。提案只会多出写法：嵌套、可空、联合、函数类型。godot#107556、proposals#162、proposals#737、proposals#10807"

/-! ## 语句 -/

behavior StatementsWritten "赋值是语句，不能连写，也不能放进表达式。复合赋值有 `+=`、`-=`、`*=`、`/=`、`%=`、`**=`、`<<=`、`>>=`、`&=`、`|=`、`^=`，没有 `a++`。`assert` 必须有括号，里面一项或两项。`breakpoint` 是语句，不是值。`for` 只有一个变量，循环没有 `else`，`elif` 不能写在 `else` 后面。一个 `var` 只声明一个变量，函数里不能写 `static var`。`return` 后面换行就是不带值返回。"
  shown by Statements StatementsWrong Breakpoint BreakpointValue AssignmentGrouped ReturnBare Assignments
  open "`breakpoint` 只看了能否编译。"
  upstream "在改的只有两句，都只多出写法：`for k, v in d` 和 `if var x := f():` 各有 PR。其余写明。godot#121877、godot#98538"

behavior StatementNotes "函数里的语句前可以写 `@warning_ignore(…)`，在同一行或上一行都行，中间可以隔着 `@warning_ignore_start(…)`，不能写 `@export`。它管住后面遇到的第一条语句，那条语句已经在块外面时也算；直到函数结束都没有语句时报错。写在 `if a:`、`else:`、`while a:` 或 `for i in n:` 的同一行时，它自己就算这个块的内容，跟在它后面的语句不属于这个块，总会执行，而且不报错。在函数、lambda、访问器和 `match` 分支的同一行里这样写报错。"
  shown by StatementAnnotation StatementAnnotationWrong NoteNeeded NoteReachesStatement NoteReachesNext NoteReachesOut NoteAtEnd NoteInLine NoteInLineOther NoteInLineBranch
  open "别的注解只试了 `@export`。"
  upstream "有争议。同行的块里后面的语句跑到块外，维护者说可能算缺陷，早晚会改，没有 PR。其余有测试。godot#106764"

behavior NoteReach "`@warning_ignore(…)` 写在函数、内部类、`if`、`for`、`while`、`match` 或 `match` 分支的上一行时，管到它们那一行的末尾：写在同一行的块也算，换行写的缩进块不算，下一行的 `else` 也不算。写在变量和别的语句上面时，整条都算，里面的 lambda 写成缩进块也算。`@warning_ignore_start(…)` 从写它的地方管到 `@warning_ignore_restore(…)`，没有时到文件末尾。已经在管时再写一次开始，或没有在管时写结束，都报错。没有可管的警告时什么也不说。编译错误管不了。"
  shown by NoteAboveLine NoteAboveBlock NoteAboveElse NoteAboveLambda NoteRegion NoteRegionOver NoteRegionTwice NoteUnused NoteOfError
  open "只用一种警告试过，它在默认设置下当作错误。用 `\\` 接成一行的只管到第一行末尾，没有写成脚本。"
  upstream "有测试。主干上没有改。"

/-! ## 表达式 -/

behavior ValuesWritten "值可以写成字面量、名字、`self`、括号、节点路径、数组、字典和 lambda。`true`、`false`、`null` 是固定的值。"
  shown by Atoms Values
  open "只看了每种的一个例子。"
  upstream "写明。"

behavior SuperWritten "`super` 后面必须直接是 `(…)` 或 `.m(…)`，加了括号的 `(super.m)(a)` 不行。"
  shown by SuperForms SuperWrong
  open "不带参数的没有问。"
  upstream "写明。有提案让 `super.m` 能当函数值，没有定。proposals#15274"

behavior DictionaryWritten "字典有 `{\"a\": 1}` 和 `{a = 1}` 两种写法，一个字典里不能混用。后一种的键写成名字或字符串，可以带括号，得到的键是写出来的那几个字，不是变量 `a` 的值，类型是 `StringName`。`{a = 1}` 和 `{\"a\" = 1}` 相等。关键字、数字和 `&\"a\"` 不能这样当键。"
  shown by Dictionaries DictionariesWrong DictionaryParen DictionaryKeys
  open "只试了单独写出来的字典，赋给带类型的变量时见另一条。"
  upstream "写明，不许混用是定下来的。手册说键是字符串，与实际不符。proposals#11164 要让关键字当键，没有定。godot#44977"

behavior NodePaths "`$A/B`、`$\"A\"/B`、`%A` 是节点路径，每段是名字或字符串，前面可以加 `%`，斜杠两边可以有空格。`%A/B` 与 `$%A/B` 找到同一个节点。前面有值或闭括号时 `%` 和 `/` 是运算符。节点路径后面的 `/` 和 `%` 总是当作路径继续读，所以 `$A/2` 报错。`..` 要写在引号里。"
  shown by Paths PathNodes PathNodesOther PathOperator PathsWrong
  open "只在两层的场景里找过。以 `/root` 开头的只看了能否编译。"
  upstream "写明。有 PR 让 `$1` 能写，没有合并。godot#55088"

behavior CallsWritten "只有名字和 `x.m` 后面能直接写 `(…)` 来调用，它们可以带括号，如 `(f)(1)`。函数的返回值、数组里的函数和 lambda 要用 `.call(…)`，写 `f()()` 报错。调用单独成句时也可以带括号，没有返回值的也行。"
  shown by Calls CallsWrong CallsOfValues CallsGrouped
  open "没有返回值的只试了 `print_verbose`。"
  upstream "写明，也是有意的。godot#96895"

/-! ## 运算符 -/

behavior OperatorOrder "运算符从先到后是：`.x`、`(…)`、`[…]`；`await`；`is`；`**`；负号、正号、`~`；`*`、`/`、`%`；`+`、`-`；`<<`、`>>`；`&`；`^`；`|`；比较；`in`；`not`；`and`；`or`；`a if c else b`；`as`。同级的从左算起，`2 ** 3 ** 2` 得 64，只有 `if else` 从右算起，写在前面的几个（`not`、负号等）从里往外算。`not` 和负号可以写在更紧的运算符右边，如 `1 == not a == b`，它们收进右边所有更紧的运算。`await` 等的是后面整串 `.x`、`(…)`、`[…]` 的结果，等完再算别的。那不是信号也不是协程时，不用等。"
  shown by EachTwo EachTwoStops InBefore PrefixBeforeIs InOperand InOperandStops PrefixPrefix PowerFromLeft MinusOfVariable ConditionNoAs LastNoAs CastThenChoice CastThenCast CastThenIs CastThenOperator ChoiceInCondition ChoiceFromRight AwaitTakesLinks AwaitGrouped AwaitOther AwaitPower AwaitValue
  open "问过 730 对连写：359 对的两种算法都有值；371 对有一种算法在运行时报错，另一种不报。`in` 后面接 `*`、`-` 这类算出数的运算符，以及负号后面接 `is` 时，两种算法都报错，看的是报错里说这个运算符算的是什么。还有 29 对两种算法总是相等，如两个 `&`，看不出先后。三个连写、中间是 `not` 或负号一类的问过 337 种。`await` 后面的运算符只试了 `**`、`+` 和 `not`。"
  upstream "有争议的只有 `**` 从左算：维护者说不是有意的，5.0 以前不会改。整张表写明。godot#88902"

behavior MinusTouches "负号紧挨着数字，前面又不是一个值时，它是这个数的一部分。所以 `-2 ** 2` 得 4，`2.0 ** -1 ** 2` 得 0.25，`-1 is int` 是 `true`。`1 -2 ** 2` 是减法，得 -3。负号后面是空格、变量或 `.5` 这样以点号开头的数时，先算乘方：`- 2 ** 2` 和 `x` 为 2 时的 `-x ** 2` 都得 -4，`-.5 ** 2` 得 -0.25。`when`、`match` 和点号后面的关键字不算值，所以变量叫 `when` 时 `when-2` 报错，`when - 2` 可以。"
  shown by MinusOfNumber MinusOfPoint MinusOfVariable MinusIs MinusBehindWord MinusBehindName
  open "点号后面的关键字只试了 `if`。"
  upstream "在改。成员的 PR 要去掉这一条，4.x 里就可能让 `-2 ** 2` 变成 -4，不报错也不警告。godot#115630"

behavior TypeTakesRest "`as` 和 `is` 后面的点号算在类型里，所以 `1 as int.x` 去找 `int` 里面的类 `x`。类型后面写 `()` 报错。要用转换后的值，先加括号。写了元素类型的容器例外，类型到 `]` 为止，`[1, 2] as Array[int].size()` 得 2。"
  shown by TypeTakesPoint CastNotCalled CastContainer
  open "例外只试了 `as Array[int]`。"
  upstream "只是实现如此。`as` 最后算是写明的。"

/-! ## `match` 的模式 -/

behavior PatternValues "`match` 的分支可以写值、常量、变量、`a.b`、`_` 和 `var x`，几个之间用逗号，后面可以加 `when` 条件。有 `var x` 时不能再用逗号写别的。变量和 `a.b` 每次匹配时现取，`a` 必须是名字，`self.x` 和 `f().x` 不行。其余的值要在编译时就能算出来，`Vector2(1, 2)` 可以，`n + 0`、`d[\"a\"]`、`abs(n)` 不行。`([1])` 和 `({})` 不算编译时的值，报错。"
  shown by PatternsOfOne PatternsOfOneNot PatternNames PatternWhenName PatternSelf PatternCall PatternCallParts PatternCallValue PatternParen PatternParenDictionary PatternBindTwo
  open "引擎类型只试了 `Vector2`。"
  upstream "写明。只收常量是本意，为照顾 3.x 才放开变量和 `a.b`。godot#66999"

behavior KeysWrittenTwice "一个字典里写了两个相同的常量键时，编译报错。算式、有名字的常量和引擎的枚举值都算常量，有名字的常量数组也算。`\"a\"` 与 `&\"a\"`、`0.0` 与 `-0.0`、两个 `NAN` 算相同，`1` 与 `1.0` 不算。键里有变量，或键是直接写出来的 `[1]` 时不查，后写的值留下。`Dictionary[float, String]` 里的 `1` 与 `1.0` 也不查，放进去以后是同一个键，只留下后一项。"
  shown by KeyTwice KeyTwiceNamed KeyTwiceList KeyTwiceVariable KeyTwiceRounded KeysApart
  open "类名和 `preload` 作键时在 4.8 实跑过，写重了也报错。报错的文字里有对象的编号，没有放进脚本。"
  upstream "引擎自己的测试里有这个报错（`dictionary_duplicate_key.gd`、`dictionary_string_stringname_equivalent.gd`）。"

behavior PatternParts "`[1, 2]` 匹配数组，`{\"a\": 1}` 匹配字典，字典里可以只写键，项数要相同。`..` 表示其余的，写在最后，也不能单独作一个分支。字典里 `..` 后面还可以写只有键的项，但它们只算进项数，不检查有没有这个键：`{.., \"a\"}` 也匹配 `{\"b\": 2}`。模式可以套模式。模式后面不能再接点号、下标或运算符，不能写类型，`{a = 1}` 这种写法不行。"
  shown by PatternsOfList PatternsOfListNot PatternsOfDictionary PatternsOfDictionaryNot PatternsNested PatternsWrong PatternRestFirst PatternRestLast
  open "套的只试了数组和字典各一层。"
  upstream "写明，手册里 `..` 都是最后一项。`..` 后面的键没有人检查，没有人提到。"

end Basis.Lexical
