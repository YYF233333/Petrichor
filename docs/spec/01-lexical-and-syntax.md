# 第 1 章　词法与句法

本章规定 `.pet` 源文件的字符编码、缩进分块、词法切分、完整句法产生式、运算符结合优先级以及模式匹配句法。

---

## 1.1 源文件编码与行结构

1. **编码与换行**：`.pet` 源文件采用 UTF-8 编码，允许文件开头出现单个 UTF-8 BOM。换行符支持 `LF`（`\n`）与 `CRLF`（`\r\n`），注释与字符串之外单独的 `CR` 报编译错误。
2. **注释与文档注释**：字符串字面量之外，从 `#` 到行尾为注释。以 `##` 起头的注释是文档注释，`###` 也算。紧贴在声明或其注解上方的一段，或写在声明同一行之后的一条，说明这项声明。两处都写时用同一行之后的。第一个成员之前、不紧贴它的第一段说明文件类。
3. **显式与隐式续行**：
   - 成对的圆括号 `()`、方括号 `[]`、花括号 `{}` 内部忽略普通换行，直到对应闭括号为止（多行 lambda 体内除外，见 §1.2）。
   - 括号外，显式续行的反斜杠 `\` 后须紧跟换行符，中间不得有空白或注释。跳过空行、纯空白行和纯注释行，将下一有效行并入当前逻辑行。没有下一有效行时不起作用，合并后不合语法时报编译错误。括号内也可以写这样的 `\`，不起作用；例外是紧跟在 lambda 函数体后面的，它仍把下一行接进函数体（§1.2 第 4 项）。
4. **分号分隔**：同一逻辑行内的多条语句可用 `;` 分隔，只有最后一条可以是复合语句，行末可选尾随 `;`。连写的几个 `;` 与一个相同。类、结构体与接口的成员之间同样可用 `;` 分隔。同行函数体一直读到行尾，其中的 `;` 分隔的是体内的语句。访问器块内，命名访问器 `get = f` 与 `set = f` 可以写在同一行，用 `,` 分隔。内联的 `get:` 与 `set(v):` 各写一行，之间没有 `,`。块内的 `;` 只能写在行末。
5. **嵌套上限**：语句、表达式、类型、模式与内部类一层套一层，最多 256 层；一个类型末尾最多 255 个 `?`。超出时报编译错误。层数这样数：
   - 最外面的是第一层，直接写在它里面的是下一层。一个 `if` 的各个 `elif` 与 `else` 是同一层。
   - 表达式后面每接一段 `.`、`(...)`、`[...]`、`?`、`is` 或 `as`，前面的整段就深一层，所以 `x.y.z` 里的 `x` 比整个表达式深两层。
   - 其余左结合的同级运算连写不加深，如 `a + b - c` 的三个数在同一层。条件表达式的 `else` 后面又是条件表达式时，后一个深一层。

---

## 1.2 缩进与块定界

1. **缩进字符一致性**：空行、纯空白行与纯注释行不参与缩进计算；显式续行和括号内续行中用于对齐的空白也不参与缩进比较，以外层闭括号或外层实参分隔逗号开头、结束多行 lambda 的行同样如此。同一源文件的所有有效缩进行必须**只用空格**或**只用制表符（Tab）**，混用报编译错误。
2. **块进出记号**：
   - 首个有效逻辑行从缩进基准 `0` 开始。
   - 逻辑行结束时发出行尾分隔（`NEWLINE`）。在下一有效逻辑行的首词之前，比较其缩进宽度与当前栈顶层：
     - 宽度增加：发出一次 `INDENT`（仅在语法要求开启缩进块的冒号 `:` 之后合法，否则报编译错误）；
     - 宽度减少：逐层发出 `DEDENT`，目标宽度必须精确匹配栈中某个既有缩进层，否则报编译错误；
     - 文件末尾：自动补齐末行 `NEWLINE`，并逐层发出 `DEDENT` 退出全部已打开的块。
3. **单行体与缩进体**：
   - 函数与控制流语句（`if`、`elif`、`else`、`while`、`for`、`match` 分支、内联 `get`/`set`）的 `:` 后，可接同行语句序列（§1.1 第 4 项），或换行后接非空缩进块；空体必须显式写 `pass`。同行体的最后一条可以是复合语句，如 `if a: if b: c()`。
   - 同行体以 `if` 语句结尾时，下一行的 `elif` 或 `else` 只有一个 `if` 能接，就归这个 `if`。例如 `else: if b: c()` 的下一行写 `else: d()`，外层已经有了 `else`，所以归 `if b`。有两个以上的 `if` 能接时报编译错误，须改写成缩进块。例如 `if a: if b: c()` 的下一行写 `else: d()` 就是错误：看缩进它像外层 `if a` 的，GDScript 却归给里层的 `if b`。
   - `class`、`struct`、`interface` 的 `:` 后接换行后的缩进块，或在同一行接一项成员，如 `class A: pass`。同一行的这一项不能带注解或 `static`，后面也不能再有别的。
   - `match` 的分支列表以及多行访问器列表必须使用换行后的缩进块。
4. **Lambda 的同行与多行定界**：
   - 同行 `[async] func [id](...) [-> T]: stmt_line` 的函数体读到**本行行尾、外层实参分隔逗号 `,` 或外层闭括号 `)` / `]` / `}`** 为止。外层处于忽略普通换行的括号内时，也在本行行尾结束。
     - 函数体里打开的括号未闭合时，其中的换行、逗号和闭括号都不结束函数体。括号跨行时，“本行”是它闭合的那一行。
     - 行末的 `\` 按 §1.1 第 3 项接上下一有效行，“本行”到续接的末尾为止，中间跳过的空行和注释行不影响结果。例如 `var x = func(): return y \` 的下一行写 `.call()`，`.call()` 属于函数体。
     - 函数体末尾的复合语句或 lambda 可以在下一行开缩进块，括号内外相同，缩进基准同下面的多行 lambda。例如 `var x = func(): if a:` 换行后写缩进块。这个块结束时，同行函数体也结束。
     - 函数体以 `if` 语句结尾时，下一行的 `elif` 与 `else` 按本节第 3 项归属，括号内也一样。
   - 多行 `[async] func [id](...) [-> T]:` 表达式以**所在语句首行**的有效缩进作为临时外层基准，体内新开启的缩进块在此基准上加深，并在体内重新启用正常换行与缩进规则（仅体内新打开的括号抑制换行）。
   - 当后续行回退到该临时基准或更浅层，或在未闭合内层括号外遇到外层闭括号 `)` / `]` / `}` 或外层实参分隔逗号 `,` 时，结束该多行 lambda 并恢复外层缩进基准与括号状态。
   - 逗号的归属由句法位置决定。`match` 分支头 `1, 2:` 中的逗号分隔模式，不结束 lambda。若逗号分隔外层实参，即使末条语句在更深的缩进块内，也在此结束 lambda。
   - 多行 lambda 在括号内结束后，外层表达式可以接着写，如 `[func():` 的缩进块之后一行写 `.bind(1)]`。
   - 多行 lambda 在括号外结束后，它所在的语句随之结束。只有成员变量还可以在下一行接访问器，如 `var x = func():` 的缩进块之后一行写 `: get = f`。

---

## 1.3 词法记号（Tokens）

字符串与注释以外，空格与制表符分隔记号。切词遵循**最长匹配（Maximal Munch）**原则；所有记号与语法节点均保留源文件版本与源码区间。

### 1.3.1 标识符与关键字
- **标识符**：以字母或下划线 `_` 开头，后续可接字母、数字与下划线。各种文字的字母和数字都可以用，如 `größe`、`名前`：开头的字符须有 Unicode 18.0 的 `XID_Start` 属性，后续的须有 `XID_Continue`。箭头 `→`、不换行空格等其他字符不能用。标识符按码点精确比较，不做大小写折叠或 Unicode 归一化。
- **硬保留字**（不可作为普通标识符声明或裸名引用，但**允许出现在点号 `.` 之后作为成员名**，或出现在节点路径段中）：
  ```text
  and       as        assert    await     break     breakpoint
  class     class_name const    continue  elif      else
  enum      extends   false     for       func      if
  in        is        not       null      or        pass
  return    self      signal    static    super     true
  var       while
  ```
- **特殊保留名**：
  - `None`：空值字面量名，禁止作为任何可通过裸名访问的声明名。
  - `_`：在模式匹配中作为通配符。
- **上下文关键字**（仅在开启对应语法构造的特定位置具有关键字含义，其余位置按普通标识符解析）：
  ```text
  async     get       implements interface match
  pub       set       struct     when
  ```
  *例*：`async func` 开启异步函数声明或异步 lambda，而 `async.x` 中的 `async` 按变量名解析；行首 `match e:` 后接缩进分支块时为模式匹配语句，`match(x)` 则按函数调用解析。

### 1.3.2 字面量

| 类别 | 词法规则与静态类型 |
|---|---|
| 布尔字面量 | `true`、`false`，类型为 `bool` |
| 空字面量 | `None`、`null`（两者语义等价），无独立内在类型，依目标类型解释为最外层 `Option` 的空分支或 `Variant` 的 `NIL`（见 §3.1、§3.2） |
| 整数字面量 | 十进制数字串、`0b`/`0B` 二进制串、`0x`/`0X` 十六进制串，类型为 64 位有符号 `int`。每个数字后面可以写一个下划线 `_`，如 `1_000`、`1_`，不能连写两个。上限为 `2^63 - 1`，三种进制都是，超过时报编译错误。例外是 `2^63` 可以紧跟在一元负号后面，得最小的 `int`，三种进制都可以，如 `-9223372036854775808` 与 `-0x8000000000000000` |
| 浮点字面量 | 含小数点（两侧至少一侧有数字，如 `.5`、`1.`）或指数部分（`e`/`E` 后接可选 `+`/`-` 与十进制数字）的十进制数，类型为 IEEE 754 binary64 `float`。`_` 的写法与整数相同。按最近可表示值（中点取偶）舍入，上溢得 `INF` |
| 字符串与名称/路径字面量 | 单引号 `'...'`、双引号 `"..."` 及三引号 `'''...'''`、`"""..."""` 均为 `String`，均允许直接跨行并保留原文换行。里面不能直接写改变文字方向的字符（U+200E、U+200F、U+202A 至 U+202E、U+2066 至 U+2069），违者报编译错误，须写成转义，如 `"\u202E"`。引号（单引、双引及各自三引号）前紧接前缀（不可叠用）：`&` 为 `StringName`；`^` 为 `NodePath`；`r` 为原样 `String` |

- **数字与点号边界**：十进制数字后的 `.` 若不紧接第二个 `.`，归入浮点字面量；若紧接 `..`，则切分为整数字面量与 `..`（如 `1..` 切为 `1` 与 `..`）。数字字面量后不得紧接标识符起始字符（`1.x` 是词法错误，须写 `(1).x`）。
  - 带小数点的数和带 `0x`、`0b` 前缀的数后面也不能紧接 `.`，`1.5.y` 与 `0xFF.y` 是词法错误。
  - 有指数而没有小数点的数后面，`.` 是成员访问，如 `1e3.y`。
- **字符串转义**：
  - 普通字符串、名称与路径字面量支持 `\a`、`\b`、`\f`、`\n`、`\r`、`\t`、`\v`、`\\`、`\"`、`\'`、`\uXXXX`（4 位十六进制）与 `\UXXXXXX`（6 位十六进制）。转义值必须构成合法 Unicode 标量值（成对的 UTF-16 代理项转义自动合并为一个标量，两半各自可用 4 位或 6 位写法；孤立代理项或超界值报编译错误）。`\u0000` 与 `\U000000` 也报编译错误，Godot 的字符串装不下这个字符。反斜杠紧接 `LF` 时两者均不入值；反斜杠紧接 `CRLF` 时消费反斜杠与 `CR`、保留一个 `LF`。
  - 原样字符串（`r` 前缀）不做转义替换，**所有反斜杠均原样保留入字符串值**；词法扫描遇到反斜杠后紧随与起始定界符同种的引号字符或另一个反斜杠（如双引串中的 `\"`、`\\`）时，该紧随字符作为普通正文字符一并保留入值而不结束字符串（如 `len(r"a\"b") == 4`、`len(r"a\\") == 3`；原样字符串不能以奇数个连续反斜杠紧贴闭合引号结尾）。
- **运算符与前缀歧义**：二元按位与 `&`、按位异或 `^` 右侧若为引号字面量，必须以空白或括号隔开，否则紧贴引号的 `&` / `^` 优先按字面量前缀切分。

### 1.3.3 标点与运算符
多字符符号优先于单字符符号识别：
- **多字符符号**：
  ```text
  ...   ..    **=   <<=   >>=   **    <<    >>    :=    ->
  ==    !=    <=    >=    +=    -=    *=    /=    %=    &=
  ^=    |=    &&    ||
  ```
- **单字符符号**：
  `( ) [ ] { } , ; : . @ $ ? ! ~ + - * / % & ^ | = < >`

无法归入任何记号的字符、未闭合引号、不配对括号均报编译错误。

---

## 1.4 句法产生式

以下产生式中，`[ X ]` 表示可选，`{ X }` 表示零次或多次重复，`"..."` 为终结符字面量，`block(X)` 表示换行后缩进一层的非空 `X` 序列。圆括号实参表、形参表、容器字面量、枚举项、类型参数表、类型实参表等逗号分隔列表均允许尾逗号（单个括号表达式 `(e)` 与单个下标 `[e]` 不允许尾逗号）。括号外的逗号分隔列表不允许尾逗号，访问器块内除外。产生式里不写行尾：复合语句的每个子句和每条语句到行尾或 `;` 为止，`elif` 与 `else` 另起一行；注解与它的声明、语句或 `match` 分支可以分在两行。

### 1.4.1 文件与声明

```ebnf
file             = { annotation | note } file_head { member } ;
file_head        = ( [ global_name { note } ] [ base { note } ] | base { note } global_name { note } )
                   [ interfaces ] ;
global_name      = "class_name" id [ type_params ] ;
head             = [ base ] [ interfaces ] ;
base             = "extends" ( type_path | string_lit { "." member_name [ type_args ] } ) ;
interfaces       = "implements" type { "," type } ;
note             = string_lit | warning_range_directive ;
type_params      = "[" type_param { "," type_param } [ "," ] "]" ;
type_param       = id [ ":" type_path { "&" type_path } ] ;

member           = { annotation } [ "pub" ]
                   ( storage_or_func | const_decl | enum_decl | signal_decl
                   | class_decl | struct_decl | interface_decl )
                 | { annotation } warning_range_directive
                 | { annotation } export_group
                 | "pass"
                 | string_lit ;

struct_member    = { annotation } ( var_decl | [ "static" ] func_decl )
                 | { annotation } warning_range_directive
                 | "pass"
                 | string_lit ;

interface_member = { annotation } ( "var" id ":" type | func_decl | signal_decl )
                 | { annotation } warning_range_directive
                 | "pass" ;

storage_or_func  = [ "static" ] ( var_decl [ ":" accessors ] | func_decl ) ;
func_decl        = [ "async" ] "func" id [ type_params ] signature [ ":" suite ] ;
lambda_expr      = [ "async" ] "func" [ id ] signature ":" suite ;
signature        = "(" [ param_list ] ")" [ "->" type ] ;
param_list       = param { "," param } [ "," ] ;
param            = [ "..." ] id [ ":" [ type ] ] [ ( "=" | ":=" ) ( expr | "..." ) ] ;

var_decl         = "var" id [ ":" type ] [ ( "=" | ":=" ) expr ] ;
const_decl       = "const" id [ ":" type ] ( "=" | ":=" ) expr ;
signal_decl      = "signal" id [ "(" [ field_list ] ")" ] ;

class_decl       = "class" id [ type_params ] head ":" ( block( base | interfaces | member ) | member ) ;
struct_decl      = "struct" id [ type_params ] ":" ( block(struct_member) | struct_member ) ;
interface_decl   = "interface" id [ type_params ] [ "extends" type { "," type } ]
                   ":" ( block(interface_member) | interface_member ) ;
enum_decl        = "enum" [ id [ type_params ] ] "{" [ enum_case { "," enum_case } [ "," ] ] "}" ;
enum_case        = id [ "=" expr | "(" field_list ")" ] ;
field_list       = field { "," field } [ "," ] ;
field            = id ":" type ;

accessors        = named_acc { "," named_acc }
                 | block( named_acc { "," named_acc } [ "," ] | "get" [ "(" ")" ] ":" suite
                        | "set" "(" id ")" ":" suite ) ;
named_acc        = ( "get" | "set" ) "=" id ;

annotation       = "@" id [ "(" [ annotation_arg { "," annotation_arg } [ "," ] ] ")" ] ;
export_group     = "@" ( "export_category" | "export_group" | "export_subgroup" )
                   "(" [ annotation_arg { "," annotation_arg } [ "," ] ] ")" ;
warning_range_directive
                 = "@" ( "warning_ignore_start" | "warning_ignore_restore" )
                   "(" [ annotation_arg { "," annotation_arg } [ "," ] ] ")" ;
annotation_arg   = type | expr ;
type_path        = id [ type_args ] { "." member_name [ type_args ] } ;
type_args        = "[" type_list "]" ;
member_name      = id | reserved_word ;
```

语法约束细则：
1. **类头排列与首部注解归属**
   - 文件头的 `class_name`、`extends`、`implements` 可分布在多行，各自最多出现一次。`class_name` 与 `extends` 行序可互换。它们的前后和中间可以有字符串注释与警告指令（`note`）。内部类（`class`）可将 `extends` 与 `implements` 写在类头或类块最开头，写在类块开头时，前面同样可以有字符串注释与警告指令。
   - 文件起始处的 `@tool`、`@icon`、`@static_unload`、`@parent`、`@owner` 归属文件类头。
   - 文件起始处的 `@abstract` 只看后面的下一项，略过换行、注释、`note`、`export_group` 与 `@warning_ignore(...)`，遇到其他注解即停。下一项是 `[pub] [static] [async] func` 时归属该方法，是 `[pub] class` 时归属该内部类，其余情况归属文件类。例如文件以 `@abstract @abstract func f()` 开头时，前者标文件类，后者标方法。确定归属后按 §2.5 检查适用位置。
   - 其余非类头注解归属紧随其后的首项成员声明。文件头到第一条这样的注解（如 `@export`）为止。其后的 `@abstract` 归属成员，其后的 `class_name`、`extends`、`implements` 报编译错误。`@warning_ignore(...)` 例外：它与后面的 `class_name`、`extends`、`implements` 或文件末尾之间只有归属文件类头的注解与 `note` 时，它也归属文件类头。
   - 警告指令与 `export_group` 前可以有注解，归属它们之后的第一项声明，后面没有声明时报编译错误。两者之后都须换行。`@warning_ignore` 与警告指令至少有一个实参。
   - `@parent` 与 `@owner` 的实参是类型，其余注解的实参是表达式。
2. **块内成员种类**：
   - 类体（文件顶层与内部 `class`）允许上述全部 `member`；普通字符串字面量单独作为一项时视作注释，它后面须换行：`var x; "doc"` 合法，`"doc"; var y` 报编译错误。`pass` 可以写在任何类体或结构体里，什么也不做。空的类体须写它，块内只写 `extends` 或 `implements` 的内部类不算空。
   - `enum` 的 `{` 与函数声明的 `(` 可以写在下一行。
   - `struct` 块内仅允许非静态字段（`var id [: T] [= e]`，无访问器）、同步或异步方法（含 `static` 方法）、文档字符串、警告指令或 `pass`。
   - `interface` 块内仅允许无初值属性要求（`[@readonly] var id: T`）、无体方法要求（`[async] func id(...) [-> T]`，无冒号与函数体）及信号要求（`signal id(...)`），或 `pass`。
   - 类的成员变量 `var x:` 之后的 `get` 与 `set` 紧接 `=` 时开启访问器，否则是类型名，如 `var x: get`。只有类的成员变量有访问器，所以别处的 `get` 都是类型名，如函数里的 `var x: get = f`。
   - 无函数体的方法仅允许出现在 `interface` 要求或标有 `@abstract` 的实例方法上；其余函数必须带 `:` 与函数体（仅含警告指令不算有函数体；仅含字符串字面量算，这样的函数什么也不做）。
3. **形参修饰**：
   - `:=` 仅允许在省略显式类型 `: type` 时使用（`var x := e`、`const C := e`、形参 `x := 0`）。`:` 与 `=` 之间可以有空白，`var x: = e` 与 `var x := e` 含义相同。形参的 `:` 后面既没有类型也没有 `=` 时，与不写 `:` 相同，如 `func f(a :)`。
   - 接口要求和抽象方法均无函数体。可省形参用 `x: T = ...` 声明，须写出类型，不得给出具体默认表达式。有体函数的可省形参必须给出默认表达式，不得写 `...`。
   - 函数/方法/lambda 形参表与函数类型形参表中，**所有必需固定参数必须排在可省固定参数（带默认表达式或 `= ...`）之前**；变长尾参数 `...xs: Array[T]` 或 `...xs: Array` 只能作为最后一项，且不得附默认表达式或 `= ...`。
4. **类型句法**：
   ```ebnf
   type            = ( type_path | "(" type ")" ) { "?" }
                   | [ "async" ] "func" "(" [ func_param_types ] ")" [ "->" type ] ;
   type_list       = type { "," type } [ "," ] ;
   func_param_types= func_param_type { "," func_param_type } [ "," ] ;
   func_param_type = [ "..." ] type [ "=" "..." ] ;
   ```
   - 函数类型省略 `-> type` 等价于 `-> void`。
   - 后缀 `?` 紧绑右侧：`func() -> int?` 表示返回 `int?` 的不可空函数；可空函数类型写作 `(func() -> int)?`。
   - 类型路径的每一段都可带类型实参，如 `Cache[int, String].Entry`。
5. **类型参数表**（语义见 §2.7）：
   - 类型参数表紧跟在声明的名字后面，如 `func first[T](items: Array[T]) -> T?`、`class_name Cache[K, V]`。
   - 约束写在类型参数名后的 `:` 之后，多个约束以 `&` 连接，如 `[T: Node & Damageable]`。这里的 `&` 只作分隔，不是按位与。
   - 基类的类型实参写在路径后，如 `extends Pool[Bullet]`。路径字符串后面可以接内部类的名字，写法与类型路径的后几段相同，如 `extends "res://shapes.pet".Circle`。路径字符串 `extends "res://…"` 本身不带类型实参，它指向泛型文件类时缺类型实参，按 §2.7.2 第 2 项报编译错误。泛型文件类必有 `class_name`，改用名字写全。

### 1.4.2 语句与表达式

```ebnf
stmt      = stmt_line | { annotation } warning_range_directive ;
stmt_line = { { annotation } simple_stmt ";" } { annotation } ( simple_stmt [ ";" ] | compound_stmt ) ;
simple_stmt = var_decl
            | const_decl
            | expr [ assign_op expr ]
            | "return" [ expr ]
            | "break"
            | "continue"
            | "assert" "(" expr [ "," expr ] [ "," ] ")"
            | "breakpoint"
            | "pass" ;
assign_op   = "=" | "+=" | "-=" | "*=" | "/=" | "%=" | "**="
            | "&=" | "|=" | "^=" | "<<=" | ">>=" ;

compound_stmt = "if" expr ":" suite { "elif" expr ":" suite } [ "else" ":" suite ]
              | "while" expr ":" suite
              | "for" id [ ":" type ] "in" expr ":" suite
              | "match" expr ":" block( { annotation } match_branch | "pass" ) ;
match_branch  = pattern { "," pattern } [ "when" expr ] ":" suite ;
suite         = stmt_line | block(stmt) ;
```
（语句与 `match` 分支前的 `annotation` 仅允许 `@warning_ignore(...)`，归属它后面的第一条语句或第一个分支，与语句之间可以隔着警告指令。同行体与 lambda 的同行函数体里不能写注解，如 `if a: @warning_ignore("unused_variable") f()` 报编译错误，注解须写到这一行的上面。分支之间可以单独一行写 `pass`，它什么也不做。lambda 单独作一条语句时报编译错误，加了括号也一样，如 `func(): pass`，因为没有什么能调用它。）

表达式（`expr`，由以下原子项按 §1.5 运算符优先级与结合性归纳组合）原子项与复合形式：
- **原子项**：字面量、标识符、`self`、括号表达式 `(expr)`、节点路径字面式、数组字面量 `[e, ...]`、字典字面量、lambda 表达式（`lambda_expr`）、`super(...)` / `super.m(...)`。被调方法是泛型方法时，`super` 或 `m` 后可写类型实参，如 `super.m[int](x)`。
- **字典字面量**：支持冒号风格 `{k: v, ...}` 或 Lua 风格 `{id = v, ...}`。Lua 风格的键写作标识符或字符串字面量（§1.3.2 中类型为 `String` 的写法），`{id = v}` 与 `{"id" = v}` 含义相同，键的内容都是 `id`，类型见 §3.2.1。**同一字典字面量内禁止混用两种风格**；空字典为 `{}`。
- **节点路径表达式**：`$` 后接可选 `/` 与一个或多个以 `/` 分隔的路径段；每段可为标识符（含关键字）或字符串字面量，段首可带 `%`。处于表达式前缀/原子位置的 `%段 { "/" 段 }`（含单段 `%Name`、`%"..."` 与多段 `%A/B`）等价于 `$%段 { "/" 段 }`。解析时尽可能贪婪吸纳后续合法的 `/段`。
- **可调用的写法**：`(...)` 只能跟在名字、成员 `.m`、类型实参 `[...]`，或括号括起来的这几种写法之后，如 `f(x)`、`a.m(x)`、`(f)(x)`。函数值用 `.call(...)` 调用（§3.3），所以 `f()()` 与 `f?()` 报编译错误。括号只用来分组，`(e)` 与 `e` 在哪里意思都一样，如 `(Item).new()` 就是 `Item.new()`，没有值的调用也可以写成 `(print(x))`。例外有两个。`super` 必须直接写成 `super(...)` 或 `super.m(...)`（§2.6.3）。模式里的括号使里面的写法成为值，如 `(Hit(1))` 是值，`Hit(1)` 则是解构（§1.6 第 4 点）。
- **调用实参**：`([arg {"," arg} [","]])`，其中 `arg = [id "="] expr`。所有位置实参必须排在具名实参之前；具名实参仅在结构体/带载荷枚举构造、`C.new(...)` 与 `scene.instantiate(...)` 配置位置合法。
- **类型实参、类型限定与表达式后缀消歧（`name[...]` 与 `T.try_from(...)`）**：
  - 表达式中紧跟在名字后的 `[...]` 可以是类型实参表，与下标同形，如 `first[int]([])`、`Stack[int].new()`、`recv.m[int](x)`、`hit.connect(on_hit[Enemy])`。
  - `.try_from(...)` 调用点左侧允许书写符合 §1.4.1 的带后缀或括号包裹的完整类型 `( type_path | "(" type ")" ) { "?" }`（涵盖括号包裹的函数类型如 `(func(int) -> String)?.try_from(v)`、多参容器类型如 `Dictionary[String, int??].try_from(v)` 及多层可空类型如 `int??.try_from(v)`）。
  - 句法解析阶段不查询跨作用域符号表。只能由类型句法产生的写法直接解析为类型：括号函数类型 `(func(...) -> ...)`，以及含多项或带尾逗号的 `[...]`。括号函数类型不是值，只能写在 `.try_from` 之前或作类型实参，`var x = (func())` 报编译错误。
  - `[...]` 内以 `[async] func` 开头的一项，若签名及可选的 `-> type` 之后不接 `:`，按函数类型解析，如 `first[func(int) -> bool](fs)`。接 `:` 时按 lambda 解析。
  - 同时符合值后缀语法与类型语法的写法，语法树保留待消歧节点，如 `name[arg]`，以及 `.try_from` 前的 `Name?.try_from(v)`、`A.B??.try_from(v)`。§2.3 名字解析逐段选名后唯一判定：
    - 紧邻 `[` 的名字选中带类型参数的声明（泛型类型、泛型函数、泛型方法或内建参数化类型）时，`[...]` 是类型实参表。选中其他声明时，`[...]` 是普通下标。
    - 左端根名命中类型时，用作构造、静态限定或 `.try_from` 前缀的整段（含 `[...]` 类型实参与末尾全部 `?`）是静态类型限定词。它不产生运行时值，其中的 `?` 不触发早返。
    - 无类型标注的 `const` 初始化式按 §2.3 第 7 项判定，根可以是 `preload` 表达式。根与逐段选中的每一段都落在类型上时，整段（含末尾的 `?`）按类型读，否则按表达式求值。
    - 根名命中普通值时按表达式后缀链求值，如 `x?.try_from(v)` 先按 §3.4.4 对 `x` 传播，再选取并调用成员 `try_from`。
    - 名字身份一经 §2.3 选定，严禁因后续类型检查失败而回退改按另一分支重选。例如 `recv.m[e]` 中 `m` 选中泛型方法时，`e` 不是类型即报编译错误，不改按下标求值。

---

## 1.5 运算符优先级与结合性

所有前缀运算符均可出现在任意操作数的开头，按自身优先级收取右侧。下表按优先级**从高（紧）到低（松）**排列，同行同级。

| 优先级 | 形式 | 结合性 / 分组规则 |
|---:|---|---|
| 1 | `.x`、`(...)`、`[...]` | 左结合后缀链 |
| 2 | `await`、后缀 `?` | 前缀 `await` 吸纳其右侧紧随的后缀链（`.x`、`()`、`[]`），但**停在同一层的后缀 `?` 之前**；连续叠写的 `await` 均先于该层末尾的 `?` 求值 |
| 3 | `is T`、`is not T` | 读入完整类型 `T`（含类型末尾的 `?`） |
| 4 | `**` | 二元幂运算，**连写必须加括号**：`2 ** 3 ** 2` 报编译错误，要写成 `(2 ** 3) ** 2` 或 `2 ** (3 ** 2)`。GDScript 从左算，迁移工具把它改写为 `(2 ** 3) ** 2`。右边的 `-`、`+`、`~` 先收下后面的乘方，不算连写，如 `2.0 ** -x ** 2` 就是 `2.0 ** -(x ** 2)` |
| 5 | 一元 `+`、`-`、`~` | 右结合前缀，如 `a * -b` |
| 6 | `*`、`/`、`%` | 左结合 |
| 7 | `+`、`-` | 左结合 |
| 8 | `<<`、`>>` | 左结合 |
| 9 | `&` | 左结合 |
| 10 | `^` | 左结合 |
| 11 | `\|` | 左结合 |
| 12 | `==`、`!=`、`<`、`<=`、`>`、`>=` | 左结合 |
| 13 | `in`、`not in` | 左结合 |
| 14 | `not`、`!` | 右结合布尔非前缀 |
| 15 | `and`、`&&` | 左结合短路与 |
| 16 | `or`、`\|\|` | 左结合短路或 |
| 17 | `a if c else b` | 条件表达式：`c` 与 `b` 按条件表达式递归解析，不越过同层 `as` |
| 18 | `e as T` | 最松的左结合后缀转型。左侧吸纳至同层条件表达式（三元式的 `c` 与 `b` 不越过同层 `as`），右侧读入完整类型 `T`（含类型后缀 `?`）。转型结果整体作为同层后续任意运算符的左操作数，包括 `is`、`is not`、二元运算、条件式和连续 `as` |

关键分组对照表：

| 源码写法 | 等价括号分组 | 说明 |
|---|---|---|
| `a == not b == c` | `a == (not (b == c))` | `not` 可起始右操作数，吸纳其后的比较 |
| `-2 ** 2` | `-(2 ** 2)` | 得 `-4`，与 `x` 为 `2` 时的 `-x ** 2` 相同。GDScript 把紧挨着的 `-2` 读成一个数，得 `4`，迁移工具把它改写为 `(-2) ** 2` |
| `await not b` | `await (not b)` | 句法允许前缀相接。类型检查时，`not b` 的结果为 `bool`，不能等待（§3.4） |
| `await f(a?)[j]?` | `(await (f(a?)[j]))?` | 实参内 `a?` 先于调用；`await` 等完下标返回的任务后，外层 `?` 再解包完成值 |
| `await (t?)` | `await (t?)` | 先用 `?` 解开可空任务 `Task[R]?`，再等待内部的 `Task[R]` |
| `await t?.x` | `((await t)?).x` | `await` 停在 `?` 前，先等待 `t`、再解包 `?`、最后取成员 `.x` |
| `a if c else b as T` | `(a if c else b) as T` | `as` 优先级低于三元条件表达式 |
| `x as T == None` | `(x as T) == None` | 读完 `as T` 的完整类型（含类型后缀 `?`）后，结果整体作为后续二元运算的左操作数 |
| `(x as T)?` | `(x as T)?` | 无括号的 `x as T?` 中 `?` 属于类型 `T?`；对转型结果使用后缀传播 `?` 须加括号 |
| `(x as T).m()` | `(x as T).m()` | `as T` 与 `is T` 之后的 `.x`、`[...]` 属于类型，`(...)` 不能直接跟在类型后面；对结果使用这些后缀同样须加括号 |

---

## 1.6 模式句法

```ebnf
pattern      = "_"
             | "var" id
             | type_path "(" [ pattern_part { "," pattern_part } [ "," ] ] ")"
             | "[" [ seq_item { "," seq_item } [ "," ] ] "]"
             | "{" [ map_pair { "," map_pair } [ "," ] ] "}"
             | expr ;

pattern_part = [ id "=" ] pattern | ".." ;
seq_item     = pattern | ".." ;
map_pair     = expr [ ":" pattern ] | ".." ;
```

模式切分规则：
1. 优先识别通配符 `_`、变量绑定 `var id`、序列模式 `[...]` 与映射模式 `{...}`。以 `_`、`var`、`[` 或 `{` 开头的就是这几种模式，后面不能再接 `.x` 之类的后缀。
2. 余项标记 `..` 仅允许在构造子模式列表、序列模式列表或映射模式列表的**末尾**最多出现一次。
3. 形如 `type_path(...)` 的带括号限定名：若 `type_path` 解析为枚举带载荷分支、结构体或内建分支构造器（`Some`、`Ok`、`Err`、`Finished`、`Cancelled`），则解析为构造解构模式；否则按值模式解析。
4. **值模式的表达式范围**：落入 `expr` 分支的值模式**仅允许字面量、常量表达式（§3.6.3）、标识符或以标识符开头的属性访问链，如 `a.b`**（`self.x`、非常量函数调用等动态表达式报编译错误）。若需将某个常量构造表达式强制作为值模式按 `==` 比较而非解构，可用外层圆括号包裹整个表达式，如 `(Hit(damage = 1, crit = false))` 或 `(Some(1))`。
