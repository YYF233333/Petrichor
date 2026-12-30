# 引擎事实

[语言规范](spec/README.md)所依据的引擎和 GDScript 行为核对表，基于 Godot 4.8-stable（提交 `6b1d992`），路径相对于 Godot 仓库的根目录。升级核对基线时用 `tools/update_engine_facts.py` 移动本表和[实现架构](architecture.md)的行号。引擎改过的引用保留原行号并标上原提交，工具每次运行都列出它们；重读这些事实后改为新行号，去掉标注。规范章节写作“0.5 规范 §x”的，指 `v0.5.0` 的 `docs/language-spec.zh.md` 中的条款，现行规范没有与之对应的条款。

| 事实 | 出处 | 规范章节 |
|---|---|---|
| Variant 的整数是 int64_t，浮点数是 double | `core/variant/variant.h:257-258` | §2.6.1 |
| Variant 转为比 int64 窄或无符号的整数时直接截断或回绕 | `core/variant/variant.h:341-358, 421-434` | §6.2 |
| ptrcall 把整数参数直接 `static_cast` 为 C++ 枚举形参类型 | `core/variant/method_ptrcall.h:51-59` | §6.2 |
| RefCounted 对象的实例 ID 最高位为 1，按 int64 读出为负数 | `core/object/object.h:884-888`；`core/object/object.cpp:2558` | §6.2 |
| `real_t` 在标准构建中是 float，在双精度构建中是 double | `core/math/math_defs.h:143-147` | §4.4.1、§6.2 |
| 引擎的运算符表 | `core/variant/variant_op.cpp:212-1035` | §3.5.1 |
| int 与 float 的 `==` 按数值比较；对象的 `==` 比较同一性，但先把已释放的对象取为 null | `core/variant/variant_op.cpp:490-491, 514`；`core/variant/variant_op.h:518-524` | §3.5.1、§4.4.2 |
| 已释放的对象与 NIL 比较为真 | `core/variant/variant_op.h:531-536` | §4.4.2 |
| String 与 StringName 的 `==` 按内容比较 | `core/variant/variant_op.cpp:196-203, 493, 615` | §3.5.1、§4.4.2 |
| 运算表中没有的组合求值无效 | `core/variant/variant_op.cpp:1051-1056` | §3.5.1 |
| int 和整数向量除以 0、对 0 取模时，`Variant::evaluate` 求值无效；validated 与 ptr 求值不检查，直接做整数除法。整数向量除以 int 时先检查 64 位的除数，再截成 32 位，所以 2^32 的倍数通过检查后除以 0 | `core/variant/variant_op.h:135-153, 265-274`；`core/math/vector2i.h:203-204, 216-217` | §3.5.1、§3.6.3、§4.4.1 |
| 移位只在 debug 构建中拒绝负的运算数 | `core/variant/variant_op.h:407-419, 433-445` | §3.6.3、§4.4.1 |
| 两个 int 的 `**` 用 double 计算再转回 int，超过 2^53 不精确，超出范围或为无穷时是 C++ 的未定义行为 | `core/variant/variant_op.h:87-96` | §3.6.3、§4.4.1 |
| Packed 数组的 `in` 先把左运算数转为元素类型，float 因此截断为 int | `core/variant/variant_op.h:1189-1200` | §3.5.1 |
| String 或 StringName 的 `%` 格式化任何类型的值，Array 视为其中各个值。格式出错时，经验证的求值打印错误并给出格式串，直接求值给出错误文本 | `core/variant/variant_op.cpp:205-210, 408-449`；`core/variant/variant_op.h:767-884` | §3.5.1、§6.4.2 |
| 引擎归为 math 类的工具函数。它们的调用错误都是实参类型不符，`posmod` 的除数为 0 时打印错误并返回 0 | `core/variant/variant_utility.cpp:384-403, 460-471, 588-607, 654-669, 698-713, 738-752, 1633-1733`；`core/math/math_funcs.h:336-337` | §3.5.3、§3.6.3 |
| 由字符串构造 Color 时，不是十六进制写法就按颜色名查找，找不到时打印错误并返回黑色。颜色名就是 Color 的常量名 | `core/math/color.h:277-283`；`core/math/color.cpp:396-402`；`core/variant/variant_call.cpp:3049-3052` | §3.6.3 |
| debug 构建中有四项检查：由轴和角构造 Basis、Quaternion，要求轴已归一化；由 Basis 构造 Quaternion，要求它是旋转。由两个向量构造 Quaternion，要求它们不为零；Quaternion 乘向量，要求四元数已归一化 | `core/math/basis.cpp:716-717, 843-844`；`core/math/quaternion.cpp:293-294`；`core/math/quaternion.h:96-99, 133-134`；`core/math/math_defs.h:56-58` | §3.6.3 |
| packed 数组在 Variant 中按引用共享：复制或赋值 Variant 时共享同一个 `PackedArrayRef`。GDScript 的带类型参数在类型相符时不经构造，同类型赋值直接赋 Variant，所以脚本之间传递的都是同一个数组。packed 数组的构造函数复制 | `core/variant/variant.cpp:1269-1274, 2795-2798, 3470-3487`；`modules/gdscript/gdscript_vm.cpp:552-555, 1433-1436`；`doc/classes/PackedInt32Array.xml:9` | §4.2.1 |
| 引擎属性的 getter 交出的 packed 数组是副本，如 `Line2D.points` 的 getter 按值返回 | `scene/2d/line_2d.cpp:125-127`；`doc/classes/PackedInt32Array.xml:9` | §3.5.5、§4.3.2 |
| 4.7 起 GDScript 把 packed 数组算作共享类型，沿属性链修改其元素时不再调用属性的 setter | `core/variant/variant.cpp:3470-3487`；`modules/gdscript/gdscript_compiler.cpp:1204-1239` | §4.3.2 |
| Array 的 `==` 只比较长度和各元素，不读数组记录的元素类型标签。元素逐个用 `hash_compare` 比较，它要求元素类型相同；元素是 Array 或 Dictionary 时，用 `==` 所用的同一个函数递归比较 | `core/variant/variant_op.cpp:521`；`core/variant/array.cpp:49, 135-160`；`core/variant/variant.cpp:3209-3212, 3337-3357` | §4.4.2 |
| `Array` 和 `Dictionary` 的 `==` 遇两边是同一个容器时直接为真，含 NaN 也一样。计数超过 100 时打印错误并按相等返回；每嵌套一层计数加二，所以从第 52 层起，只在这么深处不同的两个容器也相等 | `core/variant/array.cpp:127-129, 135-158`；`core/variant/dictionary.cpp:278-300`；`core/variant/variant.cpp:3337-3357`；`core/typedefs.h:260` | §4.4.2、§4.4.3 |
| `hash_compare` 只在语义比较时认为 float 的 NaN 与 NaN 匹配。Array 的 `==` 不做语义比较，float 元素的 NaN 因此不匹配；Dictionary 查键做语义比较。向量、Color、Quaternion 按 `is_same` 比较，NaN 总是匹配 | `core/variant/variant.cpp:3171-3190, 3219-3220, 3432-3434`；`core/variant/variant.h:837`；`core/variant/array.cpp:154` | §4.4.2、§6.1.2 |
| Array 的 `in`、`find`、`rfind`、`count`、`has` 用 `StringLikeVariantComparator` 比较元素：类型不同即不等（`hash_compare`），只有同文的 String 与 StringName 例外。`erase` 和 Dictionary 的 `find_key` 用 Variant 的 `==`，它就是 `hash_compare`，String 与 StringName 也不相等。所以 GDScript 中 `1 in [1.0]` 为假，`1 == 1.0` 却为真 | `core/variant/variant_op.cpp:490, 968-1008`；`core/variant/variant_op.h:1188-1224`；`core/variant/array.cpp:358-363, 395-400, 450-454, 503-505, 517`；`core/variant/dictionary.cpp:253-257`；`core/variant/variant.cpp:892-894, 3209-3212, 3433-3444`；`core/templates/vector.h:80-87, 148-155`；`core/templates/span.h:140-147` | §3.2.4、§4.5.1 |
| Array 的 `<` 逐元素比较，比不出大小的元素当作相等，接着比下一个。元素按 `Variant::operator<` 比较：类型不同时按类型编号排序，查不到运算时为假 | `core/variant/array.cpp:162-177`；`core/variant/variant.cpp:896-904` | §4.4.2 |
| 由空的 `Object *` 造出的 `Variant` 种类是 `OBJECT`、编号为 0，例如没有贴图时的 `sprite.get("texture")`。GDScript 的 `==` 让它与 `null` 相等，已释放的对象也与 `null` 相等。`match` 的 `null` 模式、字典的键和 `is_same` 把它与 `null` 分开；`is_instance_of(v, TYPE_OBJECT)` 只比较种类，对它为真（4.8 实跑） | `core/variant/variant.cpp:2536-2544, 2071-2077, 3209-3212`；`core/variant/variant_op.h:531-541`；`modules/gdscript/gdscript_utility_functions.cpp:458-464`（`6b1d992`） | §3.1.3、§4.4.2 |
| 有类型的数组里有已释放的对象时，GDScript 的 `for`、下标、带类型或推断类型的局部变量都照常取出它，`is_instance_valid` 得 `false`。交给带类型的形参则报错，`Array.filter` 的 lambda 写了形参类型时也是，`erase` 已释放的对象也报错（4.8 实跑） | `modules/gdscript/gdscript_vm.cpp`；`core/variant/container_type_validate.cpp:62`（`6b1d992`） | §6.1.2 |
| Array 的 `<=` 是 `not (b < a)`，`>=` 是 `not (a < b)` | `core/variant/array.cpp:179-186` | §4.4.2 |
| Dictionary 的 `==` 按键查找后逐项比较值，与顺序无关，不读字典记录的键和值的类型标签 | `core/variant/variant_op.cpp:520`；`core/variant/dictionary.cpp:47-48, 270-300` | §4.4.2 |
| Dictionary 的哈希按插入顺序逐项累积键和值的哈希 | `core/variant/dictionary.cpp:384-398` | §4.4.3、§6.1.2 |
| 已释放的对象在条件中为假：对象的 `is_zero` 检查对象是否仍然有效 | `core/variant/variant.cpp:980-981`；`core/variant/variant_op.cpp:1122-1124` | §3.5.1 |
| Variant 转为对象指针时不检查对象是否存活。引擎方法的对象参数经它取出：debug 构建按类检查时就使用这个指针，release 构建直接交给方法 | `core/variant/variant.cpp:2052-2054`；`core/variant/binder_common.h:57-60`；`core/variant/variant_caster.h:139-140` | §6.1.1 |
| 带类型的 Array 收到对象时，debug 构建先查 ObjectDB，拒绝已释放的对象。release 构建直接使用指针。`append`、`erase`、`has` 等都经过这一检查 | `core/variant/container_type_validate.cpp:54-77`；`core/variant/array.cpp:283, 361, 514` | §6.1.1、§6.1.2 |
| `is_instance_valid` 先检查对象是否存活 | `core/variant/variant_utility.cpp:1134-1138` | §3.1.3 |
| min、max、clamp 原样返回其中一个实参 | `core/variant/variant_utility.cpp:643-760` | §3.5.3 |
| `find_children` 只收入 `is_class` 给定类名的节点，或脚本是该全局类的节点 | `scene/main/node.cpp:2049-2060` | §6.2 |
| lerp 要求两个实参类型相同 | `core/variant/variant_utility.cpp:466-470` | §3.5.3 |
| `pop_front`、`pop_back` 在空数组上返回 null 而不报错 | `core/variant/array.cpp:800-819` | §3.5.2、§4.5.1 |
| `pop_at` 在空数组上返回 null 而不报错，非空数组越界时报错并返回 null，负下标从末尾数起 | `core/variant/array.cpp:821-845` | §4.5.1 |
| `front`、`back` 在空数组上报错 | `core/variant/array.cpp:366-374` | §4.5.1 |
| Dictionary 的 `get` 在缺键时返回默认值 | `core/variant/dictionary.cpp:177-188` | §3.5.2、§4.5.1 |
| GDScript 用下标读字典中不存在的键时，debug 构建报错并中止。release 构建不检查，基的类型未知时得 null | `modules/gdscript/gdscript_vm.cpp:1078-1102, 1118-1135`；`core/variant/variant_setget.cpp:1007-1012, 1166-1170` | §4.5.1 |
| 大小比较运算只有 bool、数值、String、StringName、向量、RID 和 Array 有，对象、Dictionary、Callable 没有 | `core/variant/variant_op.cpp:731-793` | §3.5.1、§4.4.2 |
| 运算表中 `StringName` 之间的大小比较比的是内部数据的地址，不是内容，结果不跨进程稳定；`String` 的 `<` 按码点逐个比较。`String` 与 `StringName` 之间没有大小比较 | `core/variant/variant_op.cpp:196-201, 737, 753, 769, 785`；`core/variant/variant_op.h:605-611`；`core/string/string_name.h:107-118`；`core/string/ustring.cpp:434-443`；`core/string/ustring.h:109-121` | §4.4.2 |
| Array 的 `sort`、`bsearch`、`min`、`max` 和 Dictionary 的 `sort` 按运算表比较。`sort` 把做不了的比较当作假；`min`、`max` 返回 null，在空数组上也是；都不报错 | `core/variant/array.cpp:738-753, 773-778, 847-887`；`core/variant/dictionary.cpp:330-345` | §3.5.2、§4.5.1 |
| 带类型的 Array 的 `resize` 以该类型的默认值填充新元素，对象为 null | `core/variant/array.cpp:315-327` | §4.5.1 |
| `Array.slice` 的三个整数参数是 32 位 `int`。`step` 为 0，或 `step` 的方向与端点相反时，打印错误并返回空数组 | `core/variant/array.h:166`；`core/variant/variant_call.cpp:2676`；`core/variant/array.cpp:589, 606-607` | §4.5.1 |
| Array 的 `map`、`filter`、`reduce`、`any`、`all`、`find_custom`、`rfind_custom` 把指向数组中元素的指针交给回调，每一步按数组当时的长度判断是否结束。`map` 和 `filter` 按开始时的长度分配结果，回调使数组变长时写过结果的末尾（godot#125402）。`filter` 留下的是回调之后的元素 | `core/variant/array.cpp:405-420, 459-477, 621-736` | §4.1.2、§4.5.1 |
| `Array.sort_custom` 开始时取一次缓冲区的可写指针，整个排序都用它，并把指向其中元素的引用交给比较回调；`bsearch_custom` 开始时取一次缓冲区和长度。回调改变数组的长度或存储后，两者继续使用旧缓冲区。回调中浅复制该数组时，复本与正在排序的缓冲区共用存储，此后排序的写入对复本可见 | `core/variant/array.cpp:578-580, 755-758, 780-785`；`core/templates/vector.h:177-196`；`core/templates/span.h:198-215`；`core/variant/callable.cpp:596-604` | §4.1.2、§4.5.1 |
| 带类型的容器收到不合元素类型的值时，能按 `can_convert_strict` 转换的先转换，float 因此截断为 int。不能转换的报错，不写入也不查找。对象的类或脚本不合元素类型时同样报错，debug 与 release 构建都查。Array 的 `find`、`rfind` 因此返回 -1，`count` 返回 0，`has` 返回 false，`erase` 不删；`find`、`rfind`、`count` 遇空数组先返回，不验收也不报错。Dictionary 的 `find_key` 按值类型验收，不合时返回 null | `core/variant/container_type_validate.h:59-63, 75-76`；`core/variant/container_type_validate.cpp:33-49, 73-114`；`core/variant/variant.cpp:585-594`；`core/variant/array.cpp:283, 358-363, 381-387, 433-439, 494-500, 512-515, 536`；`core/variant/dictionary.cpp:210-214, 230, 248-251` | §3.2.4、§3.5.1、§6.1.2 |
| 带类型的 Array 的 `assign` 同样按 `can_convert_strict` 转换元素，转换不了时报错，数组不变 | `core/variant/array.cpp:250-264, 274` | §3.5.2、§4.5.1 |
| `Array::assign` 不检查目标数组的 `read_only` 标志，源与目标类型标签相同时直接替换内部数组 | `core/variant/array.cpp:215-224, 277-278` | §4.4.4、§4.5.1 |
| 引擎为容器的元素以及 Dictionary 的键和值只记录一层类型：一个内置类型、一个类和一个脚本 | `core/variant/container_type_validate.h:37-40` | §3.1.3、§6.1.2 |
| Dictionary 保存每个键插入时的哈希，扩容时也不重算，查找时先比较哈希再比较键 | `core/variant/dictionary.cpp:46`；`core/templates/hash_map.h:120, 142-144, 203-208` | §4.4.4 |
| `Variant` 的浮点哈希把 `-0.0` 归为 `+0.0`，把各个 NaN 归为同一个值。`Dictionary` 查键用这一哈希，比较时调语义比较的 `hash_compare`，其中 `0.0 == -0.0`，NaN 与 NaN 相配，所以 `+0.0` 与 `-0.0` 是同一个键，各个 NaN 也是同一个键；`1` 与 `1.0` 类型不同，是两个键 | `core/templates/hashfuncs.cpp:51-67`；`core/templates/hashfuncs.h:176-188`；`core/variant/variant.h:837`；`core/variant/variant.cpp:2853-2855, 3171-3172, 3209-3221, 3433-3444`；`core/variant/dictionary.cpp:46` | §4.4.2、§4.4.4 |
| `Variant` 对 `OBJECT` 按裸对象指针算哈希。`Dictionary` 查键调 `hash_compare`，类型不同即不匹配，故 `NIL` 与 `OBJECT` 不撞键。两边同为 `OBJECT` 时转调 `OP_EQUAL`，经 `get_validated_object` 把已释放对象一律取为 `nullptr`。存活对象取到非空指针，即使复用了旧地址也不与死键匹配。两个哈希相同的已释放对象，或哈希相同的已释放对象与空对象载体，均因两侧同为 `nullptr` 而判为同键 | `core/variant/dictionary.cpp:46`；`core/variant/variant.cpp:2536-2544, 2983-2985, 3209-3212, 3384-3389, 3433-3444`；`core/variant/variant_op.h:518-524` | §4.4.2、§6.1.2 |
| 调试构建中，键定型为对象的 `Dictionary` 不认已释放的键：用它取值得到值类型的默认值并报错，写入时不留条目，`duplicate()` 因此丢掉这一条。`keys()` 和 `values()` 仍按次序给出全部条目。发布构建不查对象是否存活 | `core/variant/dictionary.cpp:96-139, 421-437, 625-655`；`core/variant/container_type_validate.cpp:53-71` | §6.1.2 |
| 数组和字典的 `duplicate(true)` 保留原来的资源。`duplicate_deep(deep_subresources_mode = 1)` 在参数不为 0 时复制其中的资源，键也复制，同一个资源只复制一份。直接放在容器里的资源不看它是否内部资源：4.8-stable 实测，参数为 1 时从文件载入的资源也得到副本，类参考写的是只复制内部资源。被复制的资源所引用的资源才按参数区分内部与外部 | `core/variant/array.cpp:546-552`；`core/variant/dictionary.cpp:625-655`；`core/variant/variant_setget.cpp:1982-1996`；`core/variant/variant_call.cpp:2613, 2675`；`core/io/resource.cpp:297-305, 566-603` | §4.5.1 |
| `make_read_only` 只作用于调用它的那个容器，没有办法让容器重新可写 | `core/variant/array.cpp:960-964`；`core/variant/dictionary.cpp:616-620` | §4.4.4 |
| `bind` 把绑定的实参接在调用实参之后 | `core/variant/callable_bind.cpp:141-150` | §3.3、§3.4.1 |
| 带 `CONNECT_APPEND_SOURCE_OBJECT` 时，发送者插在将被 `unbind` 去掉的实参之前，所以回调依次收到去掉尾参后的信号实参、发送者和绑定值 | `core/object/object.cpp:1336-1358`；`core/variant/callable_bind.cpp:141-150` | §3.4.1、§7.1.2 |
| `bind` 得到的 `Callable` 判等只比较内层 `Callable` 和绑定值的个数，不比较绑定的值；它的哈希和连接键都取内层 | `core/variant/callable_bind.cpp:34-36, 42-55, 90-92`；`core/variant/callable.cpp:263-285` | §4.2.3、§6.3.4 |
| `Callable::rpcp` 在目标为对象与方法名对时转调该对象的 `rpc_id`。`CallableCustom::rpc` 默认答 `CALL_ERROR_INVALID_METHOD`（仅 `bind`/`unbind` 转发内层），扩展的 `CallableCustomExtension` 未覆盖它，故自定义 `Callable` 调 `.rpc` / `.rpc_id` 报无效方法 | `core/variant/callable.cpp:87-122, 456-461`；`core/variant/callable_bind.cpp:153-163, 260-267`；`core/variant/variant_call.cpp:1179-1196`；`core/extension/gdextension_interface.cpp:46-235` | §6.3.1、§6.3.2 |
| GDScript 函数被少传实参调用时，用自己的默认值补齐；少于必填个数时报错 | `modules/gdscript/gdscript_vm.cpp:523-538` | §3.3 |
| 从 String 构造 StringName 需要在全局表的互斥锁下查找 | `core/string/string_name.cpp:280-302` | §7.1.2 |
| String 绑定的方法按内容替换字符，按位置只能插入和删除，没有按位置替换的 | `core/variant/variant_call.cpp:1998-2007` | §3.5.5 |
| `Variant` 对 `String` 按下标赋值时，赋空字符串删去该位置字符，赋非空字符串只取首字符替换该位置字符 | `core/variant/variant_setget.cpp:785-808` | §3.5.5、§4.5.1 |
| JSON 中的数字都解析为浮点数 | `core/io/json.cpp:390-396` | §6.4.1 |
| `JSON.stringify` 把 `Vector2` 等引擎值写成字符串。`JSON.from_native` 按类型编码，`to_native` 能还原 | `core/io/json.cpp:193-197, 647-692, 1035` | §6.4.1 |
| 资源按路径缓存，`load` 默认复用缓存 | `core/io/resource_loader.cpp:800-810`；`core/io/resource_loader.h:259` | §6.6.3、§7.1.2 |
| 资源的循环加载返回 null：同一线程再次请求正在加载的路径时，先找到进行中的任务，返回 null 和 `ERR_BUSY`。缓存只在新建任务时查，所以加载完成前放进缓存也无用 | `core/io/resource_loader.cpp:769-778, 800-811, 1046-1057` | §6.6.3、§7.3.1 |
| GDScript 分析器经全局类名指到其他语言的类时，当场以 `ResourceLoader::load` 加载它的脚本，不检查结果就调用其方法，得到 null 时进程崩溃。标识符、类型标注和属性的类型提示中的类名都如此 | `modules/gdscript/gdscript_analyzer.cpp:121-128, 819-832, 3963-3987, 4643-4645, 5890-5895` | §6.6.3、§7.3.1 |
| GDScript 编译完一个脚本后，再完整编译它依赖的每个 GDScript 脚本。依赖包括经全局类名、autoload 名、`preload` 和基类指到的脚本，所以 GDScript 之间的加载沿这些名字一直传下去 | `modules/gdscript/gdscript_cache.cpp:213-217, 299-304, 419-438`；`modules/gdscript/gdscript_parser.cpp:872-885`；`modules/gdscript/gdscript_analyzer.cpp:4088-4093, 4650-4661`；`modules/gdscript/gdscript_compiler.cpp:3313` | §6.6.3 |
| 完整编译的 GDScript 脚本在编译结束后才进入资源缓存；只解析过的浅脚本不进 | `modules/gdscript/gdscript_cache.cpp:317, 393-400` | §6.6.3 |
| 一个路径正由其他线程加载时，`load` 等那次加载结束。等的一方在主线程或 `Thread` 上，或被等的一方不是 WorkerThreadPool 任务时，用轮询或条件变量等，不查环；双方都是 WorkerThreadPool 任务时查等待环，由编号最小的线程接过任务重新加载 | `core/io/resource_loader.cpp:339-363, 378-494, 1059-1096` | §5.2.2 |
| 编辑器每次运行游戏之前都调用各插件的 `_build()`，有一个返回 false 就不运行 | `editor/run/editor_run_bar.cpp:350-353`；`editor/editor_node.cpp:7858-7874`；`editor/editor_data.cpp:434-441` | §7.1.2 |
| GDScript 之间的 `preload` 可以成环：分析器绕过 `ResourceLoader` 取浅脚本，编译完再补全依赖 | `modules/gdscript/gdscript_analyzer.cpp:4822-4831`；`modules/gdscript/gdscript_cache.cpp:299-339, 348-364, 419-443` | §2.3、§6.6.3 |
| GDScript 的循环变量标注的类型比元素类型窄时，每次迭代做一次带检查的赋值 | `modules/gdscript/gdscript_analyzer.cpp:2414-2417`；`modules/gdscript/gdscript_compiler.cpp:2102` | §3.7.3、§4.5.2 |
| GDScript 的静态初始化在脚本编译完后进行，依赖先于拥有者 | `modules/gdscript/gdscript.cpp:856, 889-894` | §5.2、§7.3.2 |
| 带类型的容器持有元素类型的 Script 对象，按指针比较；收到空脚本时只按原生类定型 | `core/variant/container_type_validate.h:37-51`；`core/variant/container_type_validate.cpp:94-114`；`core/variant/array.cpp:911-923` | §6.6.3 |
| 方法的反射信息中没有协程性 | `core/object/method_info.h:37-44` | §7.3.1 |
| 脚本语言所需的钩子对 GDExtension 公开 | `core/object/script_language_extension.h:393, 493, 533, 596, 754` | [总述](spec/README.md) |
| 编辑器在运行中途加载扩展时（如新副本的首次扫描），先把它初始化到当前级别，再发出 `extension_loaded`，参数是它的 `GDExtension` 对象。扩展对这个对象取的实例绑定在对象析构时才释放，那时扩展库已经关闭，释放回调调进已卸载的库 | `editor/file_system/editor_file_system.cpp:348`；`core/extension/gdextension_manager.cpp:44-69`；`core/extension/gdextension.cpp:875-877`；`core/object/object.cpp:2435-2438` | §5.3.6、§8.3.3 |
| 编辑器的文档线程把后续工作延后到主线程。编辑器做完就退出时，这些回调可能在文档释放后才执行，退出时崩溃。两种运行会重新生成文档：在扫描中加载了注册类的扩展（新副本的首次运行），或文档缓存由别的构建写下 | `core/extension/gdextension_manager.cpp:438-441`；`editor/editor_node.cpp:638-647, 9923`；`editor/doc/editor_help.cpp:3027-3034, 3104-3120, 3149-3153, 3158-3159, 3447-3450`；`scene/main/scene_tree.cpp:856-865`；`main/main.cpp:5310` | [总述](spec/README.md) |
| 编辑器在建立主循环之前初始化 `.godot/extension_list.cfg` 列出的扩展，其余扩展在首次扫描时补载。首次扫描先读全局类名，剔除这次扫描没找到的全局类，再补载扩展，随后才创建 autoload 和插件 | `core/extension/gdextension_manager.cpp:329-344`；`main/main.cpp:3862, 4477`；`editor/file_system/editor_file_system.cpp:333-352` | §7.1.2 |
| Windows 上的编辑器从库旁边的副本 `~<库文件名>` 加载扩展，先删旧副本再复制。启动时安全保存（编辑器设置 `filesystem/on_save/safe_save_on_backup_then_rename`，默认开）尚未打开，复制直接以写方式打开副本，另一个进程映射着副本时就失败，扩展这次不加载。首次扫描补载时安全保存已打开，复制先写临时文件，再用 `ReplaceFileW` 把被占的副本改名挪开（`~<库文件名>~RF*.TMP`），加载成功。关掉安全保存时补载同样复制失败，这次会话不加载扩展 | `core/extension/gdextension_library_loader.cpp:202`；`platform/windows/os_windows.cpp:487-501`；`drivers/windows/file_access_windows.cpp:198-218, 254`；`editor/editor_node.cpp:8635`；`editor/settings/editor_settings.cpp:691` | §7.1.2 |
| 首次扫描中初始化插件时，脚本有错的插件进入待启用列表。引擎在这之后第一次发出的 `script_classes_updated` 上重试一次，首次扫描期间用 `CACHE_MODE_REUSE` 载入，拿到缓存里的同一个脚本。仍有错就弹框说停用它，只从内存里的 `editor_plugins/enabled` 删去，之后另有保存时才写进 `project.godot`。重试成功的插件不调用 `_enable_plugin()`，引擎按当时已加载的插件重写这项设置，1.5 秒后保存。这个信号只在扫描有全局类要登记时发出：全局类缓存已是最新的会话里，待启用的插件不重试，脚本有错的插件既不加载也不弹框，仍留在列表里 | `editor/editor_node.cpp:1300-1314, 1330-1340, 4506-4517, 4565-4584, 4637-4653, 6411-6416`；`editor/editor_node.h:845`；`editor/settings/project_settings_editor.cpp:98-101, 872-873`；`editor/file_system/editor_file_system.cpp:2153-2160, 2190` | §7.1.2 |
| 编辑器补载扩展后延后一次“重载全部脚本”。它在首次扫描登记全局类之前就运行，那时补载的语言的类还不在列表里，所以首次扫描里因此编译失败的脚本仍是坏的 | `core/extension/gdextension_manager.cpp:439-445`；`editor/file_system/editor_file_system.cpp:348, 2176-2190` | §7.1.2 |
| GDScript 缓存保留编译失败的脚本，之后的载入直接取它，不再编译。`reload(true)` 在原处重新编译，有实例也不拒绝 | `modules/gdscript/gdscript_cache.cpp:351-356, 393`；`modules/gdscript/gdscript.cpp:737-755` | §7.1.2 |
| 编辑器的 `update_autoload()` 重建两类 autoload：一类是 uid 或路径的写法变了的，另一类是没建出来或不在 `/root` 的。首次扫描创建 autoload 时还没有 uid 缓存（如新克隆），记下的是 `res://` 形式的路径，此后同一会话里再调用它（插件加 autoload、打开项目设置）时每一项都算变了，已经运行的 tool autoload 再跑一次 `_ready()`。旧节点延后移出，新节点立即加入 `/root`，同名时新节点得到 `@Node@2` 这样的自动名。没建出来的单例先从各语言的具名全局量中删去，建不出来就不再加回 | `editor/settings/editor_autoload_settings.cpp:468-608, 776-801, 829, 858-866`；`editor/settings/project_settings_editor.cpp:75` | §6.6.2、§7.1.2 |
| 图形界面的编辑器在首次扫描强制刷新的进度步骤里跑一轮主循环，其中清空消息队列。补载的扩展延后加入的编辑器插件因此可能在创建 autoload 和初始化插件之前就入树，无界面编辑器的进度只打印，插件在首次扫描的这些步骤之后才入树 | `editor/file_system/editor_file_system.cpp:347-357`；`core/extension/gdextension.cpp:1099`；`editor/editor_node.cpp:6134-6156`；`editor/gui/progress_dialog.cpp:159-165, 241-267` | §7.1.2 |
| `EditorInterface.restart_editor(save)` 在 `save` 为真时先保存未保存的场景和默认环境，然后走“项目 > 重新加载当前项目”：有未保存的场景、全局撤销历史或插件报告的未保存改动时先询问，否则退出再以同一项目重开。退出时保存编辑器布局、卸载插件，不保存项目设置。重开的进程只带可转发的参数，含 `--display-driver`、`--audio-driver`、`--language`，不含 `--headless` 和 `--` 之后的用户参数 | `editor/editor_interface.cpp:80-85, 870`；`editor/editor_node.cpp:2636-2639, 2680-2711, 3832-3953, 4306-4327, 4339-4370, 6933-6981`；`main/main.cpp:1135-1157` | §7.1.2 |
| 编辑器重启时，`Main::cleanup` 先启动新进程，之后才卸载扩展库。Windows 上卸载时删掉这个进程的副本 `~<库文件名>`。补载时被占的副本已被 `ReplaceFileW` 挪开，所以重启后的新进程通常能在启动时复制并加载扩展，另一个进程开着项目也一样。新进程若在旧进程卸载之前复制，就会失败，于是再次补载 | `main/main.cpp:5421-5425, 5445`；`core/register_core_types.cpp:440`；`core/extension/gdextension.cpp:875-878`；`platform/windows/os_windows.cpp:567-584` | §7.1.2 |
| `EditorInterface.popup_dialog_centered()` 把对话框挂到当前最上层的独占窗口之下再弹出，所以新对话框叠在已弹出的对话框上面。编辑器的警告框也这样弹出 | `editor/editor_interface.cpp:496-498`；`scene/main/window.cpp:2364-2374`；`scene/main/node.cpp:2160-2167`；`editor/editor_node.cpp:6462-6472` | §7.1.2 |
| 编辑器的输出面板最多保留 `run/output/max_lines` 行，默认 10,000。面板创建时读入上限，编辑器设置变更时重读。超过上限后每来一行就删去第一段，删除要遍历其余各行 | `editor/settings/editor_settings.cpp:1155`；`editor/editor_log.cpp:138, 469-470, 505`；`scene/gui/rich_text_label.cpp:4754-4790` | §7.1.2 |
| 4.8 起内置动作 `ui_toggle_fullscreen` 默认绑定 Alt+Enter。根窗口先发出 `window_input` 信号，再按这个动作切换全屏，最后才把输入交给节点，所以插件拦不住这个键。动作的按键事件在按下的键相同、修饰键包含它的修饰键时就匹配。编辑器只把设置里另记的覆盖存盘，不存 InputMap 本身。快速修复的快捷键依赖这里的先后顺序（`PetEditorPlugin::window_key()`） | `core/input/input_map.cpp:147-165, 891-892`；`scene/main/window.cpp:2084-2098`；`core/input/input_event.cpp:569-596`；`editor/settings/editor_settings.cpp:2331-2378` | §7.1.3 |
| 编辑器的文件系统扫描在窗口重新获得焦点时运行，`scan_sources` 也触发它。修改时间变了的非导入文件只有已载入的才重读。扫描先更新全局类名，再更新脚本文档。文档更新把不在脚本编辑器中打开的已载入脚本从磁盘重读并 `reload(true)`。无界面的编辑器跳过文档更新，所以从不重读磁盘上改过的脚本 | `editor/editor_node.cpp:1124-1132, 8569`；`editor/file_system/editor_file_system.cpp:1015-1022, 1060-1063, 1069-1075, 1593-1603, 2253-2263, 2285-2302, 2304-2312`；`core/object/script_language.cpp:200-210`；`modules/gdscript/gdscript.cpp:2566-2568` | §7.1.2 |
| 扫描在主线程上做完重读和全局类名的更新之后，`is_scanning()` 才变回 false | `editor/file_system/editor_file_system.cpp:1781-1792, 1830-1832` | §7.1.2 |
| 脚本编辑器中打开的脚本在窗口获得焦点时比较文件的修改时间。编辑器设置 `text_editor/behavior/files/auto_reload_scripts_on_external_change`（默认开）且标签页没有未保存的修改时直接重读，否则询问 | `editor/script/script_editor_plugin.cpp:1533-1575, 2238-2242, 2863-2893`；`editor/settings/editor_settings.cpp:870` | §7.1.2 |
| 编辑器重载磁盘上改过的已载入资源时跳过脚本 | `editor/editor_node.cpp:1361-1394`；`core/object/script_language.h:125` | §7.1.2 |
| GDScript 的 `reload(true)` 在有实例时照常重编译，实例保留状态；`reload(false)` 有实例时拒绝。重编译失败时脚本标为无效并返回错误码，但不清除上次成功编译的函数表。以 `CACHE_MODE_IGNORE` 载入 GDScript 时就地重读并重编译缓存中的同一对象，解析出错也报成功 | `modules/gdscript/gdscript.cpp:737-755, 811, 824-826, 846-850, 866-869`；`modules/gdscript/gdscript_resource_format.cpp:44-56`；`modules/gdscript/gdscript_cache.cpp:342-389`；`core/object/script_language.cpp:169` | §7.1.2 |
| 扩展实现的脚本语言经 `_is_abstract` 和全局类表报告抽象性 | `core/object/script_language_extension.h:143-147, 756-769` | §2.1.1 |
| 脚本语言通过 `get_extension` 自报扩展名 | `core/object/script_language_extension.h:287` | §1.1 |
| 脚本实例创建时不接受构造参数 | `core/object/script_language.h:156` | §5.1.2 |
| 扩展的脚本实例不提供 `refcount_decremented` 回调时，引擎当它答否，RefCounted 的引用计数归零也不释放 | `core/object/script_language_extension.h:989-994`；`core/object/ref_counted.cpp:97-101` | §4.2.2 |
| 扩展的脚本实例不提供 `set_fallback`、`get_fallback` 回调时，编辑器构建按名读写对象，在其他查找都失败后读未初始化的 `valid`，可能当作找到 | `core/object/script_language_extension.h:1011-1028`；`core/object/object.cpp:244-252, 321-330` | §6.3.2 |
| `object_get_script_instance` 不区分占位实例：它把对象的脚本实例都当作 `ScriptInstanceExtension` 读，语言相符就交出其中的数据指针 | `core/extension/gdextension_interface.cpp:1583-1600` | §7.1.1 |
| `RequiredResult` 标注只在出错时为 null 的返回值 | `core/object/object.h:950-952` | §6.2 |
| ClassDB 由 MethodBind 生成、交给脚本和扩展的方法信息不带返回值和参数的元数据。非空标记和整数宽度只有 `extension_api.json` 直接从 MethodBind 读出 | `core/object/method_info.h:55-56`；`core/object/class_db.cpp:905-924`；`core/extension/extension_api_dump.cpp:1142-1143` | §6.2 |
| 虚函数形参类型写作 `RequiredParam<T>` 的，`extension_api.json` 给该参数 `"meta": "required"`。4.8 这样标的对象形参有 15 个，如 `Node._input` 等四个输入虚函数、`Control._gui_input`、各物理体的 `_integrate_forces`。其余 156 个虚函数对象形参没有标记（按 godot-cpp `7d69bf2` 所带、由本提交生成的 `extension_api-4-8.json` 数出），其中 `EditorPlugin._edit` 会收到 null。标记不带运行时检查，非空靠调用处保证 | `core/object/make_virtuals.py:208-212`；`core/variant/type_info.h:201-204`；`core/extension/extension_api_dump.cpp:92, 1028, 1074-1076`；`core/object/object.h:1062-1064, 1126-1139`；`scene/main/node.h:441-444`；`scene/main/node.cpp:3606-3609`；`editor/plugins/editor_plugin.h:134`；`editor/plugins/editor_plugin.cpp:373-375`；`editor/editor_node.cpp:1350-1353` | §2.6.3、§6.2 |
| 对象释放时调用每个实例绑定的释放回调 | `core/object/object.cpp:2435-2440` | §4.2.2、§5.3.3 |
| 一个对象可以同时持有多个标识不同的实例绑定 | `core/object/object.cpp:2242-2276` | §5.3.3 |
| 引擎退出时先反初始化扩展的 CORE 级，再删除 GDExtensionManager，由此关闭扩展库；之后才删除 ResourceUID、IP 和 Time。对象析构时才调用各实例绑定的释放回调，所以扩展在这些对象和 GDExtension 对象上取的绑定，回调都调进已卸载的库。删除的单例仍留在 Engine 的单例表里，此前由 Main::cleanup 删除的服务器也是，只有 `unregister_singleton` 移除它们 | `main/main.cpp:360-362, 5397-5418, 5439, 5445`；`core/register_core_types.cpp:440-444, 492`；`core/extension/gdextension.cpp:875-877`；`core/object/object.cpp:2435-2440`；`core/config/engine.cpp:332-353, 380-388`；`core/core_bind.cpp:2048` | §5.3.6、§8.3.3 |
| 对象析构时静默断开它的所有信号连接 | `core/object/object.cpp:2402-2417` | §5.3.3、§5.3.5 |
| 引擎不记录对象的创建位置。退出时 `ObjectDB::cleanup` 只报泄漏的个数，加 `--verbose` 才逐个列出类和 ID，以及节点路径、资源路径或引用计数 | `core/object/object.cpp:2605-2641` | 0.5 规范 §6.7 |
| 连接信号和 debug 构建发出信号时，引擎按名字向脚本核对信号是否存在 | `core/object/object.cpp:1274-1279, 1600-1605` | §6.3.1、§6.3.4 |
| 信号连接以回调去掉 `bind` 后的基目标为键。再次连接同一目标时，本次带 `CONNECT_REFERENCE_COUNTED` 就把计数加一，否则报错并返回 `ERR_INVALID_PARAMETER`；表项保留首次的回调和标志。首次连接带计数标志时计数为 1，否则为 0。`disconnect` 先减计数，结果仍大于 0 就保留；目标不在表中时报错。`is_connected` 只看表中有没有该项 | `core/object/object.h:355-361, 413-418, 601`；`core/object/object.cpp:1585-1652, 1654-1672, 1695-1728` | §5.3.5、§6.3.4 |
| 发信号时，先在锁内拍下各连接的回调与标志，再对快照中带 `CONNECT_ONE_SHOT` 的各项做一次不强制的解除（计数大于 1 时只减一），然后才逐项投递，投递时只跳过已失效的回调。编辑器中带 `CONNECT_PERSIST` 的一次性连接不解除。整个过程不检查线程：回调在发信号的线程上同步调用；`CONNECT_DEFERRED` 推进当前线程覆盖设置的调用队列，没有覆盖时推进主线程队列 | `core/object/object.cpp:1270-1314, 1328, 1361-1367`；`core/object/message_queue.h:156` | §5.3.5、§5.3.6、§6.3.4 |
| 扩展经 `classdb_construct_object2` 或 `classdb_construct_object3` 构造的对象不经 `postinitialize_handler`，`_postinitialize` 不为它们分配信号互斥锁。连接、断开和发出信号时按对象的互斥锁加锁，锁为空就不加（godot#125308）。4.5.2 和 4.6.3 同样如此。godot#119985（`ad409c22`，4.9）起每个对象内含这把锁 | `core/extension/gdextension_interface.cpp:1663-1672`；`core/object/object.cpp:70-96, 191-196, 1271, 1588, 1702, 2451-2454` | §5.3.6、§6.3.4 |
| 按实例列出的属性族名字带 `/`，如元数据、主题覆盖和着色器参数。ClassDB 注册的属性名都不带 `/`（由 `extension_api.json` 核对） | `core/object/object.cpp:608`；`scene/gui/control.cpp:501-536`；`scene/resources/material.cpp:343` | §6.2、§7.1.2 |
| 有些节点类的 `_set` 还接受 ClassDB 没有登记、也不带 `/` 的名字，多为旧版本的属性名，如 `Label` 的 `align`、`Decal` 的 `extents`。`MissingNode`、`InstancePlaceholder` 和 `OpenXRCompositionLayer` 接受任何名字。全表是 `lean/Front/Check/Scene.lean` 的 `unlisted` | `scene/gui/label.cpp:1106`；`scene/3d/decal.cpp:277`；`scene/main/missing_node.cpp:35`；`scene/main/instance_placeholder.cpp:37`；`modules/openxr/scene/openxr_composition_layer.cpp:804` | §7.1.2 |
| 按名读写对象时，先交给脚本实例，再交给扩展类，最后才按 ClassDB 调 getter 和 setter。这个顺序出自开源时的第一个提交（`0b806ee0fc9`） | `core/object/object.cpp:198-224, 271-293` | §2.2、§6.3.2 |
| GDScript 实例对不是自身成员的名字都先调 `_set`、`_get`，引擎类的属性名也是。Object 的文档却说它们不处理内置属性（`29a3f56701`） | `modules/gdscript/gdscript.cpp:1610-1621, 1693-1702`；`doc/classes/Object.xml:39, 303` | §6.3.2 |
| Object 的文档说 `_get_property_list` 加入的属性不经过 `_validate_property`。GDScript 实例却让它们经过 | `doc/classes/Object.xml:369`；`modules/gdscript/gdscript.cpp:1827, 1857` | §6.3.2 |
| GDScript 的 `obj.prop` 按名读写，只对内置类型的成员用 validated 访问。对已知类的方法则直接调用 MethodBind，所以 `label.set_text(s)` 不经 `_set` | `modules/gdscript/gdscript_byte_codegen.cpp:848-883`；`modules/gdscript/gdscript_vm.cpp:1187, 1244, 2268-2308` | §6.2 |
| 引擎由方法信息算出 MethodBind 的 hash，依次混入有无返回值、参数个数、返回值和各参数的类型与类名、默认值个数及各默认值的 hash、const 与 vararg 标记。ClassDB 交给扩展的方法信息取自同一 MethodBind，扩展按类名、方法名和 hash 取 MethodBind | `core/object/method_info.cpp:88-117`；`core/object/method_bind.cpp:35-45`；`core/object/class_db.cpp:905-924, 1073-1100`；`core/extension/gdextension_interface.cpp:1633-1637` | §6.2 |
| 脚本实例交来的方法清单中，`GDExtensionMethodInfo.default_arguments` 按连续的 `Variant` 数组读；扩展类注册方法时，`GDExtensionClassMethodInfo` 的同名字段按 `Variant*` 指针数组读。接口描述对两者都写作 `GDExtensionVariantPtr*` | `core/object/method_info.h:76-89`；`core/object/script_language_extension.h:913-922`；`core/extension/gdextension.cpp:194, 227-233`；`core/extension/gdextension_interface.json:954-957, 2220-2223` | §6.3.2 |
| `Object::set`、`get` 按名读写时先问脚本实例，再问扩展类，最后问引擎类的成员。引擎类的成员表含属性、方法、枚举、整数常量和信号，非属性的名字也算处理过，不再往下问。脚本按名公开的成员与对象引擎类的成员重名时，两者在属性清单里各占一项而值都经 `get` 取自脚本，重新保存场景会丢掉引擎成员的值或写出两个同名的键（4.8 实跑：`extends Control` 的脚本带 `@export var text: int`，挂在 `Button` 上）。godotengine/godot#126277（12-23 未合并，目标 4.9）改为先问引擎类，届时丢的是脚本的值 | `core/object/object.cpp:198-269, 271-347, 349-393, 395-455, 558-601` | §6.3.1 |
| 对对象用 `in` 时，引擎按名字调用 `Object::get`，看是否找到。它与按名读取走同一条路，脚本实例分不清两者 | `core/variant/variant_op.h:1264-1278, 1301-1315` | §3.5.1、§6.3.2 |
| C# 绑定的引擎属性调用 getter 和 setter 方法 | `modules/mono/editor/bindings_generator.cpp:2796, 2814` | §6.2 |
| `set_script` 收到对象当前脚本实例所属的那个 `Script` 时直接返回：不删实例，不建新实例，不发 `script_changed`。换成别的脚本（含 null）时，先删旧实例，再建新实例，最后发 `script_changed`。对象的脚本取自脚本实例，没有实例时为 null。按名写 `script` 时先交给脚本实例，实例接走就不调 `set_script` | `core/object/object.cpp:204-211, 227-232, 1049-1077, 1088-1090` | §4.2.2、§5.3.1 |
| 引擎不给对象设置抽象脚本 | `core/object/object.cpp:1057` | §2.1.1 |
| 脚本是否登记为全局类由它的语言决定：编辑器向语言要全局类名，名字为空就不登记。扩展语言的 `_get_global_class_name` 返回的字典没有 `name` 时，名字为空 | `editor/file_system/editor_file_system.cpp:2095-2104, 2564-2582`；`core/object/script_language_extension.h:756-761` | §2.1.1 |
| 新建节点和新建脚本时选基类的对话框，列出 ClassDB 的类和已登记的全局类。脚本类沿登记的基类往上找，遇到未登记的名字就算不是所需基类的子类，不列出。所以继承泛型类的非泛型子类登记时，报的基类须是已登记的全局类或原生类 | `editor/gui/create_dialog.cpp:97-100, 208-214`；`editor/editor_data.cpp:1040-1056`；`editor/script/script_create_dialog.cpp:1014-1016` | §2.1.1 |
| 编辑器从 `res://addons` 逐层找插件：子目录里有 `plugin.cfg` 就算一个插件，不再往下找，否则接着找它的子目录。新建插件的对话框把插件建在 `res://addons/<子目录>/plugin.cfg`，按短名启用插件时也按这个位置找 | `editor/plugins/editor_plugin_settings.cpp:71-77, 199-213`；`editor/plugins/plugin_config_dialog.cpp:56, 156`；`editor/editor_node.cpp:4586-4591, 4684-4688` | §7.3.2 |
| PREDELETE 按逆序发出，先通知脚本实例，再通知原生类 | `core/object/object.cpp:140, 1009-1012` | §4.2.2 |
| RefCounted 在 PREDELETE 时引用计数已归零，再加引用会失败 | `core/object/ref_counted.cpp:94-95`；`core/templates/safe_refcount.h:137-147`；`core/variant/variant.cpp:1132-1136, 2539-2543` | §4.2.2 |
| 脚本语言的每帧回调在场景树处理完删除队列之后调用 | `main/main.cpp:5156-5159`；`core/object/script_language_extension.h:750`；`scene/main/scene_tree.cpp:736` | §5.3.6 |
| `_process` 和 `_physics_process` 的参数是 double | `scene/main/node.h:433-434` | §3.2.2 |
| `NOTIFICATION_PARENTED` | `scene/main/node.h:465` | §6.6.2 |
| `get_tree()` 在节点不在树中时报错并返回 null；`get_parent()`、`get_owner()` 没有父节点或 owner 时返回 null 而不报错 | `scene/main/node.h:558-561`；`scene/main/node.cpp:2118-2120, 2328-2330` | §6.2、§6.6.2 |
| `set_owner(null)` 清除 owner，不报错 | `scene/main/node.cpp:2305-2313` | §6.2、§6.6.2 |
| `set_owner()` 可把任一祖先设为 owner；设为不是祖先的节点时报错，owner 随后为 null | `scene/main/node.cpp:2303-2326` | §6.2、§6.6.2 |
| 节点移出 owner 的子树时 owner 被置为 null | `scene/main/node.cpp:391-396, 1799-1801` | §6.6.2 |
| owner 被释放时，它拥有的节点的 owner 被置为 null | `scene/main/node.cpp:299-302` | §6.6.2 |
| 节点在 PREDELETE 中从最后一个子节点起逐个删除子节点 | `scene/main/node.cpp:308-312` | §5.3.1 |
| 节点入树时，就绪同步传播完毕 | `scene/main/node.cpp:3410-3414` | §5.1.1、§5.1.2 |
| 子节点先于父节点就绪；节点重新入树时，未调用 `request_ready()` 就不再执行 `_ready` | `scene/main/node.cpp:326-337, 454, 3601-3604` | §5.1.1 |
| `queue_free` 把节点放入删除队列，在每个物理步和处理帧的末尾删除 | `scene/main/node.cpp:3503-3513`；`scene/main/scene_tree.cpp:667, 736, 1646-1661` | §5.3.1、§6.2 |
| Area3D 的 `body_shape_entered` 在物体的节点不在树中时以 null 作为节点参数 | `scene/3d/physics/area_3d.cpp:234-235` | §6.2 |
| 没有设为局部于场景的子资源，由场景的所有实例共用 | `scene/resources/packed_scene.cpp:789-790` | §7.1.2 |
| 实例化场景时，节点现有的值也是 Array 或 Dictionary，引擎才把存下的 Array 或 Dictionary 复制一份交给节点：类型相同时浅复制，不同时按节点的元素类型转换。packed 数组不复制，各实例与场景共用存下的那一个。只有继承场景为根节点存下的值先整个深复制。存下的值都经 `set` 交给节点，与按名写入走同一条路 | `scene/resources/packed_scene.cpp:298-309, 518-558, 570` | §6.6.3 |
| 实例化场景时，先设置保存的属性，再把节点加到父节点下。属性写入是否成功不检查 | `scene/resources/packed_scene.cpp:570, 619` | §6.5.2 |
| 被实例化或继承的场景先建好并设下自己存的值，外层场景再设下它存的值，每个值都经 `set` 写入 | `scene/resources/packed_scene.cpp:334-337, 570` | §6.6.1 |
| 节点引用以路径保存，实例化时解析 | `scene/resources/packed_scene.cpp:449-468` | §6.5.1 |
| 保存场景时只写节点当前属性列表中的属性 | `scene/resources/packed_scene.cpp:944-953` | §7.1.3 |
| 场景的根被实例化到另一个场景中时，owner 是外层场景的根 | `scene/resources/packed_scene.cpp:643-646, 1125-1127` | §6.6.2 |
| 编辑器给节点改名或移动节点时，更新场景中的 NodePath 属性和动画轨道 | `editor/docks/scene_tree_dock.cpp:2170-2275, 2277-2428`（调用在 `:2453, 2694`） | §7.1.3 |
| 移动节点时，编辑器在动作内部不发出信号 | `editor/docks/scene_tree_dock.cpp:2562-2704` | §7.1.3 |
| 提交动作时先退出动作再执行，执行中不能再追加操作 | `core/object/undo_redo.cpp:311-330` | §7.1.3 |
| 编辑器的撤销管理器在提交后发出 `history_changed` | `editor/editor_undo_redo_manager.cpp:298` | §7.1.3 |
| 若新动作与前一动作同名、`backward_undo_ops` 相同、合并方式为 `MERGE_ALL`，且距其创建或上次并入不足 800 毫秒，就并入前一动作并保留原有操作。每次并入都会重新计时 | `core/object/undo_redo.cpp:95, 114-115, 120` | §7.1.3 |
| 撤销管理器按动作的上下文对象选择撤销历史，被编辑场景中的节点进入该场景的历史 | `editor/editor_undo_redo_manager.cpp:63-105, 149-156` | §7.1.3 |
| 编辑器的撤销取全局、远程和当前场景三个历史中最后一步最晚的那个 | `editor/editor_undo_redo_manager.cpp:305-315, 509-538` | §7.1.3 |
| 节点入树和改名时，SceneTree 发出 `node_added` 和 `node_renamed`。撤销管理器只在 `commit_action` 中让 `is_committing_action()` 为真，撤销和重做都不经过它 | `scene/main/node.cpp:366, 1472`；`editor/editor_undo_redo_manager.cpp:252-297, 301-303` | §7.1.3 |
| 节点面板剪切时先把所选节点的副本放进剪贴板，再删除原节点；粘贴和粘贴为替换都加入剪贴板中节点的副本 | `editor/docks/scene_tree_dock.cpp:744-804, 4746, 4813` | §7.1.3 |
| 节点面板一次改名多个节点和批量改名时，建的动作带 `backward_undo_ops` | `editor/scene/scene_tree_editor.cpp:1792`；`editor/scene/rename_dialog.cpp:600` | §7.1.3 |
| `EditorInterface.save_scene` 和 `save_scene_as` 都只保存当前显示的场景 | `editor/editor_interface.cpp:784-798`；`editor/editor_node.h:1010-1016`；`editor/editor_node.cpp:2540-2543`；`editor/editor_data.cpp:845-848` | §7.1.3 |
| 编辑器默认开启安全保存。Windows 上的写入先进同目录的临时文件，关闭文件时才替换目标。替换失败只打印错误：`close()` 不返回结果，`get_error()` 也不变 | `editor/settings/editor_settings.cpp:691`；`editor/editor_node.cpp:8635`；`drivers/windows/file_access_windows.cpp:197-216, 245-277` | §7.1.3 |
| 扩展清单的 `compatibility_minimum` 不高于引擎版本即可加载。`compatibility_maximum` 可以不写，不写就没有上限 | `core/extension/gdextension_library_loader.cpp:346-360, 362-363` | [总述](spec/README.md) |
| Web 导出开启 Extensions Support 时使用带动态链接的模板；跨域隔离响应头只在开启线程支持时需要 | `platform/web/export/export_plugin.cpp:374`；`platform/web/export/export_plugin.h:59-73`；`platform/web/doc_classes/EditorExportPlatformWeb.xml:93-95` | [总述](spec/README.md) |
| 导出插件的钩子 `_export_begin`、`_export_file`、`_export_end` 没有返回值。插件经 `get_export_platform()` 调 `add_message` 报告的问题只记入平台的消息表并按级别打印。引擎的导出代码在导出途中不读这张表，所以导出照常进行，插件用 `skip()` 跳过、用 `add_file` 加入的文件照常处理。读它的只有导出结束后的结果窗口、命令行导出和一键部署 | `editor/export/editor_export_plugin.h:132-134`；`editor/export/editor_export_plugin.cpp:364, 386-390`；`editor/export/editor_export_platform.h:263-282, 308-314`；`editor/export/editor_export_platform.cpp:1504-1545, 2743`；`editor/run/editor_run_native.cpp:151-155` | §7.1.2 |
| 导出结束后，导出窗口在导出函数返回错误或消息中有 `EXPORT_MESSAGE_ERROR` 时显示失败。命令行导出（`--export-release`、`--export-debug`、`--export-pack`、`--export-patch`）只看导出函数的返回值：返回错误时以非零退出码结束；否则消息最严重达到警告（含错误）时打印 “completed with warnings”，仍以 0 退出 | `editor/export/editor_export_platform.cpp:121-150`；`main/main.cpp:4178-4197`；`editor/editor_node.cpp:1447-1494` | §7.1.2 |
| 导出插件的 `_get_export_option_warning` 返回的文字经 `_has_valid_export_configuration` 只并入 `can_export` 的错误文本，不使它失败。`can_export` 成功时，导出窗口把这段文字显示为警告，命令行导出不打印它 | `editor/export/editor_export_plugin.cpp:165-184`；`editor/export/editor_export_platform.cpp:2525-2541`；`editor/export/project_export.cpp:409-423`；`editor/editor_node.cpp:1465-1476` | §7.1.2 |
| 插件交给平台的文件保存失败时，导出中止并返回错误：`add_file` 加入的文件和 `add_shared_object` 加入的共享库交给平台时出错，`export_project_files` 即返回错误；桌面平台复制插件加入的共享库失败时报 `EXPORT_MESSAGE_ERROR` 并返回错误。Android、Web 和 iOS 怎样处理插件加入的共享库未核 | `editor/export/editor_export_platform.cpp:1373-1393, 1434-1438, 1511-1526, 2326-2331`；`editor/export/editor_export_platform_pc.cpp:385-419` | §7.1.2 |
| GDScript 通过 Script 的反射接口为其他语言的全局类定型 | `modules/gdscript/gdscript_analyzer.cpp:819-833, 4342-4383, 6067-6076` | §7.3.1 |
| GDScript 对 self 和内置类型以外的对象调用未知方法，只给不安全访问的警告 | `modules/gdscript/gdscript_analyzer.cpp:3808-3815` | §7.3.1 |
| GDScript 的 `extends` 写路径、全局类名或单例 autoload 名时，目标不是 `.gd` 文件就报错，依次为“"…" is not a GDScript.”“Global class … is not a GDScript.”和“Singleton … is not a GDScript.”，不当作 GDScript 解析 | `modules/gdscript/gdscript_analyzer.cpp:443-446, 480, 499-502, 506-508` | §7.3.1 |
| GDScript 要求具体子类实现抽象方法，禁止构造抽象类和经 `super` 调用抽象方法 | `modules/gdscript/gdscript_analyzer.cpp:1557-1576, 3688-3701` | §2.1.1 |
| GDScript 的覆盖检查允许返回类型协变、参数类型逆变。覆盖方法能接受的实参个数须涵盖原方法，因此可多出带默认值的参数或剩余参数 | `modules/gdscript/gdscript_analyzer.cpp:1906-1947` | §2.6.3 |
| GDScript 的静态检查要求带类型的 Array、Dictionary 的元素类型完全相同，一边没有类型时不检查 | `modules/gdscript/gdscript_analyzer.cpp:6441-6455` | §2.6.2 |
| GDScript 的单引号和双引号字符串与三引号的一样可以跨行，换行原样计入值，`\r` 也计入。行尾的 `\` 和其后的 `\n` 不计入；行以 `\r\n` 结束时，`\` 之后只略去 `\r`，`\n` 计入 | `modules/gdscript/gdscript_tokenizer.cpp:1009-1022, 1094-1114` | §1.3.2 |
| GDScript 和 `FileAccess::get_file_as_string()` 读文件时保留 `\r`；脚本编辑器的文本框去掉 `\r`，所以编辑器保存的脚本只有 `\n` | `modules/gdscript/gdscript.cpp:1162-1163`；`core/io/file_access.cpp:929-930`；`scene/gui/text_edit.cpp:10052-10053` | §1.1、§1.3.2 |
| GDScript 把以 `##` 开头的注释行（含 `###`）当作文档。紧贴在声明或其注解上方的一段，或写在声明同一行之后的一条，说明该声明。局部变量和常量也是如此。第一个成员之前的第一段说明类 | `modules/gdscript/gdscript_parser.cpp:842-862, 1079-1112, 2206-2239, 4070-4079` | §1.1 |
| GDScript 的 `PI`、`TAU`、`INF`、`NAN` 是可被声明遮蔽的全局常量 | `modules/gdscript/gdscript.cpp:2163-2166`；`modules/gdscript/gdscript_tokenizer.cpp:202-207` | §2.3、§3.5.3 |
| GDScript 直接调用一个名字时，依次找内置类型构造、GDScript 自有工具函数和引擎工具函数，最后才找类的成员。同名的类方法要写出接收者才能调到 | `modules/gdscript/gdscript_analyzer.cpp:3317-3328, 3509, 3560, 3626-3629` | §2.3 |
| GDScript 的 `Color8`、`convert`、`type_exists`、`inst_to_dict`、`dict_to_inst` 在禁用弃用功能的构建中不存在，文档给出替代写法 | `modules/gdscript/gdscript_utility_functions.cpp:573-586`；`modules/gdscript/doc_classes/@GDScript.xml:14, 61, 77, 106, 269` | §3.5.3 |
| `Color8()` 调用 `Color.from_rgba8()`，两者的透明度参数都默认为 255。`type_exists()` 与 `ClassDB.class_exists()` 调用同一个引擎函数 | `modules/gdscript/gdscript_utility_functions.cpp:113-117, 333-345, 584-585`、`core/variant/variant_call.cpp:2404`、`core/core_bind.cpp:1611-1613` | §3.5.3 |
| GDScript 的 `is_instance_of` 的第二个参数可以是 `TYPE_*` 常量、原生类或脚本，三者都可以是变量中的值 | `modules/gdscript/gdscript_utility_functions.cpp:455-507` | §3.1.3 |
| GDScript 中 `is_instance_of` 的第二个参数是 `TYPE_*` 常量时，只比较值的 Variant 类型，不查对象是否已释放，所以 `is_instance_of(freed, TYPE_OBJECT)` 为真。第二个参数是类或脚本时，对已释放的值报错。值为 null 或不是对象时得到假，此前不查第二个参数是不是类或脚本 | `modules/gdscript/gdscript_utility_functions.cpp:458-463, 472-478, 480-506` | §3.1.3 |
| `typeof` 只返回 Variant 中记下的类型，所以已释放对象仍得 `TYPE_OBJECT`。已释放对象转为文本是 `<Freed Object>` | `core/variant/variant_utility.cpp:846-848`；`core/variant/variant.h:386-388`；`core/variant/variant.cpp:1740-1743` | §3.1.3 |
| 由空 Object 指针构造的 Variant，类型仍是 OBJECT。因此引擎返回的空对象 `v` 经 `typeof(v)` 得 `TYPE_OBJECT`，GDScript 的 `is_instance_of(v, TYPE_OBJECT)` 也为真 | `core/variant/variant.cpp:2536-2544`；`modules/gdscript/gdscript_utility_functions.cpp:458-463` | §3.1.3、§4.4.2 |
| GDScript 中作为值的原生类是 `GDScriptNativeClass` 对象，这个类不登记也不暴露给扩展 | `modules/gdscript/gdscript_compiler.cpp:110-114` | §2.3 |
| GDScript 的 `@warning_ignore` 遇到不认识的警告名时报错 | `modules/gdscript/gdscript_parser.cpp:5138-5140` | §2.5 |
| GDScript 的 `@warning_ignore` 按行忽略警告，从注解所在行到所注语句或声明的开头部分结束；`@warning_ignore_start` 忽略到同名的 `@warning_ignore_restore` | `modules/gdscript/gdscript_parser.cpp:301-304, 5143-5201, 5211-5240` | §2.5 |
| Windows 和 macOS 的可执行文件以 8 MiB 的栈链接，带 sanitizer 的构建为 30 MiB | `platform/windows/detect.py:14-16, 575-578, 778-781`；`platform/macos/detect.py:11-13, 225-228` | §8.3.2 |
| 除 Apple 平台外，`Thread` 创建线程时不指定栈大小，所以 Windows 上的线程用可执行文件的栈大小，Linux 上用 C 库的默认值（glibc 取 `RLIMIT_STACK`，通常为 8 MiB） | `core/os/thread.cpp:72-77`；`core/os/thread.h:53-60`；`thirdparty/mingw-std-threads/mingw.thread.h:191` | §8.3.2 |
| macOS 和 iOS 上 `Thread` 的栈为 1 MiB，未优化的构建 2 MiB，带 ASan 或 TSan 的 4 MiB | `drivers/apple/thread_apple.cpp:109-122`；`platform/macos/platform_thread.h:33` | §8.3.2 |
| 没有脚本文档缓存时，编辑器在 `loader_thread` 上加载项目中的每个脚本，取其文档 | `editor/doc/editor_help.cpp:3182-3184, 3244-3253, 3265-3299`；`editor/doc/editor_help.h:191` | §8.3.2 |
| GDScript 的静态检查允许 String 与 StringName、NodePath 双向隐式转换，不允许 StringName 与 NodePath 之间转换 | `modules/gdscript/gdscript_analyzer.cpp:6432-6436`；`core/variant/variant.cpp:607-615, 763-778` | §3.1.1 |
| GDScript 不允许带类型容器嵌套，即元素类型不能再是带类型容器 | `modules/gdscript/gdscript_parser.cpp:3890-3891` | §6.1.2 |
| GDScript 的剩余参数只能是元素为 Variant 的 Array | `modules/gdscript/gdscript_analyzer.cpp:1816-1823` | §1.4.1 |
| GDScript 从其他语言的方法信息中读取 `METHOD_FLAG_VARARG` | `modules/gdscript/gdscript_analyzer.cpp:6114-6117` | §6.3.2 |
| GDScript 的方法信息不列剩余参数，只带 `METHOD_FLAG_VARARG`。函数入口把多出的实参装进新的 Array | `modules/gdscript/gdscript_compiler.cpp:2373-2376`；`modules/gdscript/gdscript_vm.cpp:595-604` | §6.3.2 |
| GDScript 的函数和 lambda 可以有剩余参数，信号不能 | `modules/gdscript/gdscript_parser.cpp:1569-1592, 1704-1751, 3751` | §1.4.1、§3.4.1 |
| GDScript 把默认值编进被调函数的开头，每次调用从第一个省略的参数处求值。默认值可读前面的参数。方法信息中，不是常量的默认值记为 null | `modules/gdscript/gdscript_compiler.cpp:2459-2477`；`modules/gdscript/gdscript_vm.cpp:2782-2785`；`modules/gdscript/gdscript_parser.cpp:1718-1749`；`modules/gdscript/gdscript_analyzer.cpp:1808-1811` | §4.1.1、§6.3.2 |
| GDScript 的方法调用先从左到右求实参，再求接收者 | `modules/gdscript/gdscript_compiler.cpp:618-625, 693-696` | §4.1.1 |
| GDScript 把 `new` 当作静态的 `_init` 检查；`new` 由 GDScript 自己绑定，Script 基类没有 | `modules/gdscript/gdscript_analyzer.cpp:6020-6023`；`modules/gdscript/gdscript.cpp:1091` | §7.3.1 |
| GDScript 的 `new` 构造原生对象，从基类到本类运行各类的成员初始化式，再把实参交给继承链上最近的 `_init` | `modules/gdscript/gdscript.cpp:131-158, 176-190, 202-255` | §5.1.1、§5.1.2 |
| GDScript 不按覆盖规则检查 `_init` 的签名 | `modules/gdscript/gdscript_analyzer.cpp:1837-1886` | §2.2 |
| 引擎附加 GDScript 脚本时不带实参调用 `_init`，调用失败则不创建脚本实例 | `modules/gdscript/gdscript.cpp:188-195, 407-426` | §5.1.2 |
| GDScript 把没有报告 `_init` 的其他语言的脚本当作只有无参的构造 | `modules/gdscript/gdscript_analyzer.cpp:6067-6093` | §7.3.1 |
| C# 脚本的方法列表只有普通方法，不含构造器 | `modules/mono/editor/Godot.NET.Sdk/Godot.SourceGenerators/ScriptMethodsGenerator.cs:130-134`；`modules/mono/csharp_script.cpp:2710-2723` | §7.3.1 |
| C# 脚本的 `new` 是变参方法，它取第一个参数个数与实参个数相同的构造器，不分可见性，也不看参数类型。找不到、转换失败或构造器抛异常时返回 null，调用状态仍是 `CALL_OK`。挂脚本时按零个实参构造 | `modules/mono/csharp_script.cpp:2361, 2602-2611, 2622-2656, 2678`；`modules/mono/glue/GodotSharp/GodotSharp/Core/Bridge/ScriptManagerBridge.cs:126-143, 165-168` | §7.3.1 |
| C# 脚本不提供常量：`get_constants` 用基类的空实现，`_get` 只认 `script/source` | `core/object/script_language.h:196`；`modules/mono/csharp_script.cpp:2329-2335` | §7.3.1 |
| 编辑器构建中，C# 脚本的属性列表只有加了 `[Export]` 的字段和属性 | `modules/mono/csharp_script.cpp:2226-2231, 2960-2969` | §7.3.1 |
| GDScript 的脚本对象按名字调用静态函数，读取常量、静态变量和静态函数 | `modules/gdscript/gdscript.cpp:935-950, 972-1008` | §7.3.1 |
| GDScript 实例从自己的脚本往上按名字查找方法，包括静态函数 | `modules/gdscript/gdscript.cpp:1965-1983` | §2.3 |
| 在实例上调用静态方法，GDScript 默认只给警告 | `modules/gdscript/gdscript_analyzer.cpp:3757-3761`；`modules/gdscript/gdscript_warning.h:132` | §2.3 |
| GDScript 把 enum 的值转为 int 不提示，把 int 转为 enum 给出默认开启的警告。它不把一个 enum 转为另一个。`as` 把 int 转为 enum 时不做检查 | `modules/gdscript/gdscript_analyzer.cpp:3892-3895, 6388-6398, 6437-6440, 6459-6468`；`modules/gdscript/gdscript_warning.h:141` | §2.1.4、§3.1.1 |
| GDScript 把 enum 名作为从各值的名字（String）到值的只读 Dictionary；若 enum 不含值 0，其变量仍默认从 0 开始并给出警告 | `modules/gdscript/gdscript_analyzer.cpp:1187-1223, 2280-2290` | §2.1.4、§2.2 |
| `get_keycode_with_modifiers()` 给出带修饰键位的 Key，不在 enum 的值之中 | `core/input/input_event.cpp:399-401` | §2.1.4 |
| GDScript 把作为值的脚本定型为它的类，以 preload 脚本初始化的常量可作类型 | `modules/gdscript/gdscript_analyzer.cpp:902-921, 5842-5852` | §2.3 |
| GDScript 的常量在类型是元类型或值是脚本时可作类型，局部常量与成员常量都如此。全局类名和原生类名作值时得到元类型，所以 `const A = Foo`、`const A = Node` 之后可写 `var x: A`。内置类型名不能单独作值，`const A = int` 是编译错误。`extends` 只在外层类的常量中找，不找本类的常量 | `modules/gdscript/gdscript_analyzer.cpp:543-570, 721-748, 889-925, 4627-4645` | §2.3 |
| GDScript 中作为值使用的 GDScript 类是 GDScript 对象 | `modules/gdscript/gdscript_analyzer.cpp:6509-6511` | §2.3 |
| 对象没有脚本实例时，`callp` 只查找引擎注册的方法，所以 Script 资源上的静态方法找不到 | `core/object/object.cpp:882-909` | §7.3.1、§7.3.2 |
| GDScript 的类型标注不能引用其他语言类所定义的类型 | `modules/gdscript/gdscript_analyzer.cpp:964-966` | §7.3.1、§7.3.2 |
| GDScript 不把其他语言类的常量当作常量表达式 | `modules/gdscript/gdscript_analyzer.cpp:4385-4394` | §7.3.1、§7.3.2 |
| GDScript 把其他语言类的常量定型为其值种类的元类型，其后的 `.` 只查该内置类型自己的常量，所以经类读不到 enum 的值 | `modules/gdscript/gdscript_analyzer.cpp:4144-4155, 4385-4393` | §7.3.1、§7.3.2 |
| GDScript 的常量初始化式必须是常量表达式 | `modules/gdscript/gdscript_analyzer.cpp:2197-2204` | §3.6.3 |
| GDScript 在编译期求值两边都是常量的运算，求值无效时报错 | `modules/gdscript/gdscript_analyzer.cpp:3187-3205` | §3.6.3 |
| GDScript 只在实参都是常量时把三种调用当作常量：非共享内置类型的构造、登记为常量的自有工具函数（含 `Color8`）和 math 类引擎工具函数。方法调用不在其中，模式中的调用又须是常量。所以 `Color8()` 可用于 `const` 和 `match` 模式，`Color.from_rgba8()` 两处都报错：12-15 在 4.8 官方编辑器上实测如此 | `modules/gdscript/gdscript_analyzer.cpp:3336, 3516, 3567, 2197-2204, 2525-2542`；`modules/gdscript/gdscript_utility_functions.cpp:584` | §3.6.3、§7.3.2 |
| `Color.from_rgba8()` 把四个 `int64_t` 实参各除以 `255.0f`，不检查范围，没有报错的路径 | `core/math/color.cpp:478-480` | §3.6.3 |
| GDScript 在编译期对常量取下标，取不到时报错；字典字面量中重复的常量键是编译错误 | `modules/gdscript/gdscript_analyzer.cpp:3919-3921, 4987-4994` | §3.6.3 |
| GDScript 把常量中的数组和字典逐层设为只读 | `modules/gdscript/gdscript_analyzer.cpp:5387-5434` | §3.6.3 |
| GDScript 只为 GDScript 写的 autoload 定型 | `modules/gdscript/gdscript_analyzer.cpp:835-855, 4650-4687` | §7.3.1 |
| GDScript 的方法调用出错时，如对象没有这个方法，debug 构建在调用处报错并中止当前函数；release 构建不检查调用的结果，接着执行。迁移报告据此说明调用本语言类静态方法的 GDScript 怎样失效（`ClassAccess::breaks()`） | `modules/gdscript/gdscript_vm.cpp:1964-2016` | §7.3.1、§7.3.2 |
| GDScript 的类型中可以写 autoload 名，指它的脚本的类；场景 autoload 指根节点的脚本 | `modules/gdscript/gdscript_analyzer.cpp:835-865` | §2.3、§6.6.2 |
| 编辑器拒绝与全局脚本类同名的 autoload | `editor/settings/editor_autoload_settings.cpp:98` | §2.1.1 |
| 游戏启动时，引擎把每个单例 autoload 节点以其名字登记为各脚本语言的全局常量；GDScript 运行时从全局数组读它 | `main/main.cpp:4601-4603`；`modules/gdscript/gdscript_compiler.cpp:420-428`；`modules/gdscript/gdscript_vm.cpp:3794-3803` | §6.6.2 |
| GDScript 中以调用函数的写法调用 Callable 变量是编译错误，提示改用 `.call()` | `modules/gdscript/gdscript_analyzer.cpp:3799-3803` | §3.3 |
| GDScript 中不加 await 把协程调用当值使用是编译错误，作为语句时只是警告 | `modules/gdscript/gdscript_analyzer.cpp:3834-3842` | §3.4.2 |
| GDScript 中 `?` 是语法错误 | `modules/gdscript/gdscript_parser.cpp:3846-3847` | §1.3.3 |
| GDScript 的前缀 `!` 是逻辑非 | `modules/gdscript/gdscript_parser.cpp:2977-2979` | §1.5 |
| GDScript 的 `**` 左结合，优先级高于一元 `-` | `modules/gdscript/gdscript_parser.h:1489-1491`；`modules/gdscript/gdscript_parser.cpp:2956, 3015` | §1.5 |
| GDScript 中内部类名、`class_name` 的名字、enum 名和函数名之后不能接 `[` | `modules/gdscript/gdscript_parser.cpp:964, 1005-1010, 1616, 1822` | §1.4.2 |
| GDScript 中不写 `extends` 的内部类继承 RefCounted，`extends` 可以写在类体第一行 | `modules/gdscript/gdscript_analyzer.cpp:427-431`；`modules/gdscript/gdscript_parser.cpp:974-980` | §1.4.1、§2.1.1 |
| GDScript 的内部类按裸名解析外层类的常量、enum 和内部类，不解析其静态函数和静态变量 | `modules/gdscript/gdscript_analyzer.cpp:4293, 4313, 4334-4335` | §2.3 |
| GDScript 中的裸名先在本类、脚本基类和外层类中找。然后在原生基类的属性、方法、信号、enum 和整数常量中找。类型中的裸名也可以是原生基类的 enum | `modules/gdscript/gdscript_analyzer.cpp:334-345, 866-868, 4249-4339, 4397-4451` | §2.3 |
| GDScript 解析类型时，全局类名先于本文件的内部类和 enum，名字是本文件的 `class_name` 时取本类；解析值时，本类的成员先于全局类名 | `modules/gdscript/gdscript_analyzer.cpp:819-821, 876, 4544-4551, 4643-4645` | §2.3 |
| GDScript 中类的变量、常量、信号、enum、匿名 enum 值和内部类与引擎类或内置类型同名是编译错误。具名 enum 的值不是类的成员，不受检查。局部变量和参数与它们同名只给出警告，函数名不检查 | `modules/gdscript/gdscript_analyzer.cpp:278-287, 1800, 2305, 2314, 2448, 2553, 6186-6212` | §2.3 |
| GDScript 中类的变量、常量、信号、enum 和匿名 enum 值与原生基类的信号、属性或整数常量同名是编译错误，名为 `script` 也是。源码对内部类也调用这项检查（第 1276 行），但走不到：第 1018 行见成员的类型已经定下就返回。4.8-stable 实测：继承 `Node` 的脚本可以声明 `class name:`、`class ready:`、`class NOTIFICATION_READY:` 和 `class script:` | `modules/gdscript/gdscript_analyzer.cpp:257-278, 1018, 1079, 1139, 1150, 1179, 1242, 1258, 1276`；`modules/gdscript/gdscript_parser.cpp:1644, 1662` | §2.2 |
| 每个对象都有 `free`。它登记时不带虚方法标志，API 描述也没有列出它。`Object::callp` 在查脚本之前就处理这个名字。4.8-stable 实测：GDScript 允许声明 `func free()`、`var free` 和 `signal free`；`o.free()`、`o.call("free")`、类中直接写的 `free()` 和取作值再调用，执行的都是引擎的删除；自己声明的方法只有派生类写 `super.free()` 时才运行；`self.free()` 是编译错误 | `core/object/object.cpp:854-878, 1990`；`core/object/class_db.cpp:1667-1679`；`modules/gdscript/gdscript_analyzer.cpp:3844-3850` | §2.2 |
| GDScript 中类的变量、常量、信号、enum、匿名 enum 值和函数与脚本基类的变量、常量、信号、enum、匿名 enum 值或内部类同名是编译错误。函数可以覆盖基类的函数，其他成员不能与基类的函数同名。内部类与它们同名能编译：源码里有这项检查（第 1276 行），与上面原生基类的一样走不到（第 1018 行），4.8-stable 实测如此。加这项检查的 godot#52071 写明要管内部类 | `modules/gdscript/gdscript_analyzer.cpp:237-255, 293-307, 1018, 1276` | §2.2 |
| GDScript 的内部类是单独的脚本，没有资源路径和全局名，列在外层类的常量中 | `modules/gdscript/gdscript.cpp:1095-1097`；`modules/gdscript/gdscript_parser.h:798-800`；`modules/gdscript/gdscript_compiler.cpp:3010` | §2.1.1、§2.3 |
| GDScript 内部类的脚本把自己的名字存在 `local_name` 中，只有内联的 C++ 函数读取它，`Script` 和 `GDScript` 绑定的方法都不返回它。GDScript 在调试构建中的运行时错误按这个名字写内部类，如 `RefCounted (Circle)`、`Array[Circle]` | `modules/gdscript/gdscript_compiler.cpp:3118`；`modules/gdscript/gdscript.h:228`；`core/object/script_language.cpp:163-198`；`modules/gdscript/gdscript.cpp:1090-1092, 1371-1391`；`modules/gdscript/gdscript_vm.cpp:53-91` | §4.1.3 |
| GDScript 的内部类中不能写 `class_name`、`@tool`、`@icon` 和 `@static_unload` | `modules/gdscript/gdscript_parser.cpp:146-149, 1221, 1876-1878` | §1.4.1、§2.5 |
| 抽象方法的声明不写冒号 | `modules/gdscript/gdscript_parser.cpp:1790-1791` | §1.4.1 |
| `@abstract` 注解，不能用于 static 方法 | `modules/gdscript/gdscript_parser.cpp:4504-4528` | §2.1.1、§2.5 |
| 剩余参数只能是最后一个参数，不能有默认值 | `modules/gdscript/gdscript_parser.cpp:1723-1730` | §1.4.1 |
| GDScript 的表达式中不能出现 `...` | `modules/gdscript/gdscript_parser.cpp:4348` | §1.4.1 |
| GDScript 的类型只能以标识符或 `void` 开头 | `modules/gdscript/gdscript_parser.cpp:3861-3873` | §1.4.1 |
| GDScript 的 lambda 含 await 时即为协程，不加标记 | `modules/gdscript/gdscript_parser.cpp:3235-3237, 3738-3739` | §3.4.2 |
| match 的模式 | `modules/gdscript/gdscript_parser.cpp:2511-2735` | §1.6 |
| GDScript 的 match 中，字面量和表达式模式先比较类型，String 与 StringName 视为相同，再比较值 | `modules/gdscript/gdscript_compiler.cpp:1455-1495, 1554-1580` | §3.8、§4.5.3 |
| `as` 转为对象类型失败时得到 null | `modules/gdscript/gdscript_vm.cpp:1665-1666` | §3.1.3 |
| GDScript 把不是对象的值 `as` 转为对象类型时，debug 构建报错，release 构建原样交出这个值 | `modules/gdscript/gdscript_vm.cpp:1658-1669` | §3.1.3 |
| GDScript 的 `is Array[T]` 要求数组的类型完全一致；把数组赋给带类型的变量时也这样要求，否则报错 | `modules/gdscript/gdscript_vm.cpp:842-858, 1442-1469` | §3.1.3 |
| GDScript 的数组和字典字面量本身无类型，编译为无类型的容器。只在去处是带类型容器时按它定型：变量初值、`return`、赋值、实参和 `as` 的目标。二元运算先各自定型两个操作数，不给字面量期望类型 | `modules/gdscript/gdscript_analyzer.cpp:2185-2194, 2620-2625, 2761-2774, 3013-3018, 3158-3160, 3705-3719, 3874-3881`；`modules/gdscript/gdscript_compiler.cpp:518-522` | §3.2.1、§3.2.3 |
| GDScript 的 `for x: T in` 在 `T` 不是 Variant 时，以 `T` 给直接写在 `in` 后的字面量定型：数组字面量取 `T` 作元素类型，字典字面量取 `T` 作键类型。常量元素先转换为 `T`，与 `T` 两向都不相容的元素是编译错误。`T` 是 Variant 时字面量仍无类型 | `modules/gdscript/gdscript_analyzer.cpp:2408-2430, 2787-2826, 2840-2866` | §3.2.4、§3.7.3 |
| GDScript 给二元运算定型时，一边是 Variant 就得 Variant，只标为不安全，不报错。否则按两边的内置类型查运算表，枚举值算作 int，不看容器的元素类型；只有元素类型相同的两个带类型 Array 相加时，结果保留元素类型 | `modules/gdscript/gdscript_analyzer.cpp:3227-3238, 6342-6383` | §3.5.1 |
| GDScript 允许把 `Array`（含数组字面量）隐式转为各 Packed 数组，逐个转换元素 | `modules/gdscript/gdscript_analyzer.cpp:6432-6436`；`core/variant/variant.cpp:797-874, 2103-2113` | §3.2.1 |
| GDScript 对已释放的对象做 `is` 时报错并中止，release 构建也一样；做 `as` 时只在 debug 构建中报错 | `modules/gdscript/gdscript_vm.cpp:905-912, 1653-1657` | §3.1.3 |
| GDScript 调用引擎方法时，debug 构建只检查基对象是否已释放，实参原样交出。引擎从实参取对象指针时不查它是否存活，所以已释放的对象以悬空指针传入 | `modules/gdscript/gdscript_vm.cpp:2039-2048, 2065`，`core/variant/variant.cpp:2052-2058` | §6.1.1 |
| GDScript 中，局部变量、常量、`for` 的循环变量和 match 的绑定不能与外层块的局部变量或参数同名。参数是函数体的局部变量 | `modules/gdscript/gdscript_parser.cpp:1745, 1749, 2000-2004, 2010-2019, 2358-2362, 2623-2624, 4388-4396` | §2.3 |
| GDScript lambda 的函数体以外面的块为父块，声明其参数时不检查外面的名字 | `modules/gdscript/gdscript_parser.cpp:1742-1749, 3744-3746` | §2.3 |
| `as` 转为内置类型时按构造函数转换，转换失败只在 debug 构建中报错 | `modules/gdscript/gdscript_vm.cpp:1630-1638` | §3.1.3 |
| GDScript 在运行时遇到运算表中没有的组合时报错。运算数类型与首次执行时不同的情况只在 debug 构建中检查，release 构建得到 null | `modules/gdscript/gdscript_vm.cpp:756-761, 784-806` | §3.5.1 |
| `for` 可以遍历 float 和向量 | `modules/gdscript/gdscript_vm.cpp:3093-3230` | §3.7.3 |
| 遍历对象时，`_iter_init` 和 `_iter_next` 收到装着状态的单元素 Array，返回真时继续。`_iter_get` 收到状态本身。调用后 Array 的长度不为 1 即为出错 | `core/variant/variant_setget.cpp:1368-1396, 1602-1631, 1798-1823`；`modules/gdscript/gdscript_vm.cpp:3356-3402, 3719-3765` | §3.7.3、§4.5.2 |
| Object 在编辑器构建中把 `_iter_init`、`_iter_next`、`_iter_get` 登记为虚函数 | `core/object/object.cpp:2017, 2044-2055` | §3.7.3 |
| GDScript 编译遍历对象的 `for` 时只查找 `_iter_get`，以它的返回类型为循环变量的类型。编辑器构建中 Object 的虚函数也算找到 | `modules/gdscript/gdscript_analyzer.cpp:2387-2399, 6096-6109`；`core/object/class_db.cpp:1016-1020` | §3.7.3 |
| GDScript 的 `range()` 步长为 0 时报错，`for` 中的 `range()` 则一次也不循环。两处都把 float 参数转为 int | `modules/gdscript/gdscript_utility_functions.cpp:141-143, 193`；`modules/gdscript/gdscript_vm.cpp:3420`；`modules/gdscript/gdscript_byte_codegen.cpp:1599-1613` | §3.5.3、§4.5.2 |
| PackedDataContainer 是引擎中唯一定义 `_iter_*` 的类，已标为弃用 | `core/io/packed_data_container.cpp:359-361, 386-388`；`doc/classes/PackedDataContainer.xml:2` | §3.7.3 |
| GDScript 的 `assert` 失败时报“Assertion failed” | `modules/gdscript/gdscript_vm.cpp:3873-3899` | §4.1.1 |
| GDScript 的 await 接受任意 Signal 值 | `modules/gdscript/gdscript_vm.cpp:2585-2599` | §3.4.3 |
| 在 GDScript 中，对返回类型既非协程、也非 Variant 或 Signal 的调用使用 await 会触发“多余的 await”警告 | `modules/gdscript/gdscript_analyzer.cpp:3150-3155` | §3.4.2 |
| await 的结果不经检查写入按被等待者返回类型定型的临时变量 | `modules/gdscript/gdscript_vm.cpp:2668-2669`；`modules/gdscript/gdscript_compiler.cpp:770` | §5.3.4 |
| Variant 赋给有类型的变量时，只在 debug 构建中检查类型 | `modules/gdscript/gdscript_vm.cpp:1421-1432` | §4.1.1 |
| 挂起的 GDScript 函数状态不复制 self，只以裸指针指向实例 | `modules/gdscript/gdscript_vm.cpp:2608-2624` | §4.3.1、§5.3.1 |
| GDScript 每次调用把实例装进 Variant 作为 self，RefCounted 在 PREDELETE 中因此得到 null；调用自己的方法以它为接收者 | `modules/gdscript/gdscript_vm.cpp:617-618`；`modules/gdscript/gdscript_byte_codegen.cpp:1356-1377` | §4.2.2、§4.3.1 |
| GDScript 在每条语句结束和每个块开始时，清空可能含对象的临时值 | `modules/gdscript/gdscript_byte_codegen.cpp:135-147, 1925-1934`；`modules/gdscript/gdscript_compiler.cpp:1896, 2277` | §4.3.1 |
| GDScript 离开块时清空其中可能含对象的局部变量；循环体的局部变量到循环结束才清空 | `modules/gdscript/gdscript_compiler.cpp:1882-1889, 2104-2116` | §4.3.1 |
| GDScript 在循环内逐轮清空局部变量的代码被注释掉，标为 TODO | `modules/gdscript/gdscript_compiler.cpp:2107, 2141` | §4.3.1 |
| GDScript 把 `match` 的被匹配值和 `for` 遍历的值存入局部变量，在分支和循环执行期间一直持有 | `modules/gdscript/gdscript_compiler.cpp:1910-1925`；`modules/gdscript/gdscript_byte_codegen.cpp:1577, 1584-1591` | §4.3.1 |
| GDScript 出错后，debug 构建按返回类型构造默认值返回，release 构建返回 null | `modules/gdscript/gdscript_vm.cpp:3960-3984`（debug）；`:496, 3986`（release） | §4.1.3 |
| GDScript 的 `debug/settings/gdscript/max_call_stack` 默认 1024，限制调试栈的记录，超出时只有接入调试器才向它报告溢出。虚拟机另限每线程 2048 层。4.8 官方调试构建未接调试器实跑，进入了第 1025 和第 2048 层，再调用才打印 `Stack overflow`，无返回类型标注的这次调用给出 `null`，调用方继续执行 | `modules/gdscript/gdscript.cpp:2915`、`modules/gdscript/gdscript.h:469-490`、`modules/gdscript/gdscript_function.h:461`、`modules/gdscript/gdscript_vm.cpp:474-494`（`6b1d992`） | §4.1.3 |
| GDScript 的 `assert` 只在 debug 构建中编译 | `modules/gdscript/gdscript_compiler.cpp:2182-2208` | §4.1.1 |
| GDScript 在判断 `assert` 的条件之前求值其消息，并要求消息是 String | `modules/gdscript/gdscript_compiler.cpp:2186-2199`；`modules/gdscript/gdscript_analyzer.cpp:2458-2464` | §4.1.1 |
| GDScript 的链式赋值沿链读出、修改，再把值类型写回，共享类型原地修改 | `modules/gdscript/gdscript_compiler.cpp:1176-1194` | §4.3.2 |
| GDScript 的链式赋值先求基对象并沿链读出中间值，再求右边，然后求最后一个下标，最后写入并写回 | `modules/gdscript/gdscript_compiler.cpp:1073, 1101-1125, 1128, 1138, 1161-1166` | §4.3.2 |
| GDScript 给变量的普通赋值和复合赋值先求右边，再读出目标 | `modules/gdscript/gdscript_compiler.cpp:1255-1269, 1335-1353` | §4.3.2 |
| GDScript 链式赋值的基是不带 getter 的成员时按地址原地修改。引擎属性、带 getter 的成员和静态变量先读出副本，带 setter 的成员是值类型或类型未知时也先复制 | `modules/gdscript/gdscript_compiler.cpp:293-296, 305-313, 397-408, 1086-1089` | §4.3.2 |
| GDScript 读不带 getter 的成员（含 `self.m`）时只记下它的地址，用它的指令执行时才读出值。数组和字典字面量先求出所有元素，最后一次构造 | `modules/gdscript/gdscript_compiler.cpp:301-313, 502-521, 532-572, 801-819`；`modules/gdscript/gdscript_vm.cpp:650-668, 714` | §4.1.1 |
| 成员的初始化式不经过 setter | `modules/gdscript/gdscript_compiler.cpp:2435-2451, 2620-2643` | §5.1.1、§5.2.2 |
| GDScript 给带 setter 的成员赋值时调用 setter 并丢弃返回值，按名写入也一样 | `modules/gdscript/gdscript_compiler.cpp:1364-1369`；`modules/gdscript/gdscript.cpp:1569-1573` | §2.2 |
| 节点首次就绪时先清除未就绪标记并发出 `NOTIFICATION_READY`，随后才发出 `ready` 信号；`is_node_ready()` 读的是这个标记 | `scene/main/node.cpp:334-337, 3597-3599` | §5.1.1 |
| 节点首次就绪时，`NOTIFICATION_READY` 先送原生类，`Node` 在其中调 `_ready` 虚函数，即对脚本实例 `callp("_ready")`；之后通知才送到脚本实例。两处 `is_node_ready()` 都已为真 | `scene/main/node.cpp:255, 279, 334-337, 3597-3599`；`core/object/object.cpp:989-1006`；`core/object/make_virtuals.py:1-10` | §5.1.1 |
| 节点入树时，先发 `NOTIFICATION_ENTER_TREE`，原生类之后才送脚本实例；再调 `_enter_tree` 虚函数，然后发 `tree_entered`。此时 `is_inside_tree()` 已为真 | `scene/main/node.cpp:345, 360-364, 3408-3411`；`scene/main/node.h:563`；`core/object/object.cpp:989-1006` | §5.1.2 |
| 构造调用不等待 `_init` 的返回值；带返回值的引擎虚函数同步读取并转换脚本返回值 | `modules/gdscript/gdscript.cpp:190`；`core/object/make_virtuals.py:1-10, 173-174` | §2.2、§6.2 |
| 静态成员初始化之后调用 `_static_init` | `modules/gdscript/gdscript_compiler.cpp:2646-2649` | §5.2.2 |
| GDScript 先初始化外层类的静态成员，再依次初始化其内部类 | `modules/gdscript/gdscript.cpp:667-683` | §5.2.1 |
| GDScript 只在启用了脚本的进程中或 tool 脚本中运行静态初始化 | `modules/gdscript/gdscript.cpp:803, 889-894` | §5.2.1、§7.1.1 |
| `_static_init` 必须是静态的，没有参数，不返回值 | `modules/gdscript/gdscript_parser.cpp:1765-1771`；`modules/gdscript/gdscript_analyzer.cpp:1848-1861` | §2.2 |
| 静态变量不能 `@export`、`@onready` | `modules/gdscript/gdscript_parser.cpp:4540-4541, 4673-4674` | §2.5 |
| GDScript 中对象类型的静态变量从 null 开始 | `modules/gdscript/gdscript_compiler.cpp:2572-2607` | §5.2.2 |
| 不带 `@static_unload` 时，有静态变量的 GDScript 脚本一直留在缓存中 | `modules/gdscript/gdscript_compiler.cpp:3309-3310`；`modules/gdscript/gdscript_cache.cpp:445-449` | §2.5、§6.6.3 |
| GDScript 允许经实例访问静态变量 | `modules/gdscript/gdscript_analyzer.cpp:4293` | §2.3 |
| GDScript 的脚本和实例按名字读写静态变量 | `modules/gdscript/gdscript.cpp:988-1000, 1033-1056, 1581-1608, 1655-1667` | §6.3.1 |
| GDScript 保留状态的重载重新运行静态初始化，再按名字搬回旧的静态变量值 | `modules/gdscript/gdscript.cpp:714-731, 803-807, 889-899` | §6.6.3 |
| `@onready` 初始化式在用户的 `_ready` 之前执行，先基类后派生类 | `modules/gdscript/gdscript.cpp:1954-1970` | §5.1.1 |
| GDScript 实例释放时清除其挂起的函数状态，不恢复执行 | `modules/gdscript/gdscript.cpp:2087-2090`；`modules/gdscript/gdscript_function.cpp:303-322` | §5.3.3 |
| GDScript 函数开始时取得实例成员的地址，实例在函数运行中释放时，成员随之释放 | `modules/gdscript/gdscript_vm.cpp:714`；`modules/gdscript/gdscript.cpp:2084-2093` | §4.2.2 |
| `GDScriptFunctionState` 有 `completed` 信号 | `modules/gdscript/gdscript_function.cpp:327` | 0.5 规范 §9.8 |
| GDScript 协程再次挂起时，内层状态只以 ObjectID 记住第一个状态的 `completed` 信号 | `modules/gdscript/gdscript_vm.cpp:2633-2638` | 0.5 规范 §9.8 |
| GDScript 函数状态恢复执行时离开实例的待处理列表 | `modules/gdscript/gdscript_function.cpp:289-290` | 0.5 规范 §9.8 |
| `GDScriptFunctionState` 是内部类，不暴露它所属的实例，只绑定 `_signal_callback` 和信号 `completed` | `modules/gdscript/gdscript_function.cpp:324-328`；`modules/gdscript/register_types.cpp:141` | 0.5 规范 §9.8 |
| GDScript 脚本重载时清除挂起的函数，不发出信号 | `modules/gdscript/gdscript.cpp:1520-1533`；`modules/gdscript/gdscript_compiler.cpp:2721` | 0.5 规范 §9.8 |
| GDScript 保留状态的重载让所有实例换用新代码，按成员名搬移类型相符的旧值，其余成员取类型的默认值 | `modules/gdscript/gdscript_compiler.cpp:3070-3074`；`modules/gdscript/gdscript.cpp:2055-2082` | §6.6.3 |
| await 多参数信号得到由实参组成的 Array | `modules/gdscript/gdscript_function.cpp:237-255` | §3.4.3、§5.3.4 |
| 被等待的对象被释放后，GDScript 的等待方永远挂起 | `modules/gdscript/gdscript.cpp:2087-2090` | §5.3.3 |
| RefCounted 类中的 lambda 强引用 self | `modules/gdscript/gdscript_lambda_callable.cpp:285-291` | §3.3 |
| GDScript 不用 self 的 lambda 和静态函数值以脚本为对象，lambda 还持有脚本。UndoRedo 跳过无效的 Callable | `modules/gdscript/gdscript_lambda_callable.h:47`；`modules/gdscript/gdscript_lambda_callable.cpp:75-77`；`modules/gdscript/gdscript.cpp:1005`；`core/object/undo_redo.cpp:358-360`；`core/variant/callable.cpp:151-156, 447-450` | §6.3.3 |
| GDScript 的 lambda 每次调用都把捕获作为实参接收。给捕获赋值既不改变外面的变量，也影响不到下一次调用。GDScript 对此给出警告 | `modules/gdscript/gdscript_lambda_callable.cpp:101-120`；`modules/gdscript/gdscript_analyzer.cpp:2943-2965` | §3.3 |
| GDScript 的 lambda 可以命名，名字用于标识它的 Callable，不在其函数体中声明 | `modules/gdscript/gdscript_parser.cpp:3717-3719`；`modules/gdscript/gdscript_lambda_callable.cpp:61-62` | §2.3 |
| GDScript 重新加载时把 lambda 换成新版本中同一位置的 lambda，lambda 的个数、捕获或参数不同时使它失效 | `modules/gdscript/gdscript_compiler.cpp:3218-3255`；`modules/gdscript/gdscript.cpp:1425-1435` | §6.6.3 |
| Array 和 Dictionary 的复制都经 `_ref`。来源的内部指针为空时，Array 报错，不复制；Dictionary 不检查，经空指针读写引用计数 | `core/variant/array.cpp:56-59, 208-213, 974-977`；`core/variant/dictionary.cpp:302-304, 751-756, 776-779` | §7.1.2 |
| `Array` 与 `Dictionary` 赋值时，先增持新容器，再释放旧容器，最后才换指针。释放最后一个引用时，元素在内部结构析构的过程中析构，持最后一个引用的 `RefCounted` 当场被删并发出 `PREDELETE`；这时槽里的指针仍指向正在析构的结构，缓冲区已置空，`read_only` 已释放而未清空，引擎注释称这期间的访问是未定义行为。`Variant` 换成另一种类型时，先清旧值再改类型 | `core/variant/array.cpp:45-54, 56-83, 208-213, 990-992`；`core/variant/dictionary.cpp:302-317, 370-378`；`core/templates/cowdata.h:257-277`；`core/variant/variant.h:319-324`；`core/variant/variant.cpp:1145-1165, 1460-1465, 2686-2694, 2786-2791` | §4.1.2、§4.3.1、§8.2.3 |
| 数组放开各项时从前往后，`clear`、`resize`、`assign` 与失去最后一个引用时都一样。字典从最后一个条目往前放，一个条目先放值、后放键。脚本实测 4.7.2 与 4.8 相同，4.4.1 的条目次序不同，其余两条相同 | `core/os/memory.h:251-257`；`core/templates/cowdata.h:245-275, 399`；`core/templates/hash_map.h:249-256`；`core/templates/pair.h:64-66` | §4.3.1 |
| GDScript 的 `@tool` 作用于整个文件，内部类同样带标记 | `modules/gdscript/gdscript_compiler.cpp:2764, 3007` | §7.1.1 |
| 编辑器中挂脚本时，只按所挂脚本能否实例化选择真实例或占位实例。GDScript 脚本不是抽象类，且带 `@tool` 或开启了脚本运行时才能实例化 | `core/object/object.cpp:1065-1072`；`modules/gdscript/gdscript.cpp:257-263` | §7.1.1 |
| GDScript 实例的方法沿基类链查找，不看基类是否带 `@tool`；`new()` 也不看，在编辑器中照样创建真实例 | `modules/gdscript/gdscript.cpp:202-254, 1965-1979` | §7.1.1 |
| 非 tool 脚本继承 tool 脚本时，GDScript 给出 `MISSING_TOOL` 警告 | `modules/gdscript/gdscript_analyzer.cpp:459-461, 493-495, 523-525` | §7.1.1 |
| 占位实例读写导出属性的值并读出常量，调用它的方法报错 | `core/object/script_language.cpp:597-646, 710-720` | §7.1.1 |
| GDScript 脚本的解析或分析失败时，导出属性的默认值和信号表保留上次成功时的内容：只在成功时清空重建 | `modules/gdscript/gdscript.cpp:528, 548-550, 575-578` | §6.6.3、§7.1.1 |
| 编辑器中带 `@tool` 的 autoload 加入编辑器的场景树；不带的单例 autoload 以占位实例注册为全局名，不入树 | `editor/settings/editor_autoload_settings.cpp:378-404` | §6.6.2、§7.1.1 |
| 未给 `-d` 或 `--remote-debug` 的进程不创建调试器，平常启动的编辑器即如此 | `main/main.cpp:1068, 1864-1866, 1896`；`core/debugger/engine_debugger.cpp:128-130` | §4.1.1、§7.1.1 |
| 编辑器构建定义 `DEBUG_ENABLED` | `SConstruct:550, 566-569` | §4.1.1、§7.1.1 |
| 编辑器在约 19.6 万条错误后崩溃：提示框为每条错误延后一次调用，消息队列满后其统计销毁消息却不释放所占页面，下一次清空队列时崩溃 | `editor/gui/editor_toaster.cpp:154-157`；`core/object/message_queue.cpp:347-440` | §7.1.1 |
| GDScript 保存 tool 脚本后以保留状态的方式重载它 | `modules/gdscript/gdscript_resource_format.cpp:173-174` | §6.6.3 |
| `EditorInterface.reload_scene_from_path` 从磁盘重新加载场景，丢掉未保存的改动，并清空该场景的撤销历史 | `editor/editor_interface.cpp:727-733`；`editor/editor_node.cpp:7317-7344` | §6.6.3 |
| 编辑器重载场景时先移除它再从文件加载，加载失败就不再打开，场景因此被关掉 | `editor/editor_node.cpp:7336-7340` | §6.6.3 |
| 子场景文件改动后，编辑器在内部替换各场景中的实例并保留改动，同样清空撤销历史 | `editor/editor_node.cpp:7450-7507` | §6.6.3 |
| GDScript 只在开启了脚本运行或脚本带 `@tool` 时运行静态初始化；否则静态变量只有内置类型取默认值，其余为 null | `modules/gdscript/gdscript.cpp:685-688, 853, 889-894` | §5.2.1、§7.1.1 |
| GDScript 保留状态的重载先重跑静态初始化，再按名字恢复旧的静态变量 | `modules/gdscript/gdscript.cpp:714-742, 803-808, 889-899` | §6.6.3 |
| `@export_tool_button` 只能用于 tool 脚本，它的属性只供编辑器显示，不存储 | `modules/gdscript/gdscript_parser.cpp:5064-5067, 5097-5099` | §2.5、§7.1.1 |
| 检查器的工具按钮每次按下时，先确认被编辑对象未释放，再按名重新读取属性；值须为有效的 `Callable`，然后不带实参调用并丢弃返回值，不看脚本是否 `@tool`。多选时，值为自定义 `Callable` 的按钮被禁用，否则按方法名为每个节点新建 `Callable` 再调用。4.4 和 4.5 多选时不禁用，读多选对象上的值，即第一个选中节点的值 | `editor/inspector/tool_button_editor_plugin.cpp:37-66, 85-92`；`editor/multi_node_edit.cpp:94-118`（`4.4.1-stable`） | §7.1.1 |
| GDScript 的 LSP 是编辑器插件 | `modules/gdscript/language_server/gdscript_language_server.h:35`；`modules/gdscript/register_types.cpp:170` | §7.1.2 |
| GDScript 的语言服务器监听编辑器设置或命令行给定的端口，监听失败时只在输出面板打印一条消息 | `modules/gdscript/language_server/gdscript_language_server.cpp:92-100` | §7.1.2 |
| 编辑器在 Windows 上把扩展库复制为同目录下名字前加 `~` 的副本再加载，复制前删除残留的副本，复制失败就不加载。所以同一项目的第二个编辑器进程加载不了扩展：12-14 在 4.7.2 上开两个编辑器进程实测，第二个报 `Error copying library` 后不加载扩展 | `core/extension/gdextension_library_loader.cpp:199-204`；`platform/windows/os_windows.cpp:486-502` | §7.1.2 |
| 编辑器默认用制表符缩进。在开括号后换行时多缩进一层；闭括号紧随光标时移到下一行，回到原来的缩进 | `editor/settings/editor_settings.cpp:859`；`scene/gui/code_edit.cpp:1414-1450, 4263-4266` | §7.2 |
| 编辑器注释选中的多行时，把 `#` 插在其中非空行最小的缩进处，短于它的行插在行尾。只注释一行时插在缩进之后，全是空行时插在行首 | `editor/gui/code_editor.cpp:1359-1392`；`scene/gui/text_edit.cpp:4817-4825` | §7.2 |
| 脚本编辑器只在插入文本后重新请求补全；退格时只在已有的补全列表中筛选，不再请求 | `editor/gui/code_editor.cpp:1011-1015`；`scene/gui/code_edit.cpp:838-842` | §7.1.2 |
| 扩展语言的 `_validate` 以字典交出错误和警告。错误须带 `line`、`column` 和 `message`，可带 `path`；警告须带 `start_line`、`end_line`、`string_code` 和 `message`，缺键的被跳过。脚本编辑器把行和列当作从 1 起算 | `core/object/script_language_extension.h:408-447`；`editor/script/script_text_editor.cpp:754-755, 788-789, 1050-1052` | §7.1.2 |
| TextEdit 每次插入或删除文本时版本号加一；撤销一步回到该步之前的版本号，重做回到该步的版本号 | `scene/gui/text_edit.cpp:5483-5491, 5539-5547, 9992, 10032` | §7.1.2 |
| `FileAccess.get_modified_time` 只精确到秒：Windows 把以 100 纳秒计的写入时间除成秒，Unix 取 `st_mtime` | `drivers/windows/file_access_windows.cpp:445-450`；`drivers/unix/file_access_unix.cpp:374` | §7.1.2 |
| GDScript 导出时至多把源码转为词法单元，加载时才解析和编译 | `modules/gdscript/register_types.cpp:100-117`；`modules/gdscript/gdscript_cache.cpp:369-375, 388` | [总述](spec/README.md)、§3.6.3 |
| `ProjectSettings.load_resource_pack` 挂载的包中，`.remap` 同样生效。挂载不刷新已缓存的资源，已加载的路径仍取缓存中的对象 | `core/config/project_settings.cpp:585-589`；`core/io/resource_loader.cpp:622, 801, 1491-1519` | Mod（BACKLOG） |

## 旧引擎版本

4.5 到 4.7 各有自己的构建，用各自的接口（实现架构 §6.3）。下表是实现用到的、4.5 之后才有的接口与行为，以及更早版本的情况。出处后括号里是版本标签或提交。

| 事实 | 出处 | 用处 |
|---|---|---|
| `StreamPeerTCP` 从 4.6 起继承 `StreamPeerSocket`，连接状态的枚举随之移入后者。经 `StreamPeerTCP` 取名在各版本都成立 | `core/io/stream_peer_tcp.h:38`（`4.5.2-stable`）；`:37`（`4.6.3-stable`） | 语言服务器 |
| `EditorInterface.is_object_edited` 从 4.6 起才有。之前无从得知资源是否在编辑器中改过 | `editor/editor_interface.cpp:909`（`4.6.3-stable`） | 项目服务 |
| `EditorSettings.add_shortcut` 从 4.6 起绑定 | `editor/settings/editor_settings.cpp:2284`（`4.6.3-stable`） | 快捷键 |
| `EditorInterface.get_unsaved_scenes` 和 `ScriptEditor.get_unsaved_files` 从 4.7 起才有。之前无从得知哪些场景和脚本未保存 | `editor/editor_interface.cpp:927`；`editor/script/script_editor_plugin.cpp:3801`（`ed1daf0`） | 项目服务、重构 |
| 编辑器保存场景失败时只弹出对话框，扩展得不到结果；成功时才写文件、把场景记为已保存。场景历史的版本等于保存时的版本，就算没有未保存改动，4.7 之前只能这样判断 | `editor/editor_node.cpp:1996-2021`；`editor/editor_undo_redo_manager.cpp:61-77, 371-384`（`4.4.1-stable`） | 重构先保存 |
| 4.7 之前编辑器换场景要到它延后的一次调用才结束，期间 `EditorInterface.reload_scene_from_path` 什么都不做。重载场景本身就要换场景，同一次调用里接着重载另一个场景因此不生效。4.7 起换场景当即结束 | `editor/editor_interface.cpp:654-660`；`editor/editor_node.cpp:3835-3840, 3899, 3944, 6074-6082`（`4.4.1-stable`）；`editor/editor_node.cpp:4198, 4254`（`4.5.2-stable`）；`:4521, 4577`（`4.6.3-stable`）；`:4716, 4764`（`ed1daf0`） | 重构后重载场景 |
| 4.7 之前显示场景时，编辑器延后的 `_set_main_scene_state` 经 `set_filter` 再延后对所选节点面板项的 `Tree.scroll_to_item`，参数是面板项的原始指针，排在其间延后的调用之后。面板项在此之前被释放时，调用的参数检查读到已释放的对象。4.7 起 `_set_main_scene_state` 当即执行 | `editor/editor_node.cpp:3866-3867, 3944`；`editor/gui/scene_tree_editor.cpp:1086-1088, 1664-1666`（`4.4.1-stable`）；`editor/editor_node.cpp:4544-4545, 4624`；`editor/scene/scene_tree_editor.cpp:1113-1115, 1713-1715`（`4.6.3-stable`）；`core/variant/binder_common.h:145-150`（`4.6.3-stable`）；`editor/editor_node.cpp:4760`（`ed1daf0`） | 重构后切换和重载场景 |
| 4.8 之前节点面板经延后调用 `Tree.scroll_to_item` 滚到所选的面板项，参数是面板项的原始指针。其间切换标签页或重载场景释放了这些面板项时，延后的调用读到已释放的对象。4.8 起延后的调用带面板项的 ObjectID，找不到就跳过 | `editor/scene/scene_tree_editor.cpp:995-1004, 1131-1141`（`ed1daf0`）；`editor/scene/scene_tree_editor.cpp:1097-1106, 1233-1243, 1465-1471`（`6b1d992`） | 重构后切换和重载场景 |
| 4.7 之前重载一个未显示的场景时，编辑器把它载入新的最后一个标签页，标签栏随之以它为当前页。随后编辑器把它移回原位，再向标签栏要回原来显示的标签页。原来显示的若是最后一个标签页，标签栏认为没有变化，不发信号，编辑器便停在被重载的场景上。4.7 由编辑器自己切回 | `editor/editor_node.cpp:4035-4041, 4173, 6052, 6074-6082`；`editor/editor_data.cpp:829-837`；`editor/gui/editor_scene_tabs.cpp:299-303, 387-389`；`scene/gui/tab_bar.cpp:686-702`（`4.4.1-stable`）；`editor/editor_node.cpp:6989-6997`（`4.6.3-stable`）；`:7153-7159`（`ed1daf0`） | 重构后重载场景 |
| 只开着一个场景时从磁盘重载它，编辑器释放了节点面板所显示的节点，却不让面板换掉它，直到延后恢复场景的选择。其间脚本标签页的检查会让节点面板读这个已释放的节点 | `editor/editor_node.cpp:1272-1299, 3763-3785, 4152-4161`；`editor/editor_data.cpp:644-653, 1301-1310`；`editor/plugins/script_text_editor.cpp:526-575`；`editor/plugins/script_editor_plugin.cpp:3938-3940`；`editor/node_dock.cpp:86-88`；`editor/connections_dialog.cpp:1412-1431`（`4.4.1-stable`） | 脚本标签页的检查 |
| 编辑器获得焦点时，对文件在磁盘上变过的已打开场景弹出询问框。只有“从磁盘重新加载”（先关闭场景再载入）和“忽略外部改动”（保存）处理它们，直接关掉询问框什么都不做，下次获得焦点再问。关闭场景时先通知各插件 | `editor/editor_node.cpp:774-779, 1230-1299, 7915-7920`；`editor/editor_data.cpp:644-649`（`4.4.1-stable`）；`editor/editor_node.cpp:1479-1561`（`4.6.3-stable`） | 重构先保存 |
| `Resource.copy_from_resource` 从 4.7 起绑定，之前 `copy_from` 不对扩展开放 | `core/io/resource.cpp:225-252`（`4.6.3-stable`）；`:762`（`ed1daf0`） | 重构 |
| 以 `CACHE_MODE_REPLACE` 加载时，文本资源读进缓存中的同一对象，先重置其状态 | `scene/resources/resource_format_text.cpp:679-684`（`4.4.1-stable`） | 4.7 之前重构后重读资源 |
| `INT64_MIN` 等整数界限从 4.7 起是全局常量，之前扩展接口里没有全局常量 | `core/core_constants.cpp:739-749`（`ed1daf0`）；`core/extension/extension_api_dump.cpp:524`（`4.6.3-stable`） | 规范 §3.6.3 |
| GDScript 的 `@export_multiline` 从 4.6 起接受一个提示参数，检查器从 4.6 起读它的 `monospace`、`no_wrap`；4.5 的检查器不读提示 | `modules/gdscript/gdscript_parser.cpp:110`；`editor/inspector/editor_properties.cpp:3814-3816`（`4.5.2-stable`）；`modules/gdscript/gdscript_parser.cpp:163`；`editor/inspector/editor_properties.cpp:3982-3991`（`4.6.3-stable`） | 规范 §2.5 |
| `ResourceUID.get_id_path` 查不到 uid 时，4.6 起只在读过缓存后报错，之前总报错。编辑器扫描到新文件时查它的 uid，4.6 起先看缓存里有没有 | `core/io/resource_uid.cpp:202`；`editor/file_system/editor_file_system.cpp:905-906`（`4.5.2-stable`）；`core/io/resource_uid.cpp:211`；`editor/file_system/editor_file_system.cpp:905-907`（`4.6.3-stable`） | 迁移测试 |
| 4.6 之前编辑器的语言只取自编辑器设置，命令行的 `--language` 不改变它 | `editor/settings/editor_settings.cpp:431, 1324-1332`（`4.5.2-stable`） | 引擎测试 |
| Web 导出从 4.5 起把预设的 `variant/extensions_support` 报为特性 `web_extensions` 或 `web_noextensions`，各版本的导出插件都能用 `get_option` 读这一选项 | `platform/web/export/export_plugin.cpp:358-360`（`4.5.2-stable`）；`editor/export/editor_export_plugin.cpp:137-140`（`4.4.1-stable`） | 导出检查 |
| `Script.has_script_method`、`ScriptEditor.close_file` 和 `save_all_scripts` 从 4.7 起绑定 | `core/object/script_language.cpp:175`；`editor/script/script_editor_plugin.cpp:3803-3804`（`ed1daf0`） | 编辑器检查 |
| `Tree.get_custom_drawing_canvas_item` 从 4.7 起才有。之前自定义绘制画在 Tree 自己的画布项上；4.6 的单元格画在它的子画布项上，盖住所画 | `scene/gui/tree.cpp:1976, 2481`（`4.4.1-stable`）；`:2644, 6958-6959`（`4.6.3-stable`）；`:7228`（`ed1daf0`） | 引用面板 |
| 补全类别 `CODE_COMPLETION_KIND_KEYWORD` 从 4.7 起才有。之前 GDScript 把关键字作为纯文本补全 | `core/object/script_language.h:299`；`modules/gdscript/gdscript_editor.cpp:1564-1588`（`4.6.3-stable`）；`core/object/script_language.h:304`（`ed1daf0`） | 补全 |
| 扩展接口从 4.6 起标出必不为空的结果和参数，之前没有这类标记 | `core/extension/extension_api_dump.cpp:91`（`4.6.3-stable`） | 规范 §6.2 |
| 4.5 和 4.6 的构建取 4.7 扩展接口标出的非空结果与参数，只取该版本有同一方法、同位置同名同类型参数的那些。这些结果与 `binding_metadata.txt` 的 26 条在 4.4.1、4.5.2、4.6.3 都成立，没有去掉的；`Tween.tween_await` 从 4.7 起才有。核对时把各版本的函数定义与 4.7.2 逐个比较。差别只在报错的写法、改了名的辅助函数和与返回值无关的语句，返回 null 前都报错。`SceneTree` 的 `root` 只在构造时赋值、在 `finalize` 中清空，`set_multiplayer` 拒绝 null，与 4.7.2 相同 | `scene/main/scene_tree.h:290`；`scene/main/scene_tree.cpp:721, 1654, 1858, 1886`；`scene/animation/tween.cpp:78-90`（`4.4.1-stable`）；`scene/main/scene_tree.h:302`；`scene/main/scene_tree.cpp:851, 1811, 2034, 2066`（`4.5.2-stable`）；`scene/main/scene_tree.h:303`；`scene/main/scene_tree.cpp:853, 1818, 2042, 2074`（`4.6.3-stable`） | 规范 §6.2 |
| 4.5 起检查器以 `EditorPropertyVariant` 编辑标了 `PROPERTY_USAGE_NIL_IS_VARIANT` 的 NIL 属性，GDScript 也从 4.5 起导出 Variant。4.4 的检查器对任何 NIL 属性只显示空值 | `editor/editor_properties.cpp:3518-3521`；`modules/gdscript/gdscript_parser.cpp:4535-4542`（`4.4.1-stable`）；`editor/inspector/editor_properties.cpp:3703-3708`（`4.5.2-stable`） | 导出 Variant 和值类型的 T? |
| 4.8 之前 GDScript 解析 `extends 全局类名` 时把基类文件当作 GDScript 解析，失败时只报“Could not resolve super class” | `modules/gdscript/gdscript_analyzer.cpp:469-485`；`modules/gdscript/gdscript_cache.cpp:83-92`（`ed1daf0`） | 规范 §7.3.1 |
| 4.8 之前 `GDScriptFunctionState` 还绑定 `resume` 和 `is_valid`，`is_valid` 在恢复执行之后总是为假 | `modules/gdscript/gdscript_function.cpp:288-307, 337, 364-370`（`ed1daf0`） | 0.5 规范 §9.8 |
| 4.8 之前 GDScript 保留状态的重载按成员名搬移旧值，不检查类型，新增的成员为 null | `modules/gdscript/gdscript.cpp:2038-2064`（`ed1daf0`） | 规范 §6.6.3 |
| 4.8 之前 UndoRedo 只跳过对象已不存在的操作，不问 Callable 是否有效 | `core/object/undo_redo.cpp:357-360`（`ed1daf0`） | 函数值以脚本为对象 |
| 4.8 之前 GDScript 脚本能否实例化不看它是否抽象 | `modules/gdscript/gdscript.cpp:256-262`（`ed1daf0`） | 规范 §7.1.1 |
| 4.8 之前编辑器注释选中的行时，把 `#` 插在每行的缩进之后，空行则插在行首 | `editor/gui/code_editor.cpp:1356-1371`（`ed1daf0`） | 格式化保留注释的层级 |
| 4.8 之前 GDScript 用空格连接 `##` 注释中的空行与前后的行，4.8 起空行开始新的一段 | `modules/gdscript/gdscript_parser.cpp:3955-3956`（`ed1daf0`）；`:3957-3958`（`6b1d992`） | 帮助与悬停 |
| 4.8 之前运算符表中 bool 只有 `<` 和 `>`，4.8 起也有 `<=` 和 `>=` | `core/variant/variant_op.cpp:731, 762`（`ed1daf0`）；`:747, 779`（`6b1d992`） | 检查器 |
| 4.8 之前 C# 源码生成器不给对象属性标类名，给对象返回值标原生类。4.8 起两者都标 `[GlobalClass]` 的类名，没有时标原生类 | `modules/mono/editor/Godot.NET.Sdk/Godot.SourceGenerators/ScriptPropertiesGenerator.cs:626-627`；`modules/mono/editor/Godot.NET.Sdk/Godot.SourceGenerators/ScriptMethodsGenerator.cs:401-404`（`ed1daf0`）；`modules/mono/editor/Godot.NET.Sdk/Godot.SourceGenerators/ExtensionMethods.cs:51-60`；`modules/mono/editor/Godot.NET.Sdk/Godot.SourceGenerators/ScriptPropertiesGenerator.cs:632-636, 702-703`；`modules/mono/editor/Godot.NET.Sdk/Godot.SourceGenerators/ScriptMethodsGenerator.cs:368-371`（`6b1d992`） | 规范 §7.3.1 |
| 4.8 之前带线程的 Web 游戏退出时等待未启动的音频线程并报错，4.8 起先检查线程是否启动 | `platform/web/audio_driver_web.cpp:450-453`（`ed1daf0`）；`:458-462`（`6b1d992`） | 验收测试 |
| 4.6 之前 GDScript 一开始编译就以 `set_path` 进入资源缓存，编译结束才成为有效脚本，游戏中 `can_instantiate()` 即是否有效。4.6 起编译中的脚本只记下路径，编译结束才进缓存（引擎提交 `b4203f7f64`） | `modules/gdscript/gdscript_cache.cpp:315`；`core/io/resource.cpp:102`；`modules/gdscript/gdscript.cpp:253-258, 819`；`modules/gdscript/gdscript_compiler.cpp:3125`（`4.5.2-stable`）；`modules/gdscript/gdscript_cache.cpp:316, 396-399`（`4.6.3-stable`） | 规范 §6.6.3 |
