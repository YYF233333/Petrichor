# 比较工具的文件格式

本文件进树后放在 `tests/compare/format.md`（IO 块写入），是快照导出器、读快照的代码和比较工具共同的依据。头文件注释里的“format.md §n”指这里的节号。

快照、观察记录、差异文件都是测试和比较用的中间文件：用户不写也不读，不随产品发布，没有跨版本兼容。读者只认自己的 `SNAPSHOT_FORMAT`，格式一变就重新导出。切换（B9）时随旧编译器一起删除。

## 1. 快照目录与 manifest

```
<dir>/
  manifest.json      最后写，有它的目录才是完整的
  check.json         导出前在同一进程里跑的 pet check（§2）
  files/<res:// 之后的路径>   拷贝的文件原字节
  project_api/       旧编译器经 ProjectApi 问到的回答（§3）
  engine_api/        旧编译器经 EngineApi 问到的回答（§3）
  inputs/            新管线的原始输入（§5）
```

- 全部 JSON 都是 UTF-8，由 `snapshot_io::JsonWriter` 写出，不带空白。字符串只转义 RFC 8259 要求的 `"`、`\` 和 U+0000–U+001F：其中退格、换页、换行、回车、制表符写成 `\b`、`\f`、`\n`、`\r`、`\t`，其余写成 `\u00xx`（小写）。没有小数：数都是能放进 int64 的整数；64 位散列写成 `"0x"` 加 16 位小写十六进制的字符串。表示映射的对象（键是路径、名字或 uid）按键的字节序写出（写者从 `std::map` 写）；表示结构体的对象按本文件所列字段的次序写出。所以同样的回答写出同样的字节。
- 读者严格：缺必需字段、字段种类不对、出现读者不认识的字段，都是错误（`JsonFields::finish()`）；读者也拒绝小数与指数、超出 int64 的数、不合法的 UTF-8、孤立的代理项、对象里重复的键、值后面的文字、嵌套超过 256 层的数组与对象。写者省略等于 C++ 结构体默认成员初始值的字段，读者补回这个默认值；例外是 manifest 的 `format` 与每个 `Type` 值，见下文。
- 读者的错误消息写作 `<快照里的文件>: <成员路径>: <原因>`，例如 `project_api/scenes/3.json: nodes[0].type: is a boolean, not a string`、`manifest.json: format: is missing`；映射的条目写作 `["<键>"]`，数组的元素写作 `[<下标>]`。JSON 本身读不了时是 `<文件>: <行>:<列>: <原因>`，列按码点。
- **拷贝哪些文件**：扩展名（不分大小写）为 `pet`、`gd`、`cs`、`tscn`、`tres` 的，以及编辑器文件系统给出的类型继承自 `Script` 的。其余文件只记散列。
- `files/` 下的路径就是 `res://` 之后的部分，文件名不变。所以 `PETRICHOR_CORPUS_DIR` 可以直接指向放快照的目录（`tests/compiler/base/support.h` 的 `corpus_sources()` 递归找 `.pet`）。

`manifest.json`（`snapshot_format.h` 的 `Manifest`）：

| 字段 | 内容 |
|---|---|
| `format` | `SNAPSHOT_FORMAT`，现为 1。总写出：读者先读它，不是自己的号就报错，不再读其余字段 |
| `build` | 导出它的库的 `PETRICHOR_BUILD_ID` |
| `compiler_id` | 那个库的 `compiler::compiler_id()`，`"0x"` 加 16 位小写十六进制 |
| `godot` | `Engine::get_version_info()["string"]` |
| `project` | 导出时项目目录的路径，只作记录 |
| `exported_at` | UTC，`YYYY-MM-DDTHH:MM:SSZ` |
| `files` | 编辑器文件系统列出的每个文件，按路径排序，不重复（读者核对）：`path`、`type`（`EditorFileSystem::get_file_type()`）、`copy`（拷贝的相对路径，没拷贝为 `""`）、`sha256`、`import_sha256`（有 `<path>.import` 时它的散列） |
| `pet_order` | `project_files({"pet"})`，即 `build_project()` 编译的次序（`script_compiler.cpp:203-205`） |
| `limits` | 导出器没有导出或只部分导出的输入，每条一句，例如 engine 读出的场景模型只有节点 |

## 2. check.json

导出器先在同一进程里调用 `build_project(false, true)`，也就是 `pet check` 在编辑器里做的事（`pet_editor_plugin.cpp:2343-2364`、`script_compiler.cpp:201-246`），再做其余导出。记录它的结果（`GodotCheck`）：

- `scripts`、`scenes`、`resources`、`failed`：`pet check` 最后一行的四个数。
- `diagnostics`：`report.diagnostics` 的每一条，次序不变：`file`、`begin`、`end`、`line`、`column`、`severity`（`error`/`warning`/`hint`）、`warning`、`message`、`scene`、`node`、`runs`。脚本的诊断由 `build_project()` 把 `file` 改成了脚本路径；适配层造的加载错误 `line` 为 0。
- 不存打印出的文本：它由 `pet_editor_plugin.cpp` 匿名命名空间里的 `diagnostic_line()` 生成，导出器拿不到；上面的字段已含它打印的全部内容。

## 3. project_api/ 与 engine_api/：旧编译器的事实

由 `snapshot_facts.h` 的 `write_project_facts()`、`write_engine_facts()` 写。它们只调用 `ProjectApi` 和 `EngineApi` 的方法：在编辑器里就是 `SceneIndex` 和 `ClassDBApi`，回答全部由适配层原有的代码算出，测试侧不重写任何解释规则。

### 3.1 project_api/

| 文件 | 内容 |
|---|---|
| `lists.json` | `scene_paths`、`main_scene`、`global_class_paths`（名字 → 路径）、`autoload_names`、`resource_files`、`input_actions`、`script_paths`，都是方法原样给出的；`domain`：本快照问过的键（§4），一个对象，字段同 `ProjectDomain`：`files`、`embedded_scenes`、`scripts`、`foreign_scripts`、`uids`、`autoloads`，各自排序、不重复。下面每个映射的键恰是它的定义域，读者核对 |
| `scenes.json` | `scene(p)`：键为每个文件和每个内嵌场景（`file::id`），值为 `"project_api/scenes/<n>.json"` 或 `null`（方法给出 nullopt）；`<n>` 从 0 起，按键的次序编给有场景的条目 |
| `scenes/<n>.json` | 一个 `Scene` |
| `resources.json` | `resource(p)`：路径 → `ResourceInfo` 或 `null` |
| `dependencies.json` | `dependencies(p)`：路径 → 路径数组 |
| `uids.json` | `uid_path(u)`：`uid://…` → 路径（解析不出为 `""`） |
| `autoloads.json` | `autoload_path(n)`：设置里每个 `autoload/<n>` 的名字 → 路径（没有 `*` 的为 `""`） |
| `sources.json` | `script_source(p)`：`scripts` 的每个路径 → `"project_api/sources/<n>.txt"`（回答的字节原样，`<n>` 的编法同 `scenes/`），或 `null`。回答可能与 `files/` 里拷贝的原字节不同：`SceneIndex` 经 `FileAccess::get_file_as_string()` 解码（`scene_index.cpp:1049-1055`），旧编译器读的是解码后的文本，新管线读原字节，两份都留 |
| `foreign.json` | `scripts` 与 `foreign_scripts` 的每个路径 → `{"plain": ForeignClass 或 null, "members": ForeignClass 或 null}`；`plain` 是 `foreign_class(p, false)`，只在 `p` 属于 `scripts` 时写出；`members` 是 `foreign_class(p, true)`，只在 `p` 属于 `foreign_scripts`（其他语言的脚本）时写出。`null` 是问过、方法给出 nullopt；没有这个成员是没问过 |

`literal_loads()`、`declares_functions()` 不导出：`SceneIndex::literal_loads()` 只是缓存 `ProjectApi::literal_loads()` 的结果（`scene_index.cpp:1058-1076`），`declares_functions()` 它不覆盖；两者都读 `script_source()`，回放时用 `ProjectApi` 自己的实现。`hold()` 只让载入的资源保持载入，回放时为空。

### 3.2 engine_api/classes.json

```
{"singletons": [...], "classes": {"Node": {
  "parent": "Object", "can_instantiate": true,
  "methods": {名字: EngineMethod}, "properties": {名字: EngineProperty},
  "signals": {名字: EngineMethod},
  "constants": {名字: {"value": 整数, "type": Type}},
  "enums": {名字: Type 或 null}}}}
```

每个类只记它自己声明的名字（ClassDB 的 `no_inheritance` 列表，属性去掉 group、subgroup、category，同 `class_db_api.cpp:161-163`），每个名字记 `EngineApi` 对这个类的回答：`find_method`、`find_property`、`find_signal`、`find_constant` 与 `constant_type`、`find_enum`（bitfield 为 `null`）。前四种给不出回答的名字不写，回放时照 `EngineApi` 的走法到父类去找；常量的 `value`、`type` 总写出。`singletons` 是 `Engine::get_singleton_list()` 里 `is_singleton()` 为真的，排序。`member_names()`、`enum_names()`、`class_list()` 只供补全，不导出（§4）。

### 3.3 单值编码

字段名同旧编译器的 C++ 成员名，按下表的次序写出，省略的字段取成员的默认初始值。值为 `Type` 的字段（`EngineParam` 的 `type`、`EngineMethod` 的 `return_type`、`EngineProperty` 的 `type`、常量的 `type`）总写出，`Type` 自己的 `kind` 也总写出：`Type::operator==` 不比 `names`、`base`、`values`（`types.h:141-143`），拿它判断“等于默认值”不可靠。可选的 `getter`、`setter` 没有时不写。

| 类型 | 字段 |
|---|---|
| `Type`（`types.h:42-68`） | `kind`（`TypeKind` 的名字，`types.h:17-38`，如 `"Object"`）、`name`、`nullable`、`args`（`Type` 数组）、`script`、`base`、`is_interface`、`is_async`、`optional_params`、`values`（`{"list": [[名字, 整数]...], "is_engine": bool}`）、`names`。`DEBUG_ENABLED` 下的 `lifetime` 不导出 |
| `EngineParam` | `name`、`type`、`default_value` |
| `EngineMethod` | `name`、`owner`、`params`、`default_count`、`return_type`、`is_vararg`、`is_static`、`is_virtual`、`hash` |
| `EngineProperty` | `name`、`type`、`writable`、`owner`、`getter`、`setter`（`EngineMethod`）、`index` |
| `SceneValue` | `type`、`class_name`、`script`、`integer`、`whole`、`text`、`items`、`path`、`typed`、`to_nodes` |
| `SceneNode` | `path`、`type`、`script`、`is_instance`、`instance_script`、`unique`、`properties`（`[[名字, SceneValue]...]`）、`instance` |
| `SceneConnection` | `signal`、`source`、`target`、`method`、`binds`、`unbinds`、`file` |
| `ScenePlace` | `resource`、`index`、`key` |
| `SceneNamedMember` | `from`、`animation`、`node`、`name`、`method`、`places` |
| `SceneResource` | `path`、`script`、`properties`、`unread` |
| `Scene` | `path`、`nodes`、`connections`、`base`、`named_members`、`resources` |
| `ForeignClass` | `name`、`native`、`base`、`members_known`、`properties`、`methods`、`signals`（`EngineMethod`）、`constants`（`EngineProperty`） |
| `ResourceInfo` | `type`、`script_class` |

## 4. 定义域：导出器问了哪些键

导出器按下表列举键并逐个询问，而不是录下某一次检查实际问过什么：回答因此与检查的次序无关，打乱次序跑旧编译器时也都答得上。定义域外的查询，回放给出“没有这个文件”时 `SceneIndex` 的回答（`FileAccess::file_exists()` 为假时它返回 nullopt、`""` 或空表），并记一次“未命中”，运行结束时列在观察记录的 notes 里。在编辑器里这样的路径仍可能存在：Windows 上大小写不同的写法、`.gdignore` 下或隐藏的文件。

| 查询 | 定义域 | 域外的回答 | 记未命中 |
|---|---|---|---|
| `scene(p)` | `files` ∪ `embedded_scenes` | nullopt | 是 |
| `resource(p)`、`dependencies(p)` | `files`：`SceneIndex::resource_files()` 的全部路径 | nullopt、空表 | 是 |
| `script_source(p)`、`foreign_class(p, false)` | `scripts`：拷贝了的脚本 | nullopt | 是 |
| `foreign_class(p, true)` | `foreign_scripts`：其他语言的脚本。逐个载入，所以导出器在任何载入之外问 | nullopt | 是 |
| `uid_path(u)` | `uids`：每个文件的 `ResourceLoader::get_resource_uid()`（`core/core_bind.cpp:163`，`6b1d992`），加上拷贝的文本文件里写出的每个 `uid://…` | `""` | 是 |
| `autoload_path(n)` | `autoloads`：设置里的每个 `autoload/<n>` | `""` | 否：设置里没有的名字本来就没有 autoload |
| `global_class_path(n)` | `global_class_paths()` 全表 | `""` | 否 |
| 各列表 | 原样 | — | — |
| `EngineApi` 的各查询 | ClassDB 的全部类及各自声明的名字、`Engine::get_singleton_list()` | 同 ClassDB 对未知类、未知名字：`false`、`""`、nullopt、`int` | 否 |

回放的 `EngineApi` 按 `ClassDBApi` 的走法沿父类找（`class_db_api.cpp:209-342`）。只有补全用的三个列表与编辑器不同：`class_list()` 按名字排序，`member_names()`、`enum_names()` 逐类向上列自己的名字。比较不涉及补全。

`constant_type(c, k)` 在编辑器里是 `find_enum(c, ClassDB 给 k 的 enum 名)`，从 `c` 往上找；回放取声明 `k` 的类 `d` 的回答，即从 `d` 往上找。两者只在 `c` 与 `d` 之间另有同名 enum 时不同。

## 5. inputs/：新管线的原始输入

不经过旧编译器的任何类型，读者 `snapshot_input.h` 不包含旧头文件。下面这些事实与旧编译器问的相同，所以不另存，新管线的读者经 `SnapshotDir::document()` 把 `project_api/` 的这几个文件当普通 JSON 读：`lists.json` 的 `main_scene`、`input_actions`；`resources.json`；`uids.json`；`foreign.json` 的 `plain`（`name`、`base`、`native` 即 B1 `ScriptClassInfo` 的 `global_name`、`base_script`、`native_base`）。

| 文件 | 内容 | 进 B1 的哪里 |
|---|---|---|
| `settings.json` | `{"autoloads": [{"name", "path", "singleton"}]}`，按设置的次序；`path` 去掉 `*` 后经 `ResourceUID::ensure_path()`（同 `scene_index.cpp:866-877`） | `ProjectSettings::autoloads`；`is_scene` 由扩展名定 |
| `global_classes.json` | `{"classes": [{"class", "path", "language", "base", "icon", "is_abstract", "is_tool"}]}`，`ProjectSettings::get_global_class_list()` 原样，按 `class` 排序（键见 `core/object/script_language.cpp:553-559`，`6b1d992`） | `GlobalClass` |
| `engine.json` | `{"classes": [EngineClass]}`，按名字排序，见下 | `EngineApiTable` |
| `foreign.json` | 其他语言的脚本路径 → 成员，见下 | 放进 `InputStore` 的 `ForeignMembers` |
| `models.json` | 没有文本的 PackedScene 文件（导入的场景、`.scn`）路径 → `"inputs/models/<n>.json"` | 随快照携带的 `SceneModel`，`Origin::Engine` |

`engine.json` 的类只含自己声明的成员，取自 ClassDB 的 `no_inheritance` 列表，字段同 B1 `snapshot/engine_api.h`：

- `EngineType`：`{"variant", "class_name", "hint", "hint_string", "usage"}`，PropertyInfo 字典原样。
- 方法：`name`、`owner`（本类）、`params`（`name`、`type`、`default_value`：`default_args` 对齐到末尾几个参数，`var_to_str()`，同 `class_db_api.cpp:77-81`）、`default_count`、`return_type`、`is_vararg`、`is_static`、`is_virtual`（`VIRTUAL` 或 `VIRTUAL_REQUIRED`）、`hash`（取 `ClassDBApi::find_method()` 给的，与旧编译器所用的是同一个数）。
- 属性：`name`、`type`（属性列表里的 PropertyInfo，不按 getter 改写，那是 S4 的解释）、`owner`、`writable`（setter 名非空且本类或祖先有这个方法）、`getter`、`setter`（方法名）、`index`（`compiler::builtin::property_index()`）。
- 信号：`name`、`owner`、`params`。常量：`name`、`value`、`enum_name`（`class_get_integer_constant_enum(本类, 名字, true)`）。enum：`name`、`is_bitfield`、`values`（`[[名字, 整数]...]`）。
- 类本身：`name`、`parent`、`can_instantiate`、`is_singleton`（`Engine::has_singleton()`）。

`foreign.json` 的每个脚本：`compiled`（`foreign_class(p, true)` 给出值为真），以及它自己声明的成员，按 `scene_index.cpp:1008-1036` 的切法去掉基类脚本的部分：`properties`（`name`、`type`）、`methods`（`name`、`params` 的 `name`、`type`、`has_default`、`return_type`、`is_static`、`is_vararg`）、`signals`（`name`、`params`）、`constants`（`name`、`type`、`value_text`）。常量的 `type` 由值得出：`variant` 为值的类型，对象的 `class_name` 是它脚本的全局类名，没有时是它的引擎类。

`models/<n>.json`：`{"nodes": [...], "connections": [...]}`，取自 `PackedScene::get_state()` 的 `SceneState`（方法见 `scene/resources/packed_scene.cpp:2508-2530`，`6b1d992`）：

- 节点：`name`、`parent`（`get_node_path(i, true)` 的文本，根为 `""`）、`type`、`instance`（实例化的 PackedScene 的路径，无则 `""`）、`instance_placeholder`、`script`（`{"state": "inherited"}`、`{"state": "set", "path": …}` 或 `{"state": "cleared"}`，取自名为 `script` 的存值）、`groups`、`index`。
- 连接：`signal`、`from`、`to`、`method`、`flags`、`unbinds`。
- 不导出：节点的其余存值、连接的 `binds`、4.6 的 `unique_id`（`SceneState` 没有绑定读它的方法，只在 `_bundled` 里）。`manifest.json` 的 `limits` 写明这一条。B2 决定要不要补。

读者造 `SceneModel` 的规则：`key` 为（路径，`""`），`content` 由 manifest 里这个文件的 `sha256` 与 `import_sha256` 两个字符串经 `FingerprintBuilder` 算出（`FileEntry::content` 同一算法），`origin` 为 `Engine`，`kind` 为 `Scene`，`type` 为 `"PackedScene"`；被实例化的场景和脚本按首次出现的次序合成 `ExtResource`，`id` 为 `"1"`、`"2"`…，`type` 为 `PackedScene` 或 `Script`，`path` 为路径，节点的 `instance` 和 `script` 指向它们。

`FileEntry` 的种类按扩展名定，扩展名的取法同 §6 第 4 步（`String::get_extension()` 再转小写；引擎的载入器认扩展名不分大小写，`core/io/resource_loader.cpp:77`，`6b1d992`）：`pet` → `Script`；`gd` → `GDScript`；`cs` → `CSharp`；类型继承自 `Script`（按 `engine.json` 的父类链查）的其他文件 → `OtherScript`；`tscn` → `TextScene`；`tres` → `TextResource`；`scn`，或类型为 `PackedScene` 的其他文件 → `BinaryScene`；`res` → `BinaryResource`；其余 → `Other`。文本类的 `text` 取拷贝的字节，超过 `MAX_SOURCE_BYTES` 为 `Unreadable`；其余的 `content` 同上算法。快照的视图为 `Disk`，`revision` 为 1，`unsaved` 都为假。

## 6. 观察记录

比较工具让每条管线在快照上跑出同一种文本记录，只比较记录。

**文件**：第一行 `# compare observations 1`；接着是 `# pipeline <名>`、`# snapshot <目录>`、`# build <manifest 的 build>`、`# seed <数>`、`# kinds <这次运行给出的种类，逗号连接>`、每条 note 一行 `# note <文本>`；然后每条记录一行，排序后写出。记录是制表符分隔的字段：种类、文件（无则 `-`）、其余字段。字段里的 `\`、制表符、换行、回车写成 `\\`、`\t`、`\n`、`\r`。

| 种类 | 文件 | 其余字段 | 配对键 |
|---|---|---|---|
| `summary` | `-` | `scripts=N`、`scenes=N`、`resources=N`、`failed=N` | 无（同文件即配对） |
| `diagnostic` | pet check 打印的文件 | 位置（`行:列`，列按码点；没有行的为 `-`）、严重度、消息、警告名 | 位置 |
| `reference` | 编译的脚本；场景检查的为场景路径 | 起点、终点（场景里的引用为 `-`）、来源（`compile` 或 `scene:<路径>`）、目标、声明种类、覆盖目标、类型、`scene`、`node`、`resource`、`property`、连接、具名成员、存值路径 | 起点 |
| `node_path` | 编译的脚本 | 起点、终点、文本、场景、`from`、`to` | 起点 |
| `module` | 编译的脚本 | 类路径、条目，再按条目：`class` 带全局名、引擎基类、基类脚本、`tool`、`abstract`；`function <名字>` 带标志、参数、结果类型、默认值个数、`base_signature`；`lambdas` 带个数 | 类路径与条目 |
| `verify` | 编译的脚本 | `ok`，或 `fail` 与校验器的消息 | 无 |

细则：

- **诊断**只取 pet check 打印的内容：文件、行列、严重度、消息、警告名（`pet_editor_plugin.cpp` 的 `diagnostic_line()`）。范围终点、所标的场景与节点、`runs` 不比较。旧编译器给自己算的行列；只存偏移的管线用 `position()` 在范围所在文件的文本上算起点，用户看到的行列有差别就会显出来。同一行打印几次就有几条。
- **位置**：`position(文本, 偏移)` 给出“行:列”，都从 1 起，列按码点（规范 §8.4；B1 `base::LineTable::position()`）。引用和节点路径的位置都经这一个函数，按编译的那个文件的文本算。
- **引用目标**写作 `种类|scope|name`，种类为旧 `DeclId::Kind` 的名字（`Script`、`Foreign`、`Engine`、`Language`、`Local`、`Node`、`Autoload`、`Unresolved`）；`Local` 的 name 是声明的字节偏移，写成 `Local|<文件>|<行:列>`。声明种类为 `SymbolKind` 的名字，或 `-`。连接写作 `signal|source|target|method`，具名成员写作 `from|animation|node|name|method 或 property`，存值路径为逗号连接的下标；没有的为空。
- **节点路径**的 `from`、`to` 写作节点路径，再对它所在的每个场景（由内向外）接 `;<场景>@<在那里的路径>`。
- **模块**：类路径按 `ClassImage::load()` 的取法，文件本身为文件路径，内部类为 `父::名字`（`src/runtime/class_image.cpp:391-397`）。`class` 条目：`global_name`、`base_class`、`base_script`、`is_tool`、`is_abstract`。函数的标志按固定次序取 `async,static,vararg,pub,override,abstract,inherited` 中为真的，逗号连接；参数为 `名字:类型键` 逗号连接，类型键与结果类型都用 `bytecode::type_key()`。lambda 的名字是生成的，不逐个记，每个类记一条个数。模块与校验只对没有错误的结果记（同 `script_compiler.cpp:115` 只载入无错的结果）。两条管线到 B10 之前都写现有的字节码格式，所以这两种记录由同一个函数 `add_module_records()` 生成。

**旧管线**（`make_old_pipeline()`）按 `build_project(false, true)` 的做法跑：

1. 回放的 `ProjectApi`、`EngineApi` 上建 `Workspace` 与 `Analysis`，开一个读回放项目的 `Analysis::Pass`。快照的 `compiler_id` 不等于本程序的 `compiler::compiler_id()` 时不跑，因为那不是同一个旧编译器。
2. 按 `pet_order`（或打乱后的次序）对每个 `.pet`：以 `script_source()` 的回答为源码调用 `Analysis::compile()`；错误与警告都记成诊断，文件为这个脚本。
3. 没有错误的结果照 `compile_script()` 的载入步骤补出适配层的加载错误（`script_compiler.cpp:115-165`）：校验失败为 `internal compiler error: <消息>`；有基类脚本时先递归处理基类（同一个 pass 里编译它，按 `extending` 的规则防环），基类得不到时为 `Base script <路径> could not be compiled.`；内部类以别的文件的类为基类时，也在这一步编译那个文件，保持编译次序。`ClassImage::load()` 本身的失败（链接、常量求值、内部类基类的载入消息）要运行时，不模拟，note 里写明。
4. `failed` 计有错误或加载错误的脚本；再对 `scene_paths()`（或打乱后的次序）调用 `check_scenes()`，每个结果的错误记成诊断，有错误的计入 `failed`；扩展名为 `tscn`、`scn` 的计为场景，其余为资源文件，扩展名按 Godot `String::get_extension()` 的取法（最后一个斜杠或反斜杠之后的最后一个点之后，`core/string/ustring.cpp:5049-5056`，`6b1d992`），再转小写，同 `script_compiler.cpp:229-230`。
5. 记 `summary`、各结果的引用（场景检查的来源为 `scene:<路径>`）、节点路径、模块与校验。回放的未命中写进 note。

**Godot 一侧**（`godot_observations()`）把 `check.json` 变成 `summary` 与 `diagnostic` 记录，行列用它打印的。

**打乱次序**：种子非 0 时，脚本次序用 `shuffled(pet_order, seed)`，场景次序用 `shuffled(scene_paths, seed + 1)`。`shuffled()` 是以 splitmix64 驱动的 Fisher–Yates，各平台相同。

## 7. 差异与台账

`diff()` 对两份记录按种类和文件求多重集之差；只比较两边都在 `# kinds` 里声明的种类，只有一边声明的列为跳过。是否跳过只看声明，不看有没有记录：编辑器 0 条诊断、离开 Godot 有几条，是差异，不是跳过。只在 A 的一条和只在 B 的一条配对键相同、且各是自己一边唯一一条带这个键的未配对记录时，配成“改变”。

**差异文件**每行一个 JSON 对象：`class`（未定性为 `""`）、`side`（`only-a`、`only-b`、`changed`）、`kind`、`file`、`a`、`b`（记录的字段以制表符连接，与观察文件里写法相同）。下一次运行用它算“新增”。

**台账**是一个 JSON 文件：

```json
{"format": 1, "classes": [
  {"id": "old-order-scenes", "conclusion": "old-order",
   "summary": "一句话：差在哪、为什么",
   "source": "规范行号、引擎提交、BACKLOG 条目或测量",
   "case": "最小用例，每份脚本不超过五行",
   "match": [{"kind": "diagnostic", "side": "only-b", "file": "res://*.pet", "a": "*", "b": "*Base script *"}]}
]}
```

- `conclusion` 取 `old-wrong`、`new-wrong`、`spec`、`engine`、`unspecified`、`wording`、`runtime`（重写计划第 5 节的七条规则），以及 `old-order`（旧编译器的结果随次序变）和 `tool`（本工具的缺口，例如编辑器里才有的加载消息）。
- `match` 里任一项成立即归入这一类；项内每个写出的成员都要成立。`file`、`a`、`b` 是匹配整个文本的通配模式：`*` 任意一串字节，`?` 一个字节，反斜杠加 `*`、`?` 或反斜杠表示这个字符本身。不用正则：`std::regex` 遇到写错的模式会抛异常，而引擎构建关闭了异常，台账里一处笔误就会让进程直接结束。按文件次序试，第一个成立的类拿走这条差异。
- 摘要报告总数、已定性、未定性、比上一次新增的条数，以及每类的条数（0 也列出，看得出哪些类已不再出现）。

## 8. 命令行

```
compare run --pipeline=old --snapshot=<目录> --out=<文件> [--seed=N] [--kinds=diagnostic,summary,...]
compare godot --snapshot=<目录> --out=<文件>
compare diff <A> <B> --ledger=<台账> --out=<差异文件> [--previous=<差异文件>]
compare inputs <目录>
compare --help
```

`diff` 把摘要打印到标准输出。

`inputs` 用新管线的读者 `load_snapshot_input()` 读快照的 `inputs/` 和它要的 `project_api/` 文档（§5），读法与 B3 相同。读进时向标准输出打印 `files: N`；每个有文件的种类一行 `  <FileKind 的枚举名>: N`，次序同枚举，0 个的不列；有读不出文本的文件时打印 `unreadable: N`；再打印 `engine classes: N` 与 `scene models: N`（快照带的引擎读出的模型）。读不进时，读者的每条错误向标准输出打印一行 `error: <消息>`，不打印计数。

`--help` 把用法打印到标准输出。

退出码：
- 0：命令做完了，`diff` 没有未定性的差异，`inputs` 读进了；`--help` 也是 0。
- 1：`diff` 有未定性的差异，或 `inputs` 有读不进的输入。
- 2：出错。包括读不了快照、台账或记录（台账里的模式只有字面错误时，也在读入时报出）；用法错；不认识的子命令；不带参数。都打印到标准错误：不带参数时只打印用法；其余打印一行 `compare: <原因>`，不认识的子命令再接用法。
