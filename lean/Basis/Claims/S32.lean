import Basis.Infer
import Basis.EngineConvert

/- The claims of 03 §3.2. -/

namespace Basis
open Godot

clause "3.2.1h1" "855044d0d014"
| "数组与字典字面量分别按目标的元素类型" : principle "4.22" "each item has the place that the type of the whole gives it"
| "`Packed*Array` 目标给出" : principle "4.22" "the same for what such an array holds"
| "裸容器或 `Variant` 目标" : fact NameKeyBare NameKeyVariant
| "Lua 风格的键（§1.4.2）" : fact NameKeyText NameKeyName NameKeyArgument unlike NameKeyPath
| "只有按 `Variant` 检查时" : fact NameKeyBare NameKeyVariant NameKeyOfVariants TextKeyByName
| "没有目标、键类型要靠推断时" : choice textKeys unlike NameKeyInferred
| "例如 `var d := {a = 1}`" : choice textKeys
| "`var d: Dictionary[StringName, int] = {a = 1}`" : fact NameKeyName NameKeyBare
| "`var d: Dictionary = {\"a\": 1}`" : fact TextKeyBare

end Basis
