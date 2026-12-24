import Basis.Select
import Basis.EngineConstruct
import Basis.EngineTypes

/- The claims of 02 §2.2.2 on names that a base has. The rest of §2.2 has none yet, so `Basis.lean` does not ask for it whole. -/

namespace Basis
open Godot

clause "2.2.2a" "73867a205e85"
| "**重名**" : fact DeclaredAgain OverField OverSignal
| "基类包括引擎原生基类" : fact OverEngine
| "成员指字段、属性、方法" : names
| "只有下列各项另有规定" : names

clause "2.2.2a1" "022979227766"
| "**方法**：可以覆盖" : fact DeclaredAgain
| "引擎原生基类的方法里" : fact OverEngine
| "其余的不能" : fact OverNative unlike OverNativeAnyway
| "引擎给每个对象的 `free`" : principle "A2.2" "`o.free()` would run the engine's and not the method that is declared. What Godot does stands in docs/engine-facts.md, tried with 4.8-stable"

clause "2.2.2a2" "95cfd4baf8da"
| "**构造与静态初始化入口**" : fact OwnInit
| "`new` 保留为类的构造入口名" : principle "A6.1" "`C.new` is one thing, and a method by that name would be a second"

clause "2.2.2a3" "b51b06f59a0f"
| "**内部类**" : choice innerNames
| "派生类的代码里" : fact ClassAgain
| "例如 `class Sub" : fact ClassAgain

clause "2.2.2a4" "e589e7c3ae17"
| "**引擎方法的名字**" : choice engineNames unlike OverEngine
| "只看这个类自己的引擎基类" : principle "A2.3" "where no base has a method by the name, the name means the member that is declared and nothing else, so nothing speaks for a refusal"
| "GDScript 不查这一条" : fact OverEngine
| "`var _ready = func" : fact ReadyAsVariable
| "声明 `class get_name:`" : fact ClassTakesCall

end Basis
