import Basis.Syntax

/- The claims of 02 §2.5 about annotations that stand with the rules of 01 on where they are written. -/

namespace Basis
open Lexical

clause "2.5l" "5c3d6b3ec225"
| "| `@warning_ignore(...)`" : fact AnnotationLines StatementAnnotation MatchBranches
| "按诊断名抑制" : fact NoteNeeded NoteReachesStatement NoteReachesNext
| "（不可抑制编译错误）" : fact NoteOfError
| "；未命中任何实际警告时" : worded "nothing is said of it, as in Godot (NoteUnused)" "@warning_ignore(\"onready_export\") var a := 1" unlike NoteUnused
| "它管不到里面的缩进块" : fact NoteAboveBlock NoteAboveElse
| "；其他语句整条都算" : fact NoteAboveLambda
| "体与 `:` 写在同一行时" : fact NoteAboveLine
| "例如标在函数前时" : fact NoteAboveBlock
| "`@warning_ignore_start(...)`" : fact NoteRegion NoteRegionOver
| "对已在抑制的诊断名" : fact NoteRegionTwice

end Basis
