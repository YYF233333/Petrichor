/-
Patterns: spec 01 §1.6.
-/
import Grammar.Values

namespace Grammar
open Syntax

/-- [1.6] What a list in a pattern holds: its items, and a `..` behind them ([1.6.2]). -/
def withRest {α : Type} (first last : String) (item : Read α) : Read (List α × Option Loc) := do
  let one : Read (α ⊕ Loc) := do
    if ← isNext (.sign "..") then return .inr (← placed do take; return id) else return .inl (← item)
  let found ← list first last one
  match found.dropWhile (·.isLeft) with
  | [] => return (found.filterMap (·.getLeft?), none)
  | [.inr rest] => return (found.filterMap (·.getLeft?), some rest)
  | _ => refuse "1.6.2" "`..` stands at the end only"

/-- [1.6] `pattern_part` -/
def patternPart (deeper : Deeper) : Read ConstructorPart := do
  match (← next).identifier?, ← ahead 0 with
  | some _, .sign "=" => placed do
    let name ← identifier
    take
    return (.field · name (← deeper.pattern))
  | _, _ => return .pattern (← deeper.pattern)

/-- [1.6] `map_pair` -/
def mapPair (deeper : Deeper) : Read DictPatternEntry := placed do
  let key ← deeper.expr loosest
  return (.entry · key (← optional (takes (.sign ":")) deeper.pattern))

/-- [1.6], [1.6.3] `type_path "(" ... ")"`, if the pattern ends behind it. Whether the path is
that of a type, only names tell. -/
def constructor (deeper : Deeper) : Read Pattern := placed do
  let path ← typePath deeper
  let parts ← placed do return (.present · (← withRest "(" ")" (patternPart deeper)))
  match ← next with
  | .sign "," | .sign ":" | .sign ")" | .sign "]" | .sign "}" | .word "when" => return (.constructor · path parts)
  | _ => refuse "1.6.3" "the pattern goes on"

/-- [1.6], [1.6.1] -/
def pattern (deeper : Deeper) : Read Pattern := do
  match ← next with
  | .word "_" => placed do take; return .wildcard
  | .word "var" => placed do take; return (.bind · (some (← declared)))
  | .sign "[" => placed do
    let (items, rest) ← withRest "[" "]" deeper.pattern
    return (.array · items rest)
  | .sign "{" => placed do
    let (entries, rest) ← withRest "{" "}" (mapPair deeper)
    return (.dict · entries rest)
  | _ => either (constructor deeper) (placed do return (.value · (← deeper.expr loosest)))

end Grammar
