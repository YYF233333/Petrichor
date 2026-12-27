/-
Types: spec 01 §1.4.1, the productions from `type_params` on and items 4 and 5.
-/
module

public import Grammar.Read

public section

namespace Grammar
open Syntax

/-- [1.1.5], [1.4.1.4] `{ "?" }`, 255 at most. -/
def questions : Read UInt8 := do
  let all ← many do if ← takes (.sign "?") then return some () else return none
  if all.length > 255 then refuse "1.1.5" "more than 255 `?`"
  return all.length.toUInt8

/-- [1.4.1.4c] A part of a path with its `[ type_args ]`. -/
def typeSegment (deeper : Deeper) (which : Token → Option String) : Read TypeSegment := placed do
  let name ← ident which
  let args ← if ← isNext (.sign "[") then list1 "[" "]" deeper.type else pure []
  return (.mk · name.name args)

/-- [1.4.1] `type_path` -/
def typePath (deeper : Deeper) : Read TypePath := placed do
  let root ← typeSegment deeper Token.identifier?
  let members ← many do
    if ← takes (.sign ".") then return some (← typeSegment deeper Token.memberName?) else return none
  return (.mk · root members none)

/-- [1.4.1.3c] What the order of parameters depends on. -/
structure Given where
  /-- Written `...xs`. -/
  rest : Bool
  /-- A call can leave it out. -/
  optional : Bool

/-- [1.4.1.3c] A parameter behind `before`: what has to be given stands before what can be left out,
and `...xs`, which has no default, is the last one. -/
def inOrder {α : Type} (before : List Given) (item : Read (Given × α)) : Read (Given × α) := do
  if before.any (·.rest) then refuse "1.4.1.3c" "`...` is not the last parameter"
  let (given, found) ← item
  if !given.rest && !given.optional && before.any (·.optional) then
    refuse "1.4.1.3c" "a parameter that has to be given stands behind one that can be left out"
  return (given, found)

/-- [1.4.1.4] `func_param_type` -/
def funcTypeParam (deeper : Deeper) : Read (Given × FuncTypeParam) := do
  let first := (← get).index
  let rest ← takes (.sign "...")
  let type ← deeper.type
  let elided ← if rest then pure false else takes (.sign "=")
  if elided then need "..."
  return (⟨rest, elided⟩, .param (← since first) rest elided type)

/-- [1.4.1.3c] A list of parameters in brackets. -/
def parameters {α : Type} (item : Read (Given × α)) : Read (Part (List α)) := placed do
  let (found, _) ← listed "(" ")" true fun before => inOrder (before.map (·.1)) item
  return (.present · (found.map (·.2)))

/-- `[ "async" ] "func"`, which begins the type of a function and a lambda. -/
def atFunc : Read Bool := do
  match ← next, ← ahead 0 with
  | .word "func", _ | .word "async", .word "func" => return true
  | _, _ => return false

/-- [1.4.1.4] `type`. A `?` behind the result of a function belongs to the result ([1.4.1.4b]). -/
def type (deeper : Deeper) : Read TypeExpr := do
  if ← atFunc then placed do
    let async ← takes (.word "async")
    need "func"
    let params ← parameters (funcTypeParam deeper)
    let ret ← optional (takes (.sign "->")) deeper.type
    return (.func · async params ret)
  else if ← isNext (.sign "(") then placed do
    let inner ← brackets "(" ")" deeper.type
    let options ← questions
    return (.paren · inner options)
  else
    let first := (← get).index
    let .mk _ root members cut ← typePath deeper
    let options ← questions
    return .path (.mk (← since first) root members cut) options

/-- [1.4.1.5b] `type_param` -/
def typeParam (deeper : Deeper) : Read TypeParam := placed do
  let name ← declared
  let mut bounds := []
  if ← takes (.sign ":") then
    let first ← typePath deeper
    let more ← many do if ← takes (.sign "&") then return some (← typePath deeper) else return none
    bounds := first :: more
  let constraints := bounds.map .path
  return ({ loc := ·, name, constraints })

/-- [1.4.1.5a] `[ type_params ]` -/
def typeParams (deeper : Deeper) : Read (Option TypeParams) :=
  optional (isNext (.sign "[")) <| placed do
    let items ← list1 "[" "]" (typeParam deeper)
    return ({ loc := ·, items })

/-- [1.4.2f3] A type that no value can be written like: that of a function, also in
parentheses. -/
def isFunction : TypeExpr → Bool
  | .func .. => true
  | .paren _ inner _ => isFunction inner
  | .path .. | .hole .. => false

/-- [1.4.2f3], [1.4.2f4] `type_args` that cannot be a place in a value: several types, a comma
behind one, or the type of a function. -/
def onlyTypeArgs (deeper : Deeper) : Read (List TypeExpr) := do
  match ← listed "[" "]" false fun _ => deeper.type with
  | ([one], false) =>
    if !isFunction one then refuse "1.4.2f3" "this can be a value, too"
    return [one]
  | (types, _) => return types

end Grammar
