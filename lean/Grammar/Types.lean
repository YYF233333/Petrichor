/-
Types: spec 01 §1.4.1, the productions from `type_params` on and items 4 and 5.
-/
import Grammar.Read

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

/-- [1.4.1.3c] What a list of parameters says of one of them. -/
structure Given where
  /-- Written `...xs`. -/
  rest : Bool
  /-- A call can leave it out. -/
  optional : Bool

/-- [1.4.1.3c] Those that a call can leave out come behind those that it cannot, and `...xs`
is the last one and has no default. -/
def inOrder : List Given → Bool
  | [] => true
  | one :: more =>
    if one.rest then !one.optional && more.isEmpty
    else inOrder more && (!one.optional || more.all fun other => other.rest || other.optional)

/-- [1.4.1.4] `[ "..." ] type [ "=" "..." ]` -/
def funcTypeParam (deeper : Deeper) : Read FuncTypeParam := placed do
  let rest ← takes (.sign "...")
  let type ← deeper.type
  let elided ← takes (.sign "=")
  if elided then need "..."
  return (.param · rest elided type)

/-- [1.4.1.3c] -/
def givenType : FuncTypeParam → Given
  | .param _ rest elided _ => ⟨rest, elided⟩
  | .missing _ => ⟨false, false⟩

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
    let params ← placed do
      let items ← list "(" ")" (funcTypeParam deeper)
      if !inOrder (items.map givenType) then refuse "1.4.1.3c" "the parameters are out of order"
      return (.present · items)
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
  match ← listed "[" "]" deeper.type with
  | ([], _) => refuse "1.4.1" "the brackets are empty"
  | ([one], false) =>
    if !isFunction one then refuse "1.4.2f3" "this can be a value, too"
    return [one]
  | (types, _) => return types

end Grammar
