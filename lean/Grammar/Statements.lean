/-
Statements: spec 01 §1.4.2, with annotations (§1.4.1) and `if` (§1.2 item 3).
-/
module

public import Grammar.Patterns

public section

namespace Grammar
open Syntax

/-! ## Annotations -/

/-- [1.4.1.1e] Those that begin and end a region of ignored warnings: `warning_range_directive`. -/
def regions : List String := ["warning_ignore_start", "warning_ignore_restore"]

/-- [1.4.1] `export_group` -/
def exportGroups : List String := ["export_category", "export_group", "export_subgroup"]

/-- [1.4.1], [1.4.1.1f] `annotation_arg` of the annotation `name`: a type for these two, a value for any other. -/
def annotationArg (deeper : Deeper) (name : String) : Read Expr := do
  if name != "parent" && name != "owner" then return ← deeper.expr loosest
  let first := (← get).index
  let type ← deeper.type
  return .type (← since first) type

/-- [1.4.1] `annotation`, with its name. The groups and the regions are written with
brackets, and what is about warnings names one at least ([1.4.1.1e]). -/
def annotation (deeper : Deeper) : Read (String × Annotation) := do
  let first := (← get).index
  need "@"
  let some text := (← next).identifier? | refuse "1.4.1" "the annotation has no name"
  let name ← identifier
  let warns := regions.contains text || text == "warning_ignore"
  let parens ← isNext (.sign "(")
  if !parens && (warns || exportGroups.contains text) then refuse "1.4.1" "the brackets are missing"
  let args ← if parens then listed "(" ")" (!warns) fun _ => annotationArg deeper text else pure ([], false)
  let note := .mk (← since first) (some name) parens args.1
  modify fun left => { left with notes := note :: left.notes }
  return (text, note)

/-! ## Simple statements -/

/-- [1.4.1] `var_decl` behind its name: the type, whether it is left to the value, and the value. -/
def varParts (deeper : Deeper) : Read (Option TypeExpr × Bool × Option Expr) :=
  typeAndValue deeper fun _ => deeper.expr loosest

/-- [1.4.1] `const_decl` behind its name. -/
def constParts (deeper : Deeper) : Read (Option TypeExpr × Bool × Expr) := do
  match ← varParts deeper with
  | (type, inferred, some value) => return (type, inferred, value)
  | (_, _, none) => refuse "1.4.1" "a constant has a value"

/-- Whether a value is a lambda, also one in parentheses. -/
def isLambda : Expr → Bool
  | .lambda .. => true
  | .paren _ inner => isLambda inner
  | _ => false

/-- [1.4.2] `simple_stmt`. A lambda alone is none. -/
def simple (deeper : Deeper) : Read Stmt := do
  -- Its body takes the rest of the line, so nothing can call it.
  if ← atFunc then refuse "1.4.2" "nothing calls a lambda that stands alone"
  match ← next with
  | .word "var" => placed do
    take
    let name ← declared
    let (type, inferred, value) ← varParts deeper
    return (.var · (some name) type inferred value)
  | .word "const" => placed do
    take
    let name ← declared
    let (type, inferred, value) ← constParts deeper
    return (.const · (some name) type inferred value)
  | .word "return" => placed do
    take
    return (.return_ · (← optional (return !(← atEnd)) (deeper.expr loosest)))
  | .word "break" => word .break_
  | .word "continue" => word .continue_
  | .word "breakpoint" => word .breakpoint
  | .word "pass" => word .pass
  | .word "assert" => placed do
    take
    let (condition, message) ← brackets "(" ")" do
      let condition ← deeper.expr loosest
      let more := (← isNext (.sign ",")) && (← ahead 0) != .sign ")"
      let message ← optional (if more then takes (.sign ",") else return false) (deeper.expr loosest)
      let _ ← takes (.sign ",")
      return (condition, message)
    return (.assert · condition message)
  | _ => placed do
    let value ← deeper.expr loosest
    match (← next).text?.bind (List.lookup · assignments) with
    | some op =>
      take
      return (.assign · op value (← deeper.expr loosest))
    | none =>
      if isLambda value then refuse "1.4.2" "nothing calls a lambda that stands alone"
      return (.expr · value)
where
  word (make : Loc → Stmt) : Read Stmt := placed do take; return make

/-! ## Compound statements -/

/-- [1.4.2] `"if" expr ":" suite` -/
def ifStmt (deeper : Deeper) : Read Stmt := placed do
  let first ← branch
  let more ← many do if ← goesOn "elif" then return some (← branch) else return none
  let last ← optional (goesOn "else") <| placed do
    take
    need ":"
    return (.mk · (← suite deeper))
  return (.if_ · (first :: more) last)
where
  branch : Read IfBranch := placed do
    take
    let condition ← deeper.expr loosest
    need ":"
    -- [1.2.3b] As long as this one has no `else`, it could take the one in the next line.
    return (.mk · condition (← withReader ({ · with openIf := true }) (suite deeper)))

/-- [1.4.2] Refuses the annotation that is next if it is none of `names`. -/
def onlyNotes (names : List String) : Read Unit := do
  if let .word name ← ahead 0 then
    if !names.contains name then
      take
      refuse "1.4.2" "not an annotation of a statement or a branch"

/-- [1.4.2] `{ annotation } match_branch`. The tree has no place for the annotations: only that of the
branch covers them. `Source.notes` has them. -/
def matchBranch (deeper : Deeper) : Read MatchBranch := placed do
  let _ ← many do
    if !(← isNext (.sign "@")) then return none
    onlyNotes ["warning_ignore"]
    let (_, note) ← annotation deeper
    nextLine
    return some note
  let patterns ← placed do return (.present · (← separated deeper.pattern))
  let guard ← optional (takes (.word "when")) (deeper.expr loosest)
  need ":"
  return (.mk · patterns guard (← suite deeper))

/-- [1.4.2] `"match" expr ":"` and a block below it. A `pass` among the branches does nothing, and the
tree has none. -/
def matchStmt (deeper : Deeper) : Read Stmt := placed do
  need "match"
  let subject ← deeper.expr loosest
  need ":"
  let branches ← placed do return (.present · (← block do
    if ← takes (.word "pass") then return [] else return [← matchBranch deeper]))
  return (.match_ · subject branches)

/-- [1.4.2] A statement, and whether it is a compound one. -/
def statement (deeper : Deeper) : Read (Bool × Stmt) := do
  match ← next with
  | .word "if" => return (true, ← ifStmt deeper)
  | .word "while" => return (true, ← placed do
    take
    let condition ← deeper.expr loosest
    need ":"
    return (.while_ · condition (← suite deeper)))
  | .word "for" => return (true, ← placed do
    take
    let name ← declared
    let type ← optional (takes (.sign ":")) deeper.type
    need "in"
    let iterable ← deeper.expr loosest
    need ":"
    return (.for_ · (some name) type iterable (← suite deeper)))
  -- [1.3.1d] Where no `:` and block follow, `match` is a name.
  | .word "match" => either (return (true, ← matchStmt deeper)) do
    let named ← simple deeper
    if ← atEnd then return (false, named) else refuse "1.1.4" "something follows in the same line"
  | _ => return (false, ← simple deeper)

/-! ## Lines of statements -/

/-- [1.1.4], [1.4.2] `stmt_line` and `stmt`: statements with `;` between them, the last of
which can be a compound one. `inBlock`: the line is one of a block. An annotation can have its
statement in the next line then; a body in the line of its `:` has none. -/
def statements (deeper : Deeper) (inBlock : Bool) : Read (List Stmt) := do
  let (found, _) ← repeated ([], true) fun (found, more) => do
    if !more then return none
    if ← isNext (.sign "@") then
      onlyNotes ("warning_ignore" :: regions)
      if !inBlock then
        take
        refuse "1.4.2" "an annotation stands above the line with the body"
      if let .word name ← ahead 0 then
        if regions.contains name && found.any (!· matches .annotation _) then
          take
          refuse "1.4.2" "the directive stands in a line of its own"
      let (name, note) ← annotation deeper
      if regions.contains name then
        if !(← atLine) then refuse "1.4.1.1e" "a line break follows the directive"
        return some (.annotation note :: found, false)
      nextLine
      modify ({ · with owed := [name] })
      return some (.annotation note :: found, true)
    modify ({ · with owed := [] })
    let (compound, one) ← statement deeper
    let more ← if compound then pure false else if ← semicolon then pure !(← atEnd) else pure false
    return some (one :: found, more)
  return found.reverse

end Grammar
