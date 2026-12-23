/-
Statements: spec 01 §1.4.2, with annotations (§1.4.1) and `if` (§1.2 item 3).
-/
import Grammar.Patterns

namespace Grammar
open Syntax

/-! ## Annotations -/

/-- [1.4.1.1e] Those that begin and end a region of ignored warnings: `warning_range_directive`. -/
def regions : List String := ["warning_ignore_start", "warning_ignore_restore"]

/-- [1.4.1] `export_group` -/
def exportGroups : List String := ["export_category", "export_group", "export_subgroup"]

/-- [1.4.1] `annotation_arg`: a value, or a type that no value can be written like. -/
def annotationArg (deeper : Deeper) : Read Expr := do
  let first := (← get).index
  let type ← attempt do
    let type ← deeper.type
    if !isFunction type then refuse "1.4.1" "this can be a value"
    if !(← isNext (.sign ",")) && !(← isNext (.sign ")")) then refuse "1.4.1" "the type goes on"
    return type
  match type with
  | some type => return .type (← since first) type
  | none => deeper.expr loosest

/-- [1.4.1] `annotation`, with its name. The groups and the regions are written with
brackets, and what is about warnings names one at least ([1.4.1.1e]). -/
def annotation (deeper : Deeper) : Read (String × Annotation) := do
  let first := (← get).index
  need "@"
  let some text := (← next).identifier? | refuse "1.4.1" "the annotation has no name"
  let name ← identifier
  let parens ← isNext (.sign "(")
  let args ← if parens then list "(" ")" (annotationArg deeper) else pure []
  if (regions.contains text || text == "warning_ignore") && args.isEmpty then
    refuse "1.4.1.1e" "no warning is named"
  if exportGroups.contains text && !parens then refuse "1.4.1" "the brackets are missing"
  return (text, .mk (← since first) (some name) parens args)

/-! ## Simple statements -/

/-- [1.4.1.2e] Whether the `:` that is next opens accessors and no type. -/
def opensAccessors : Read Bool := do
  match ← next, ← ahead 0, ← ahead 1 with
  | .sign ":", .word "get", .sign "=" | .sign ":", .word "set", .sign "=" | .sign ":", .newline, _ => return true
  | _, _, _ => return false

/-- [1.4.1] `var_decl` behind its name: the type, whether it is left to the value, and the value. -/
def varParts (deeper : Deeper) : Read (Option TypeExpr × Bool × Option Expr) := do
  if ← opensAccessors then return (none, false, none)
  typeAndValue deeper (deeper.expr loosest)

/-- [1.4.1] `const_decl` behind its name. -/
def constParts (deeper : Deeper) : Read (Option TypeExpr × Bool × Expr) := do
  match ← typeAndValue deeper (deeper.expr loosest) with
  | (type, inferred, some value) => return (type, inferred, value)
  | (_, _, none) => refuse "1.4.1" "a constant has a value"

/-- [1.4.2] `simple_stmt` -/
def simple (deeper : Deeper) : Read Stmt := do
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
    match ← list "(" ")" (deeper.expr loosest) with
    | [condition] => return (.assert · condition none)
    | [condition, message] => return (.assert · condition (some message))
    | _ => refuse "1.4.2" "`assert` takes a condition and a message"
  | _ => placed do
    let value ← deeper.expr loosest
    match (← next).text?.bind (List.lookup · assignments) with
    | some op =>
      take
      return (.assign · op value (← deeper.expr loosest))
    | none => return (.expr · value)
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

/-- [1.4.2] `match_branch` -/
def matchBranch (deeper : Deeper) : Read MatchBranch := placed do
  let patterns ← placed do return (.present · (← separated deeper.pattern))
  let guard ← optional (takes (.word "when")) (deeper.expr loosest)
  need ":"
  return (.mk · patterns guard (← suite deeper))

/-- [1.3.1d], [1.4.2] `"match" expr ":"` and a block below it. Where these do not follow,
`match` is a name. -/
def matchStmt? (deeper : Deeper) : Read (Option Stmt) := do
  let first := (← get).index
  let some subject ← attempt do
      need "match"
      let subject ← deeper.expr loosest
      need ":"
      if !(← atLine) then refuse "1.2.3c" "the branches begin in a line of their own"
      return subject
    | return none
  let branches ← placed do return (.present · (← block do return [← matchBranch deeper]))
  return some (.match_ (← since first) subject branches)

/-- [1.4.2] `compound_stmt` -/
def compound? (deeper : Deeper) : Read (Option Stmt) := do
  match ← next with
  | .word "if" => return some (← ifStmt deeper)
  | .word "while" => return some <| ← placed do
    take
    let condition ← deeper.expr loosest
    need ":"
    return (.while_ · condition (← suite deeper))
  | .word "for" => return some <| ← placed do
    take
    let name ← declared
    let type ← optional (takes (.sign ":")) deeper.type
    need "in"
    let iterable ← deeper.expr loosest
    need ":"
    return (.for_ · (some name) type iterable (← suite deeper))
  | .word "match" => matchStmt? deeper
  | _ => return none

/-! ## Lines of statements -/

/-- [1.1.4], [1.4.2] `stmt_line` and `stmt`: statements with `;` between them, the last of
which can be a compound one. `inBlock`: the line is one of a block, so that an annotation can
have its statement in the next one. -/
def statements (deeper : Deeper) (inBlock : Bool) : Read (List Stmt) := do
  let (found, _) ← repeated ([], true) fun (found, more) => do
    if !more then return none
    if ← isNext (.sign "@") then
      let first := (← get).index
      let (name, note) ← annotation deeper
      if regions.contains name then
        if !(← atLine) then refuse "1.4.1.1e" "a line break follows the directive"
        return some (.annotation note :: found, false)
      if name != "warning_ignore" then refuseAt first "1.4.2" "not an annotation of a statement"
      if inBlock then nextLine
      return some (.annotation note :: found, true)
    if let some last ← compound? deeper then return some (last :: found, false)
    let one ← simple deeper
    if ← takes (.sign ";") then return some (one :: found, !(← atEnd))
    return some (one :: found, false)
  return found.reverse

end Grammar
