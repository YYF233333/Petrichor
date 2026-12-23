/-
Declarations: spec 01 §1.4.1.
-/
import Grammar.Statements

namespace Grammar
open Syntax

/-! ## Accessors -/

/-- [1.4.1] `named_acc` -/
def namedAccessor : Read Accessor := placed do
  let set ← isNext (.word "set")
  if !set && !(← isNext (.word "get")) then refuse "1.4.1" "`get` or `set` is missing"
  take
  need "="
  return (.named · set (← identifier))

/-- [1.1.4], [1.4.1] A line of the block of accessors: named ones with commas between and behind
them, or one with its body. A `;` ends the line. -/
def accessorLine (deeper : Deeper) : Read (List Accessor) := do
  match ← next, ← ahead 0 with
  | _, .sign "=" =>
    let first ← namedAccessor
    let more ← many do
      if (← isNext (.sign ",")) && (← ahead 0) != .newline then take; return some (← namedAccessor)
      else return none
    let _ ← takes (.sign ",")
    let _ ← takes (.sign ";")
    return first :: more
  | .word "get", _ =>
    return [← placed do
      take
      if ← isNext (.sign "(") then brackets "(" ")" (pure ())
      need ":"
      return (.getter · (← suite deeper))]
  | .word "set", _ =>
    return [← placed do
      take
      let params ← placed do
        let value ← brackets "(" ")" <| placed do return (.mk · false (some (← declared)) none false false none)
        return (.present · [value])
      need ":"
      return (.setter · params (← suite deeper))]
  | _, _ => refuse "1.4.1" "`get` or `set` is missing"

/-- [1.4.1] `[ ":" accessors ]`. Behind the block of a lambda they can begin in the next line ([1.2.4f]). -/
def accessors (deeper : Deeper) : Read (Option (Part (List Accessor))) := do
  if (← get).afterBlock && (← atLine) && (← get).here.token == .sign ":" then nextLine
  optional (takes (.sign ":")) <| placed do
    return (.present · (← if ← atLine then block (accessorLine deeper) else separated namedAccessor))

/-! ## Members without members of their own -/

/-- [1.4.1.2f] A text and a region of ignored warnings are no body of a function. -/
def doesSomething : Block → Bool
  | .present _ stmts => stmts.any fun
    | .expr _ (.literal _ (.string _)) | .annotation _ => false
    | _ => true
  | .missing _ => false

/-- What stands before a declaration: the number of its first word, its annotations and their names. -/
structure Front where
  first : UInt32
  notes : Option Annotations
  names : List String

/-- [1.4.1] `field_list` -/
def fields (deeper : Deeper) : Read (Group Field) := placed do
  let items ← list "(" ")" <| placed do
    let name ← identifier
    need ":"
    return ({ loc := ·, name, type := ← deeper.type })
  return ({ loc := ·, items })

/-- [1.4.1] `enum_case`. The cases of an enum without a name are used by themselves ([1.3.1c1]). -/
def enumCase (deeper : Deeper) (named : Bool) : Read EnumValue := placed do
  let name ← if named then identifier else declared
  let case ← if ← isNext (.sign "(") then do
      let payload ← fields deeper
      if payload.items.isEmpty then refuse "1.4.1" "the brackets are empty"
      pure (EnumCase.payload payload)
    else if ← takes (.sign "=") then pure (EnumCase.number (← deeper.expr loosest))
    else pure EnumCase.plain
  return ({ loc := ·, name, case })

/-- [1.4.1] `func_decl` behind `pub` and `static`. `asked`: what an interface asks for needs no
body, and neither does an abstract method ([1.4.1.2f]). -/
def function (deeper : Deeper) (front : Front) (pub static asked : Bool) : Read Item := do
  let async ← takes (.word "async")
  need "func"
  let name ← declared
  let typeParams ← typeParams deeper
  let (params, ret) ← signature deeper
  let body ← optional (takes (.sign ":")) (suite deeper)
  if body.any (!doesSomething ·) then refuse "1.4.1.2f" "the function has no body"
  if body.isNone && !asked && (static || !front.names.contains "abstract") then
    refuse "1.4.1.2f" "the function has no body"
  if !defaultsFit body.isSome params then refuse "1.4.1.3b" "a default does not fit the body"
  return .func (← since front.first) front.notes pub static async (some name) typeParams params ret body

/-- [1.4.1] `storage_or_func`, `const_decl`, `enum_decl` and `signal_decl`. -/
def plainMember (deeper : Deeper) (asked : Bool) (front : Front) (pub : Bool) : Read Item := do
  match ← next with
  | .word "const" =>
    take
    let name ← declared
    let (type, inferred, value) ← constParts deeper
    return .const (← since front.first) front.notes pub (some name) type inferred value
  | .word "signal" =>
    take
    let name ← declared
    let fields ← optional (isNext (.sign "(")) (fields deeper)
    return .signal (← since front.first) front.notes pub (some name) fields
  | .word "enum" =>
    take
    let name ← optional (return (← next).identifier?.isSome) declared
    let typeParams ← if name.isSome then typeParams deeper else pure none
    -- [1.4.1.2b]
    if (← atLine) && (← get).here.token == .sign "{" then enterLine
    let values ← placed do return (.present · (← list1 "{" "}" (enumCase deeper name.isSome)))
    return .enum (← since front.first) front.notes pub name typeParams values
  | _ =>
    let static ← takes (.word "static")
    if ← takes (.word "var") then
      let name ← declared
      let (type, inferred, value) ← varParts deeper
      let accessors ← accessors deeper
      return .var (← since front.first) front.notes pub static (some name) type inferred value accessors
    function deeper front pub static asked

/-! ## The items of a class -/

/-- [1.4.1] `base` -/
def base (deeper : Deeper) : Read Extends := placed do
  need "extends"
  match ← next with
  | .literal (.string path) => return ({ loc := ·, base := ← placed do take; return (.script · path) })
  | _ => return ({ loc := ·, base := .path (← typePath deeper) })

/-- [1.4.1] `interfaces` -/
def interfaces (deeper : Deeper) : Read (Group TypeExpr) := placed do
  need "implements"
  let items ← separated deeper.type
  return ({ loc := ·, items })

/-- [1.4.1] `member`, `base`, `interfaces` and `global_name`: what can stand in a class or a file,
by `declaration` the declarations of it. -/
def member (deeper : Deeper) (declaration : Front → (pub : Bool) → Read Item) : Read (List Piece) := do
  let first := (← get).index
  -- [1.4.1.1d] The annotations of what follows them.
  let notes ← many do
    match ← next, ← ahead 0 with
    | .sign "@", .word name =>
      if regions.contains name || exportGroups.contains name then return none
      let note ← annotation deeper
      nextLine
      return some note
    | _, _ => return none
  let place ← since first
  let alone {α : Type} (clause : String) : Read α := refuseAt first clause "this annotation cannot stand here"
  let piece (standing : Standing) (item : Item) : Read (List Piece) := do
    if !notes.isEmpty then alone "1.4.1.1d"
    return [⟨first, standing, item⟩]
  match ← next with
  | .sign "@" =>
    let here := (← get).index
    let (name, note) ← annotation deeper
    -- [1.4.1.1e]
    if !(← atLine) then refuse "1.4.1.1e" "a line break follows the directive"
    if exportGroups.contains name then return ← piece .member (.annotation note)
    if notes.any (·.1 != "warning_ignore") then alone "1.4.1.1e"
    return notes.map (fun (_, note) => ⟨first, .member, .annotation note⟩) ++ [⟨here, .note, .annotation note⟩]
  | .literal (.string _) =>
    let item ← placed do take; return .comment
    -- [1.4.1.2a]
    if !(← atLine) then refuse "1.4.1.2a" "a line break follows the text"
    piece .note item
  | .word "pass" => piece .member (← placed do take; return .pass)
  | .word "class_name" => piece .className (← placed do
      take
      let name ← declared
      return (.className · (some name) (← typeParams deeper)))
  | .word "extends" => piece .extends_ (.extends_ (← base deeper))
  | .word "implements" => piece .implements (.implements (← interfaces deeper))
  | _ =>
    let group := if notes.isEmpty then none else some ⟨place, notes.map (·.2)⟩
    let pub ← takes (.word "pub")
    return [⟨first, .member, ← declaration ⟨first, group, notes.map (·.1)⟩ pub⟩]

/-- [1.1.4] The items in a line, with `;` between them. The parts of a head need none
([1.4.1.1a]). -/
def memberLine (deeper : Deeper) (declaration : Front → (pub : Bool) → Read Item) : Read (List Piece) := do
  let (found, _) ← repeated ([], true) fun (found, more) => do
    if !more then return none
    let pieces ← member deeper declaration
    let inHead := pieces.any (!·.standing matches .note | .member)
      && ((← isNext (.word "extends")) || (← isNext (.word "implements")))
    let more ← if inHead then pure true else if ← takes (.sign ";") then pure !(← atLine) else pure false
    return some (pieces.reverse ++ found, more)
  return found.reverse

/-- [1.4.1.1a] The first part of a head that stands where it cannot: twice, behind a member, or in
a file behind `implements`. `seen`: what stands before. -/
def outOfPlace (file : Bool) : (seen : List Standing) → List Piece → Option Piece
  | _, [] => none
  | seen, piece :: more =>
    let wrong : Bool := match piece.standing with
      | .note | .member => false
      | clause => seen.contains clause || seen.contains .member || (file && seen.contains .implements)
          || (!file && clause == .className)
    if wrong then some piece else outOfPlace file (piece.standing :: seen) more

/-- [1.4.1.1a] The items, if the head stands before them. -/
def inPlace (file : Bool) (seen : List Standing) (pieces : List Piece) : Read (List Item) := do
  match outOfPlace file seen pieces with
  | some piece => refuseAt piece.first "1.4.1.1a" "a part of the head that cannot stand here"
  | none => return pieces.map (·.item)

/-! ## Members with members of their own -/

/-- [1.4.1.2c] What can stand in a struct. -/
def structMember? : Item → Option StructMember
  | .var loc notes false false name type inferred init none => some (.field loc notes name type inferred init)
  | .func loc notes false static async name typeParams params ret (some body) =>
    some (.method loc notes static async name typeParams params ret body)
  | .annotation note => some (.annotation note)
  | .comment loc => some (.comment loc)
  | .pass loc => some (.pass loc)
  | _ => none

/-- [1.4.1.2d] What can stand in an interface. -/
def interfaceMember? : Item → Option InterfaceMember
  | .var loc notes false false name (some type) false none none => some (.property loc notes name type)
  | .signal loc notes false name fields => some (.signal loc notes name fields)
  | .func loc notes false false async name typeParams params ret none =>
    some (.method loc notes async name typeParams params ret)
  | .annotation note => some (.annotation note)
  | .pass loc => some (.pass loc)
  | _ => none

/-- The block of a struct or an interface, whose members are those that `which` knows. -/
def blockOf {α : Type} (deeper : Deeper) (asked : Bool) (clause : String) (which : Item → Option α) :
    Read (Part (List α)) := placed do
  let pieces ← block (memberLine deeper (plainMember deeper asked))
  let members ← pieces.mapM fun piece => match which piece.item with
    | some member => pure member
    | none => refuseAt piece.first clause "this member cannot stand here"
  return (.present · members)

/-- [1.4.1] A declaration of any kind. -/
def anyMember (deeper : Deeper) (front : Front) (pub : Bool) : Read Item := do
  match ← next, ← ahead 0 with
  | .word "class", _ =>
    take
    let name ← declared
    let typeParams ← typeParams deeper
    let base ← optional (isNext (.word "extends")) (base deeper)
    let interfaces ← optional (isNext (.word "implements")) (interfaces deeper)
    need ":"
    let head := (if base.isSome then [.extends_] else []) ++ (if interfaces.isSome then [.implements] else [])
    let body ← placed do return (.block · (← inPlace false head (← block deeper.members)))
    return .class_ (← since front.first) front.notes pub (some name) typeParams base interfaces body
  | .word "struct", .word _ =>
    take
    let name ← declared
    let typeParams ← typeParams deeper
    need ":"
    let body ← blockOf deeper false "1.4.1.2c" structMember?
    return .struct (← since front.first) front.notes pub (some name) typeParams body
  | .word "interface", .word _ =>
    take
    let name ← declared
    let typeParams ← typeParams deeper
    let bases ← optional (takes (.word "extends")) <| placed do
      let items ← separated deeper.type
      return ({ loc := ·, items })
    need ":"
    let body ← blockOf deeper true "1.4.1.2d" interfaceMember?
    return .interface (← since front.first) front.notes pub (some name) typeParams bases body
  | _, _ => plainMember deeper false front pub

/-- The members in a line of a class or a file. -/
def members (deeper : Deeper) : Read (List Piece) := memberLine deeper (anyMember deeper)

end Grammar
