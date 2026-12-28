/-
Declarations: spec 01 §1.4.1.
-/
module

public import Grammar.Statements

public section

namespace Grammar
open Syntax

/-! ## Accessors -/

/-- [2.2.4] The word that begins an accessor. There is one for each direction. -/
def direction (set : Bool) : Read Unit := do
  if (← get).accessors.contains set then refuse "2.2.4" s!"a second `{if set then "set" else "get"}`"
  modify fun left => { left with accessors := set :: left.accessors }
  take

/-- [1.4.1] `named_acc` -/
def namedAccessor : Read Accessor := placed do
  let set ← isNext (.word "set")
  if !set && !(← isNext (.word "get")) then refuse "1.4.1" "`get` or `set` is missing"
  direction set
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
    let _ ← semicolon
    return first :: more
  | .word "get", _ =>
    return [← placed do
      direction false
      if ← isNext (.sign "(") then brackets "(" ")" (pure ())
      need ":"
      return (.getter · (← suite deeper))]
  | .word "set", _ =>
    return [← placed do
      direction true
      let params ← placed do
        let value ← brackets "(" ")" <| placed do return (.mk · false (some (← declared)) none false false none)
        return (.present · [value])
      need ":"
      return (.setter · params (← suite deeper))]
  | _, _ => refuse "1.4.1" "`get` or `set` is missing"

/-- [1.4.1] `[ ":" accessors ]`. Behind the block of a lambda they can begin in the next line ([1.2.4f]). -/
def accessors (deeper : Deeper) : Read (Option (Part (List Accessor))) := do
  if (← get).afterBlock && (← atLine) && (← get).here.token == .sign ":" then nextLine
  modify ({ · with accessors := [] })
  optional (takes (.sign ":")) <| placed do
    return (.present · (← if ← atLine then block (accessorLine deeper) else separated namedAccessor))

/-- [1.4.1.2e] Whether the `:` that is next opens the accessors of a variable of a class, and no type. -/
def opensAccessors : Read Bool := do
  match ← next, ← ahead 0, ← ahead 1 with
  | .sign ":", .word "get", .sign "=" | .sign ":", .word "set", .sign "=" | .sign ":", .newline, _ => return true
  | _, _, _ => return false

/-! ## Parts of declarations -/

/-- What stands before a declaration: the number of its first word, its annotations and their names. -/
structure Front where
  first : UInt32
  notes : Option Annotations
  names : List String

/-- [1.4.1] `field_list` -/
def fields (deeper : Deeper) (empty : Bool) : Read (Group Field) := placed do
  let (items, _) ← listed "(" ")" empty fun _ => placed do
    let name ← identifier
    need ":"
    return ({ loc := ·, name, type := ← deeper.type })
  return ({ loc := ·, items })

/-- [1.4.1] `signal_decl` behind its first word. -/
def signalParts (deeper : Deeper) : Read (Option Ident × Option (Group Field)) := do
  let name ← declared
  return (name, ← optional (isNext (.sign "(")) (fields deeper true))

/-- [1.4.1] `func_decl` up to its body. -/
structure Header where
  async : Bool
  name : Option Ident
  typeParams : Option TypeParams
  params : Params
  ret : Option TypeExpr

/-- [1.4.1] `body`: whether the function has one. -/
def header (deeper : Deeper) (body : Bool) : Read Header := do
  let async ← takes (.word "async")
  need "func"
  let name ← declared
  let typeParams ← typeParams deeper
  -- [1.4.1.2b]
  if (← get).here.token == .sign "(" then nextLine
  let (params, ret) ← signature deeper body
  return { async, name, typeParams, params, ret }

/-- [1.4.1.2f] The body of a function, which has more in it than regions of ignored warnings. -/
def body (deeper : Deeper) : Read Block := do
  need ":"
  let body ← suite deeper
  if let .present _ stmts := body then
    if stmts.all (· matches .annotation _) then refuse "1.4.1.2f" "the function has no body"
  return body

/-- [1.4.1] `enum_decl` behind its first word. -/
def enumParts (deeper : Deeper) : Read (Option Ident × Option TypeParams × Part (List EnumValue)) := do
  let name ← optional (return (← next).identifier?.isSome) declared
  let typeParams ← if name.isSome then typeParams deeper else pure none
  -- [1.4.1.2b]
  if (← get).here.token == .sign "{" then nextLine
  let values ← placed do return (.present · (← listed "{" "}" true (case name.isSome)).1)
  return (name, typeParams, values)
where
  /-- [1.4.1] `enum_case`. Those of an enum without a name are used by themselves ([1.3.1c1]). -/
  case (named : Bool) (before : List EnumValue) : Read EnumValue := placed do
    let name ← if named then identifier else declared
    -- §2.1.4: the last explicit case, if any, fixes the form of the remaining ones.
    let previous := fun (xs : List EnumValue) => xs.find? fun e => !(e.case matches .plain)
    let case ← if ← isNext (.sign "(") then do
        if !named then refuse "2.1.4" "an enum with fields must have a name"
        if (previous before).any (·.case matches .number _) then refuse "2.1.4" "a numbered enum cannot have fields"
        pure (EnumCase.payload (← fields deeper false))
      else if ← isNext (.sign "=") then do
        if (previous before).any (·.case matches .payload _) then refuse "2.1.4" "an enum with fields cannot have numbers"
        take
        pure (EnumCase.number (← deeper.expr loosest))
      else pure EnumCase.plain
    return ({ loc := ·, name, case })

/-- [1.4.1] `base` -/
def base (deeper : Deeper) : Read Extends := placed do
  need "extends"
  match ← next with
  | .literal (.string path) =>
    let file : Read Loc := placed do take; return id
    if (← ahead 0) != .sign "." then return ({ loc := ·, base := .script (← file) path })
    let base ← placed do
      let file ← file
      let members ← many do
        if ← takes (.sign ".") then return some (← typeSegment deeper Token.memberName?) else return none
      return (Base.within · file path members)
    return ({ loc := ·, base })
  | _ => return ({ loc := ·, base := .path (← typePath deeper) })

/-- [1.4.1] `interfaces` -/
def interfaces (deeper : Deeper) : Read (Group TypeExpr) := placed do
  need "implements"
  let items ← separated deeper.type
  return ({ loc := ·, items })

/-! ## The lines of a class, a struct and an interface -/

/-- What stands in the block of one of the three, or in a file. -/
structure Lines (α : Type) where
  annotation : Annotation → α
  /-- An interface has no text of its own ([1.4.1.2d]). -/
  text : Option (Loc → α)
  /-- Only a class has export groups. -/
  groups : Bool
  pass : Loc → α
  declaration : Front → Read α

def note : Read Unit :=
  modify fun left => { left with had := .member :: left.had }

/-- [1.4.1] An item with what stands before it, and whether a `;` can follow. -/
def item {α : Type} (deeper : Deeper) (of : Lines α) : Read (List α × Bool) := do
  let first := (← get).index
  let alone (name : String) := regions.contains name || of.groups && exportGroups.contains name
  -- [1.4.1.1d] The annotations of what follows them.
  let notes ← many do
    if !(← isNext (.sign "@")) then return none
    if let .word name ← ahead 0 then if alone name then return none
    let note ← annotation deeper
    nextLine
    return some note
  let place ← since first
  match ← next, ← ahead 0, of.text with
  | .sign "@", .word name, _ =>
    -- [1.4.1.1e] The annotations before it are about the next declaration.
    let (_, item) ← annotation deeper
    if !(← atLine) then refuse "1.4.1.1e" "a line break has to follow"
    if !regions.contains name then note
    modify fun left => { left with owed := left.owed ++ notes.map (·.1) }
    return (notes.map (of.annotation ·.2) ++ [of.annotation item], false)
  | .literal (.string _), _, some text =>
    if !notes.isEmpty then refuse "1.4.1.2a" "a text has no annotations"
    let item ← placed do take; return text
    if !(← atLine) then refuse "1.4.1.2a" "a line break has to follow"
    return ([item], false)
  | .word "pass", _, _ =>
    if !notes.isEmpty then refuse "1.4.1.2a" "`pass` has no annotations"
    note
    return ([← placed do take; return of.pass], true)
  | _, _, _ =>
    let group := if notes.isEmpty then none else some ⟨place, notes.map (·.2)⟩
    let names := (← get).owed ++ notes.map (·.1)
    modify ({ · with owed := [] })
    return ([← of.declaration ⟨first, group, names⟩], true)

/-- [1.1.4] The items in a line, with `;` between them. The parts of a head can stand in one without
([1.4.1.1a]). `one`: there is a single one, in the line of its class ([1.2.3c]). -/
def items {α : Type} (deeper : Deeper) (of : Lines α) (one : Bool) : Read (List α) := do
  if one then
    let begins ← if ← isNext (.word "pub") then ahead 0 else next
    if [.sign "@", .word "static", .word "extends", .word "implements"].contains begins then
      refuse "1.2.3c" "this cannot stand in the line of the class"
    let (items, _) ← item deeper of
    if (← semicolon) && !(← atLine) then refuse "1.2.3c" "the class has one member in its line"
    return items
  let (found, _) ← repeated ([], true) fun (found, more) => do
    if !more then return none
    let (items, separable) ← item deeper of
    let more ← if (← isNext (.word "extends")) || (← isNext (.word "implements")) then pure true
      else if separable then
        if ← semicolon then pure !(← atLine) else pure false
      else pure false
    return some (items.reverse ++ found, more)
  return found.reverse

/-! ## Structs and interfaces -/

/-- [1.4.1], [1.4.1.2c] `struct_member` -/
def structMember (deeper : Deeper) (front : Front) : Read StructMember := do
  let static ← takes (.word "static")
  if !static && (← takes (.word "var")) then
    let name ← declared
    let (type, inferred, value) ← varParts deeper
    return .field (← since front.first) front.notes (some name) type inferred value
  let of ← header deeper true
  let body ← body deeper
  return .method (← since front.first) front.notes static of.async of.name of.typeParams of.params of.ret body

/-- [1.4.1], [1.4.1.2d] `interface_member` -/
def interfaceMember (deeper : Deeper) (front : Front) : Read InterfaceMember := do
  if ← takes (.word "var") then
    let name ← declared
    need ":"
    let type ← deeper.type
    return .property (← since front.first) front.notes (some name) type
  if ← takes (.word "signal") then
    let (name, fields) ← signalParts deeper
    return .signal (← since front.first) front.notes name fields
  let of ← header deeper false
  return .method (← since front.first) front.notes of.async of.name of.typeParams of.params of.ret

/-! ## Classes -/

/-- [1.4.1.1a] A part of the head of a class: it stands once, before the members, and without
annotations; in a file, `implements` is the last one. -/
def headPart (file : Bool) (front : Front) (part : Had) : Read Unit := do
  let had := (← get).had
  if !front.names.isEmpty then refuse "1.4.1.1d" "it stands behind the annotation of a member"
  if had.contains part || had.contains .member || (file && had.contains .implements) then
    refuse "1.4.1.1a" "this part of the head cannot stand here"
  modify fun left => { left with had := part :: left.had }

/-- [1.4.1] `member` without texts, annotations and `pass`, and the parts of a head. -/
def classMember (deeper : Deeper) (file : Bool) (front : Front) : Read Item := do
  match file, ← next with
  | true, .word "class_name" =>
    headPart file front .className
    take
    let name ← declared
    let typeParams ← typeParams deeper
    return .className (← since front.first) (some name) typeParams
  | _, .word "extends" =>
    headPart file front .extends_
    return .extends_ (← base deeper)
  | _, .word "implements" =>
    headPart file front .implements
    return .implements (← interfaces deeper)
  | _, _ =>
    note
    let pub ← takes (.word "pub")
    match ← next, ← ahead 0 with
    | .word "const", _ =>
      take
      let name ← declared
      let (type, inferred, value) ← constParts deeper
      return .const (← since front.first) front.notes pub (some name) type inferred value
    | .word "signal", _ =>
      take
      let (name, fields) ← signalParts deeper
      return .signal (← since front.first) front.notes pub name fields
    | .word "enum", _ =>
      take
      let (name, typeParams, values) ← enumParts deeper
      return .enum (← since front.first) front.notes pub name typeParams values
    | .word "class", _ =>
      take
      let name ← declared
      let typeParams ← typeParams deeper
      let base ← optional (isNext (.word "extends")) (base deeper)
      let interfaces ← optional (isNext (.word "implements")) (interfaces deeper)
      need ":"
      let outer := (← get).had
      modify ({ · with had := (if base.isSome then [.extends_] else []) ++ (if interfaces.isSome then [.implements] else []) })
      let body ← placed do return (.block · (← blockOrOne deeper.members))
      modify ({ · with had := outer })
      return .class_ (← since front.first) front.notes pub (some name) typeParams base interfaces body
    | .word "struct", .word _ =>
      take
      let name ← declared
      let typeParams ← typeParams deeper
      need ":"
      let lines : Lines StructMember := ⟨.annotation, some .comment, false, .pass, structMember deeper⟩
      let body ← placed do return (.present · (← blockOrOne (items deeper lines)))
      return .struct (← since front.first) front.notes pub (some name) typeParams body
    | .word "interface", .word _ =>
      take
      let name ← declared
      let typeParams ← typeParams deeper
      let bases ← optional (takes (.word "extends")) <| placed do
        let items ← separated deeper.type
        return ({ loc := ·, items })
      need ":"
      let lines : Lines InterfaceMember := ⟨.annotation, none, false, .pass, interfaceMember deeper⟩
      let body ← placed do return (.present · (← blockOrOne (items deeper lines)))
      return .interface (← since front.first) front.notes pub (some name) typeParams bases body
    | _, _ =>
      let static ← takes (.word "static")
      if ← takes (.word "var") then
        let name ← declared
        let (type, inferred, value) ← if ← opensAccessors then pure (none, false, none) else varParts deeper
        let accessors ← accessors deeper
        return .var (← since front.first) front.notes pub static (some name) type inferred value accessors
      -- [1.4.1.2f] Of the functions of a class only an abstract one has no body.
      let abstract := !static && front.names.contains "abstract"
      let of ← header deeper !abstract
      let body ← if abstract then pure none else some <$> body deeper
      return .func (← since front.first) front.notes pub static of.async of.name of.typeParams of.params of.ret body

/-- [1.4.1], [1.4.1.2a] The items in a line of a class or a file. -/
def members (deeper : Deeper) (file one : Bool) : Read (List Item) :=
  items deeper ⟨.annotation, some .comment, true, .pass, classMember deeper file⟩ one

end Grammar
