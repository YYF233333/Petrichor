module

public import Front.Check.Program.Project.Number
public import Front.Input
public import Grammar.File

public section

/-
The declarations of a file, from its tree: what `Front.Decl` says of each, its head, and the code of
its bodies.

The trees of a head count from the declaration, those of a body from the root of the body
(`Raw.alone`). `Made.node` and the number beside each body say where that is in the file.
-/

namespace Front.Check.Program
open Types Syntax SyntaxKinds

/-! ## Which there are -/

structure Found where
  id    : DeclId
  /-- The declaration around it, and what node that is. -/
  owner : Option (DeclId × NodeKind)
  /-- It has the numbers of the file. -/
  node  : Raw

def declares (kind : NodeKind) : Bool :=
  kind matches .classDecl | .varDecl | .constDecl | .funcDecl | .signalDecl | .enumDecl | .enumValue | .field
    | .structDecl | .interfaceDecl

/-- Its parts can have declarations among them. -/
def surrounds (kind : NodeKind) : Bool :=
  kind matches .classDecl | .enumDecl | .enumValue | .structDecl | .interfaceDecl

mutual

/-- The declarations of a node in `owner`, each before those in it, numbered from `next` on, and the next number. -/
def found (owner : DeclId × NodeKind) : Raw → UInt32 → List Found × UInt32
  | .slots kind form loc attrs data a b c d e, next =>
    if !declares kind then ([], next) else
    let id : DeclId := ⟨owner.1.file, next⟩
    let one : Found := { id, owner := some owner, node := .slots kind form loc attrs data a b c d e }
    if !surrounds kind then ([one], next + 1) else
    let (as, next) := foundSlot (id, kind) a (next + 1)
    let (bs, next) := foundSlot (id, kind) b next
    let (cs, next) := foundSlot (id, kind) c next
    let (ds, next) := foundSlot (id, kind) d next
    let (es, next) := foundSlot (id, kind) e next
    (one :: (as ++ bs ++ cs ++ ds ++ es), next)
  | .list kind _ _ _ _ items, next => if kind matches .block | .list then foundItems owner items next else ([], next)
  | .chain .., next => ([], next)

def foundSlot (owner : DeclId × NodeKind) : Option Raw → UInt32 → List Found × UInt32
  | none, next => ([], next)
  | some part, next => found owner part next

def foundItems (owner : DeclId × NodeKind) : List Raw → UInt32 → List Found × UInt32
  | [], next => ([], next)
  | item :: rest, next =>
    let (one, next) := found owner item next
    let (more, next) := foundItems owner rest next
    (one ++ more, next)

end

/-- `file` is the number of the file. -/
def foundIn (file : UInt32) (root : Raw) : List Found :=
  { id := ⟨file, 0⟩, owner := none, node := root } :: (foundItems (⟨file, 0⟩, .file) root.items 1).1

/-! ## The parts of a declaration -/

/-- The lines of a file or in the body of a class. -/
def linesOf (r : Raw) : List Raw :=
  match r.kind with
  | .file => r.items
  | .classDecl => ((r.part Slot.Class.body).map (·.items)).getD []
  | _ => []

/-- A part of the head of a class: in its line, or in one of its own. -/
def clauseOf (r : Raw) (slot : Slot.Class) (kind : NodeKind) : Option Raw :=
  (if r.kind = .classDecl then r.part slot else none) <|> (linesOf r).find? (·.kind == kind)

def typeParamsOf (r : Raw) : List Raw :=
  let list := match r.kind with
    | .file => (clauseOf r .typeParams .classNameClause).bind (·.part Slot.ClassName.typeParams)
    | .classDecl => r.part Slot.Class.typeParams
    | .funcDecl => r.part Slot.Func.typeParams
    | .enumDecl => r.part Slot.Enum.typeParams
    | .structDecl => r.part Slot.Struct.typeParams
    | .interfaceDecl => r.part Slot.Interface.typeParams
    | _ => none
  (list.map (·.items)).getD []

def interfacesOf (r : Raw) : List Raw :=
  let list := match r.kind with
    | .file | .classDecl => clauseOf r .implements .implementsClause
    | .interfaceDecl => r.part Slot.Interface.extends_
    | _ => none
  (list.map (·.items)).getD []

def typeOf (r : Raw) : Option Raw :=
  match r.kind with
  | .varDecl | .constDecl => r.part Slot.Var.type
  | .field => r.part Slot.Field.type
  | .funcDecl => r.part Slot.Func.return_
  | _ => none

def paramsOf (r : Raw) : List Raw :=
  let list := match r.kind with
    | .funcDecl => r.part Slot.Func.params
    | .signalDecl => r.part Slot.Signal.params
    | _ => none
  (list.map (·.items)).getD []

def accessorsOf (r : Raw) : List Raw :=
  let list := if r.kind = .varDecl then r.part Slot.Var.accessors else none
  (list.map (·.items)).getD []

def initOf (r : Raw) : Option Raw :=
  match r.kind with
  | .varDecl | .constDecl => r.part Slot.Var.initializer
  | .enumValue => r.part Slot.EnumValue.value
  | _ => none

def nameOf (r : Raw) : Option NameId :=
  let says : Option Raw := if r.kind = .file then (linesOf r).find? (·.kind == .classNameClause) else some r
  says.bind fun r => match r.data with
    | .name (some n) => some n.name
    | _ => none

/-! ## What the annotations are about -/

/-- The part of a declaration, a statement or a branch that can be a block below it. Of an `if` it is that of the first
condition: the others begin lines of their own. -/
def blockOf (r : Raw) : Option Raw :=
  match r.kind with
  | .classDecl => r.part Slot.Class.body
  | .structDecl => r.part Slot.Struct.body
  | .interfaceDecl => r.part Slot.Interface.body
  | .funcDecl => r.part Slot.Func.body
  | .varDecl => r.part Slot.Var.accessors
  | .ifStmt => r.items.head?.bind (·.part Slot.Branch.body)
  | .ifBranch | .whileStmt => r.part Slot.Branch.body
  | .forStmt => r.part Slot.For.body
  | .matchStmt => r.part Slot.Match.branches
  | .matchBranch => r.part Slot.MatchBranch.body
  | _ => none

/-- The lines that stand in a node, and whether they are members. -/
def linesUnder (r : Raw) : List Raw × Bool :=
  let of (b : Option Raw) : List Raw := (b.map (·.items)).getD []
  match r.kind with
  | .file => (r.items, true)
  | .classDecl | .structDecl | .interfaceDecl => (of (blockOf r), true)
  | .lambda => (of (r.part Slot.Func.body), false)
  | .elseBranch => (of (r.part Slot.Else.body), false)
  | .getterDecl => (of (r.part Slot.Getter.body), false)
  | .setterDecl => (of (r.part Slot.Setter.body), false)
  -- The branches of these have the lines, and the accessors.
  | .ifStmt | .matchStmt | .varDecl => ([], false)
  | _ => (of (blockOf r), false)

/-- Each annotation in the tree of a file, with what it is about: the declaration or statement that it stands on, or the next one
behind it, over directives, groups and texts (§1.4.1 item 1, §1.4.2). `ofHead` tells those of the class of the file
(`Grammar.Source`). `nodes` are all of the file. -/
def aboutIn (ofHead : List UInt32) (nodes : Array Raw) : List (Raw × Raw) :=
  nodes.toList.flatMap fun r =>
    let (lines, members) := linesUnder r
    let behind := (lines.foldr (init := ([], none)) fun line (found, next) =>
      if line.kind != .annotation then (found, if !members || declares line.kind then some line else next)
      else if r.kind == .file && ofHead.contains line.loc.first then ((line, r) :: found, next)
      else (next.toList.map (line, ·) ++ found, next)).1
    let own := r.parts.flatMap fun p => if p.kind != .list then [] else (p.items.filter (·.kind == .annotation)).map (·, r)
    behind ++ own

/-- The annotations of each declaration, by its number and in the order of the file. `alone` has the names of those that say
nothing of one where they have a line of their own: a directive, a group, and `@warning_ignore`, which `Front.Check.Program.Notes`
looks for itself. -/
def annotationsBy (alone : List NameId) (about : List (Raw × Raw)) : Std.HashMap UInt32 (List Raw) :=
  about.foldr (init := {}) fun (note, of) all =>
    let isLine := of.kind == .file || note.loc.first < of.loc.first
    if isLine && (nameOf note).any alone.contains then all else all.insert of.loc.id (note :: all.getD of.loc.id [])

/-! ## What is said of it -/

section
-- The annotations of the declaration with this number (`annotationsBy`).
variable (notes : UInt32 → List Raw)

def kindOf (f : Found) : DeclKind :=
  match f.node.kind with
  | .varDecl => if f.owner.any (·.2 == .structDecl) then .field else .var
  | .constDecl => .const
  | .funcDecl => .func
  | .signalDecl => .signal
  | .enumDecl => .enum_
  | .enumValue => .case
  | .field => .field
  | .structDecl => .struct_
  | .interfaceDecl => .iface
  | _ => .cls

/-- A parameter, or what a signal gives. -/
def paramOf (r : Raw) : ParamDecl :=
  if r.kind = .field then { name := nameOf r, typed := true, default := false, elided := false, rest := false }
  else
    { name := nameOf r, typed := (r.part Slot.Param.type).isSome, default := (r.part Slot.Param.default).isSome
      elided := r.has .elided, rest := r.has .rest }

def accessorOf (r : Raw) (setter : Bool) : Option Front.Accessor :=
  (accessorsOf r).findSome? fun a =>
    if a.kind = (if setter then .setterDecl else .getterDecl) then some .inline
    else if a.kind = .namedAccessor && a.has .setter == setter then (nameOf a).map .named
    else none

def declOf (f : Found) : Decl :=
  let r := f.node
  { kind := kindOf f
    parent := f.owner.map (·.1)
    name := nameOf r
    pub := r.has .pub
    static := r.has .static
    async := r.has .async
    typed := (typeOf r).isSome
    init := (initOf r).isSome
    body := r.kind = .funcDecl && (r.part Slot.Func.body).isSome
    payload := r.kind = .enumDecl &&
      ((r.part Slot.Enum.values).map (·.items)).any (·.any fun c => (c.part Slot.EnumValue.payload).isSome)
    typeParams := (typeParamsOf r).filterMap nameOf
    params := (paramsOf r).map paramOf
    getter := accessorOf r false
    setter := accessorOf r true
    annotations := (notes r.loc.id).filterMap nameOf }

/-- The code of each body, in the order of `Decl.roles`. -/
def codesOf (r : Raw) : List (Role × Raw) :=
  (notes r.loc.id).zipIdx.map (fun (a, i) => (.annotation i, a)) ++
  (initOf r).toList.map (.init, ·) ++
  (if r.kind = .funcDecl then (paramsOf r).zipIdx.filterMap fun (p, i) => (p.part Slot.Param.default).map (.default i, ·)
    else []) ++
  ((accessorsOf r).find? (·.kind == .getterDecl)).toList.filterMap (fun a => (a.part Slot.Getter.body).map (.getter, ·)) ++
  ((accessorsOf r).find? (·.kind == .setterDecl)).toList.map (.setter, ·) ++
  if r.kind = .funcDecl then (r.part Slot.Func.body).toList.map (.func, ·) else []

/-! ## Its trees -/

/-- The code of a body, with the numbers that `r` has. -/
def treeFrom (r : Raw) : (role : Role) → Option role.Tree
  | .func | .getter => Stmt.partOfRaw? r
  | .setter => match Syntax.Accessor.ofRaw? r with
    | some (.setter _ params body) => some (params, body)
    | _ => none
  | .init | .default _ => Expr.ofRaw? r
  | .annotation _ => Annotation.ofRaw? r

/-- The same, counted from its root. -/
def treeOf (r : Raw) (role : Role) : Option role.Tree := treeFrom r.alone role

/-- The head of the declaration whose tree is `r`, which counts from its root. -/
def headOf (r : Raw) : Option Head := do
  let untyped := r.kind = .constDecl && (typeOf r).isNone
  return {
    typeParams := ← (typeParamsOf r).mapM Syntax.TypeParam.ofRaw?
    extends_ := ← match r.kind with
      | .file | .classDecl => (clauseOf r .extends_ .extendsClause).mapM Extends.ofRaw?
      | _ => some none
    interfaces := ← (interfacesOf r).mapM TypeExpr.ofRaw?
    type := ← (typeOf r).mapM TypeExpr.ofRaw?
    params := ← if r.kind = .funcDecl then (paramsOf r).mapM fun p => (Syntax.Param.ofRaw? p).map .of else some []
    fields := ← if r.kind = .signalDecl then (paramsOf r).mapM Syntax.Field.ofRaw? else some []
    accessors := ← ((accessorsOf r).filter (·.kind == .namedAccessor)).mapM Syntax.Accessor.ofRaw?
    init := ← if untyped then (initOf r).mapM fun e => Expr.ofRaw? e.alone else some none }

/-- The code of a body. -/
structure Coded where
  role : Role
  tree : role.Tree
  /-- The number of its root in the file. -/
  node : UInt32

structure Made where
  id     : DeclId
  decl   : Decl
  head   : Head
  /-- Its number in the file. -/
  node   : UInt32
  bodies : List Coded
  /-- The types in `@parent(T)` and `@owner(T)`, by the name of the annotation, as parts of the head. -/
  related : List (NameId × TypeExpr)

/-- None if a tree has no form of `Front.Syntax`, which is a mistake of the compiler. -/
def madeOf (f : Found) : Option Made := do
  let decl := declOf notes f
  -- Only the class of a file can have them (§2.5), whose numbers are those of the file.
  let related := if f.owner.isSome then [] else (notes f.node.loc.id).zipIdx.filterMap fun (a, i) => do
    let .slots .typeOperand _ _ _ _ (some t) .. ← a.items.head? | none
    let n ← nameOf a
    guard (decl.annotations.idxOf? n == some i)
    return (n, t)
  return {
    id := f.id
    decl
    head := ← headOf f.node.alone
    node := f.node.loc.id
    bodies := ← (codesOf notes f.node).mapM fun (role, r) => (treeOf r role).map ({ role, tree := ·, node := r.loc.id })
    related := ← related.mapM fun (n, t) => (TypeExpr.ofRaw? t).map (n, ·) }

end

def Made.body? (m : Made) (role : Role) : Option role.Tree :=
  m.bodies.findSome? fun c => if h : c.role = role then some (h ▸ c.tree) else none

def Made.init? (m : Made) : Option Expr := m.body? .init

end Front.Check.Program
