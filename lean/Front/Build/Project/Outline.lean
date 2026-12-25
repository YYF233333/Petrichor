import Front.Build.Project.Number
import Front.Input
import Grammar.File

/-
The declarations of a file, from its tree: what `Front.Decl` says of each, its head, and the code of
its bodies.

The trees of a head count from the declaration, those of a body from the root of the body
(`Raw.alone`). `Made.node` and the number beside each body say where that is in the file.
-/

namespace Front.Build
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

/-- The annotations that are about the declaration. `alone` has the names of those that are about none, where they
stand among the lines of a class. -/
def annotationsOf (alone : List NameId) (r : Raw) : List Raw :=
  let list := match r.kind with
    | .classDecl => r.part Slot.Class.annotations
    | .varDecl | .constDecl => r.part Slot.Var.annotations
    | .funcDecl => r.part Slot.Func.annotations
    | .signalDecl => r.part Slot.Signal.annotations
    | .enumDecl => r.part Slot.Enum.annotations
    | .structDecl => r.part Slot.Struct.annotations
    | .interfaceDecl => r.part Slot.Interface.annotations
    | _ => none
  (list.map (·.items)).getD [] ++
    (linesOf r).filter fun line => line.kind == .annotation && !(nameOf line).any alone.contains

/-! ## What is said of it -/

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

def declOf (alone : List NameId) (f : Found) : Decl :=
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
    annotations := (annotationsOf alone r).filterMap nameOf }

/-- The code of each body, in the order of `Decl.roles`. -/
def codesOf (alone : List NameId) (r : Raw) : List (Role × Raw) :=
  (annotationsOf alone r).zipIdx.map (fun (a, i) => (.annotation i, a)) ++
  (initOf r).toList.map (.init, ·) ++
  (if r.kind = .funcDecl then (paramsOf r).zipIdx.filterMap fun (p, i) => (p.part Slot.Param.default).map (.default i, ·)
    else []) ++
  ((accessorsOf r).find? (·.kind == .getterDecl)).toList.filterMap (fun a => (a.part Slot.Getter.body).map (.getter, ·)) ++
  ((accessorsOf r).find? (·.kind == .setterDecl)).toList.map (.setter, ·) ++
  if r.kind = .funcDecl then (r.part Slot.Func.body).toList.map (.func, ·) else []

/-! ## Its trees -/

/-- The code of a body, counted from its root. -/
def treeOf (r : Raw) : (role : Role) → Option role.Tree
  | .func | .getter => Stmt.partOfRaw? r.alone
  | .setter => match Syntax.Accessor.ofRaw? r.alone with
    | some (.setter _ params body) => some (params, body)
    | _ => none
  | .init | .default _ => Expr.ofRaw? r.alone
  | .annotation _ => Annotation.ofRaw? r.alone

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
def madeOf (alone : List NameId) (f : Found) : Option Made := do
  let own := f.node.alone
  let related := (annotationsOf alone own).filterMap fun a => do
    let .slots .typeOperand _ _ _ _ (some t) .. ← a.items.head? | none
    return (← nameOf a, t)
  return {
    id := f.id
    decl := declOf alone f
    head := ← headOf own
    node := f.node.loc.id
    bodies := ← (codesOf alone f.node).mapM fun (role, r) => (treeOf r role).map ({ role, tree := ·, node := r.loc.id })
    related := ← related.mapM fun (n, t) => (TypeExpr.ofRaw? t).map (n, ·) }

def Made.body? (m : Made) (role : Role) : Option role.Tree :=
  m.bodies.findSome? fun c => if h : c.role = role then some (h ▸ c.tree) else none

def Made.init? (m : Made) : Option Expr := m.body? .init

end Front.Build
