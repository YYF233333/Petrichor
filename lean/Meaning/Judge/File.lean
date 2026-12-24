/-
The files of a program as the rules that are functions fill them in: first which classes and structs there are, then their bases, then what
they declare with its types, and at last the bodies and first values, which see all of that.

Without a reading only the functions of the class of a file are filled in, and everything else that stands in it is `unsettled`.
-/
import Meaning.Judge.Body

namespace Meaning
open Types (Ty NameId DeclId ClassRef)

/-- §2.1.1.1 A file as it is handed in: its path below `res://`, its tree, and what the reading says of it, if there is one. -/
structure Input where
  path : String
  root : Syntax.Root
  text : NameId → String
  said : Option Said := none

/-- §2.1.1.1 -/
def Input.source (i : Input) : Source := ⟨i.root, i.text⟩

/-- §2.1.1.4 A class of a source before anything in it is looked at. `way`: the names from the class of the file to it. -/
structure Shell where
  file : Nat
  id : DeclId
  outer : Option DeclId := none
  loc : UInt32
  name : Option NameId
  pub : Bool := false
  annotations : Option Syntax.Annotations := none
  key : String
  way : List String := []
  base : Option Syntax.Extends := none
  items : List Syntax.Item

/-- §2.1.2.1 -/
structure StructShell where
  file : Nat
  id : DeclId
  outer : DeclId
  loc : UInt32
  name : NameId
  pub : Bool
  annotations : Option Syntax.Annotations
  key : String
  way : List String
  members : List Syntax.StructMember

/-- §1.4.1.2a Why a part of a file has no tree. -/
inductive Why where
  /-- The language refuses the source. -/
  | refused
  /-- By the reading that is given, no tree is right here. Another reading can have one, so this says nothing of the source. -/
  | misread
  | unsettled
  deriving Repr, DecidableEq

/-- §1.4.1.2a What the functions say of the parts of a file that have no tree. -/
structure Lack where
  file : Nat
  why : Why
  /-- The clause or the form. -/
  what : String
  node : UInt32
  deriving Repr, BEq

namespace Judge

/-- §1.4.1 -/
def lack {α : Type} (f : Fill) (file : Nat) : J α → List Lack
  | .is _ => []
  | .refused r n => [⟨file, if f.said.isNone then .refused else .misread, r, n⟩]
  | .unsettled w n => [⟨file, .unsettled, w, n⟩]

/-- §1.4.1 The items of the head of a class beside those that it declares. -/
def isHead : Syntax.Item → Bool
  | .className .. | .extends_ _ | .comment _ | .pass _ => true
  | _ => false

/-- §2.1.1.3 The `extends` that stands in the body. -/
def baseIn (items : List Syntax.Item) : Option Syntax.Extends := items.findSome? fun | .extends_ e => some e | _ => none

/-- §2.3.3c The types that the items of a class declare, also those that no tree has. A constant can stand for one. -/
def typeNames (text : NameId → String) (items : List Syntax.Item) : List String :=
  items.filterMap fun
    | .class_ _ _ _ x .. | .const _ _ _ x .. | .enum _ _ _ x .. | .struct _ _ _ x .. | .interface _ _ _ x .. => x.map (text ·.name)
    | _ => none

mutual

/-- §2.1.1.4 The classes and structs in the items of the class `c`, which take the numbers after `next`. -/
def shells (f : Fill) (c : Shell) (next : UInt32) : List Syntax.Item → List Shell × List StructShell × UInt32
  | [] => ([], [], next)
  | i :: is =>
    let (cs, ss, next) := shell f c next i
    let (ds, ts, next) := shells f c next is
    (cs ++ ds, ss ++ ts, next)

/-- §2.1.1.4 -/
def shell (f : Fill) (c : Shell) (next : UInt32) : Syntax.Item → List Shell × List StructShell × UInt32
  | .class_ loc annotations pub (some x) none base none (.block _ items) =>
    let name := f.text x.name
    let d : Shell := { file := c.file, id := ⟨c.id.file, next⟩, outer := some c.id, loc := loc.id, name := some (f.id name), pub, annotations
                       key := s!"{c.key}.{name}", way := c.way ++ [name], base := base.or (baseIn items), items }
    let (cs, ss, next) := shells f d (next + 1) items
    (d :: cs, ss, next)
  | .struct loc annotations pub (some x) none (.present _ members) =>
    let name := f.text x.name
    ([], [{ file := c.file, id := ⟨c.id.file, next⟩, outer := c.id, loc := loc.id, name := f.id name, pub, annotations
            key := s!"{c.key}.{name}", way := c.way ++ [name], members }], next + 1)
  | _ => ([], [], next)

end

/-- §2.1.1.1 The class of a file. -/
def fileShell (file : Nat) (f : Fill) (path : String) (items : List Syntax.Item) : Shell :=
  let name := items.findSome? fun | .className _ (some x) _ => some (f.text x.name) | _ => none
  { file, id := ⟨.ofNat file, 0⟩, loc := 0, name := name.map f.id, base := baseIn items, items
    key := s!"script.{name.getD path}" }   -- §2.1.1.4: without `class_name` the path names it.

/-- §2.1.1.4 -/
def _root_.Meaning.Shell.class_ (s : Shell) (base : ClassRef) : Class where
  loc := .node s.loc
  name := s.name
  pub := s.pub
  id := s.id
  key := s.key
  outer := s.outer
  base

/-- §2.1.2.1 -/
def _root_.Meaning.StructShell.struct_ (s : StructShell) : Struct where
  head := { loc := .node s.loc, name := s.name, pub := s.pub }
  id := s.id
  key := s.key
  outer := s.outer
  fields := []

/-! ## Headers -/

/-- §2.5g §2.5h §2.5i Annotations without arguments. -/
def annotations (f : Fill) : Option Syntax.Annotations → J (List Name)
  | none => .is []
  | some ⟨_, items⟩ => J.all (items.map fun
    | .mk loc (some x) false [] =>
      if annotationNames.contains (f.text x.name) then .is ⟨.node loc.id, f.name x.name⟩ else .unsettled s!"the annotation {f.text x.name}" loc.id
    | .mk loc .. => .unsettled "an annotation with arguments" loc.id)

/-- §3.2.2a §3.2.2c The type that the reading gives a name that is declared. -/
def _root_.Meaning.Fill.typeOf (f : Fill) (x : Syntax.Ident) : Option Ty := f.said.bind fun s => Said.at_ s.types x.token (x.token + 1)

/-- §3.2.2c A parameter whose type is written, or left out where a method above says it. -/
def param (f : Fill) (c : Ctx) : Syntax.Param → J Param
  | .mk loc false (some x) type false false none =>
    match type, f.typeOf x with
    | some t, _ => (typed f c t).map fun (w, ty) => ⟨.node loc.id, f.name x.name, some w, ty⟩
    | none, some ty => .is ⟨.node loc.id, f.name x.name, none, ty⟩
    | none, none => if f.open_ || f.said.isSome then .unsettled s!"the type of {f.text x.name}" loc.id else .refused §"3.2.2c" loc.id
  | .mk loc .. => .unsettled "a parameter that can be left out" loc.id

/-- §3.2.2d The result: written, said by the reading, or `void`, which no method above could change without a base. -/
def result (f : Fill) (c : Ctx) (x : Syntax.Ident) (id : UInt32) : Option Syntax.TypeExpr → J (Option Written × Ty)
  | some t => (typed f c t).map fun (w, ty) => (some w, ty)
  | none => match f.said with
    | some s => .is (none, (Said.at_ s.gives x.token (x.token + 1)).getD .void)   -- §3.2.2d. A reading leaves out `void` (tests/readings/README.md).
    | none => if f.open_ then .unsettled s!"the result of {f.text x.name}" id else .is (none, .void)

/-- §4.1.1.1b A function without its body. -/
def header (f : Fill) (c : Ctx) (way : List String) : Syntax.Item → Option (J Func)
  | .func loc notes pub static async (some x) none (.present _ params) ret (some (.present block _)) =>
    if async then some (.unsettled "`async`" loc.id) else
    if c.engineCalls (f.text x.name) then some (.unsettled s!"the engine calls {f.text x.name}" loc.id) else   -- §3.2.2c: it can say the types that are left out.
    some (((annotations f notes).both ((J.all (params.map (param f c))).both (result f c x loc.id ret))).map fun (annotations, params, type, ret) =>
      { head := { loc := .node loc.id, name := f.name x.name, pub, annotations }
        piece := ".".intercalate (way ++ [f.text x.name]), static, params, type, ret, root := block.id, body := [] })
  | .func loc .. => some (.unsettled "type parameters or an abstract method" loc.id)
  | _ => none

/-- §2.5g §2.5h -/
def startOf (c : Ctx) (names : List Name) : When :=
  if names.any (c.P.text ·.id == "late") then .late else if names.any (c.P.text ·.id == "onready") then .ready else .first

/-- §2.2.3 §3.2.2a A variable, constant or field without its first value. -/
def storage (f : Fill) (c : Ctx) (way : List String) (loc : Syntax.Loc) (notes : Option Syntax.Annotations) (pub : Bool) (x : Syntax.Ident)
    (type : Option Syntax.TypeExpr) : J Var :=
  let name := f.text x.name
  let type : J (Option Written × Ty) := match type, f.typeOf x with
    | some t, _ => (typed f c t).map fun (w, ty) => (some w, ty)
    | none, some ty => .is (none, ty)
    | none, none => .unsettled s!"the type of {name}" loc.id
  ((annotations f notes).both type).map fun (annotations, type, ty) =>
    { head := { loc := .node loc.id, name := f.id name, pub, annotations }, piece := ".".intercalate (way ++ [name]), type, ty
      start := startOf c annotations, init := none }

/-- §2.2.1 What a class declares by an item, without bodies and first values, and the source of those. -/
inductive Item' where
  | func (g : Func) (body : List Syntax.Stmt)
  | var (v : Var) (init : Option Syntax.Expr)
  | static (v : Var) (init : Option Syntax.Expr)
  | const (v : Var) (init : Syntax.Expr)

/-- §2.2.1 `none`: the item declares nothing, or a class or struct, which stands by itself. -/
def declared (f : Fill) (c : Ctx) (way : List String) (item : Syntax.Item) : Option (J Item') :=
  match item with
  | .func (body := some (.present _ stmts)) .. => (header f c way item).map (·.map (.func · stmts))
  | .func .. => (header f c way item).map (·.map (.func · []))
  | _ => if isHead item then none else match f.said, item with
    | some _, .class_ _ _ _ (some _) none _ none (.block ..) | some _, .struct _ _ _ (some _) none (.present ..) => none
    | some _, .var loc notes pub static (some x) type _ init none =>
      some ((storage f c way loc notes pub x type).map fun v => if static then .static v init else .var v init)
    | some _, .const loc notes pub (some x) type _ init => some ((storage f c way loc notes pub x type).map (.const · init))
    | _, item => some (.unsettled "a member that is no function" (itemId item))
where
  /-- §1.4.1 -/
  itemId : Syntax.Item → UInt32
    | .className l .. | .extends_ ⟨l, _⟩ | .implements ⟨l, _⟩ | .annotation (.mk l ..) | .comment l | .class_ l .. | .var l .. | .const l .. | .func l ..
    | .signal l .. | .enum l .. | .struct l .. | .interface l .. | .pass l | .skipped l => l.id

/-! ## Bodies -/

/-- §4.1.1.1b §3.2.2f The body of a function. -/
def filledBody (f : Fill) (c : Ctx) (g : Func) (stmts : List Syntax.Stmt) : J Func :=
  let above := (c.overridden g) matches .member _ (.func _)
  let inner := { c with root := g.root, self := !g.static, ret := g.ret, func := some g.head.name, said := g.type.isSome || above
                        locals := g.params.map fun p => (p.name, p.ty, true) }
  (body f inner stmts).bind fun body =>
    if g.ret == .void || body.any fun | .ret .. => true | _ => false then .is { g with body } else .refused §"3.2.2f" (placed 0 g.head.loc)

/-- §2.2.3 §3.2.2a A first value of a variable, constant or field. -/
def filledInit (f : Fill) (c : Ctx) (self : Bool) (v : Var) : Option Syntax.Expr → J Var
  | none => .is v
  | some e =>
    let id := exprId e
    let inner := { c with root := id, self }
    ((if v.type.isSome then fit inner id v.ty (term f inner e) else first inner id none (term f inner e))).map fun e => { v with init := some (id, e) }

/-- §2.2.1 -/
def filledItem (f : Fill) (c : Ctx) : Item' → J Item'
  | .func g body => (filledBody f c g body).map (.func · [])
  | .var v e => (filledInit f c true v e).map (.var · none)
  | .static v e => (filledInit f c false v e).map (.static · none)
  | .const v e => (filledInit f c false v (some e)).map (.const · e)

/-- §2.2.1 -/
def withItems (k : Class) (items : List Item') : Class :=
  { k with funcs := items.filterMap fun | .func g _ => some g | _ => none, vars := items.filterMap fun | .var v _ => some v | _ => none
           statics := items.filterMap fun | .static v _ => some v | _ => none, consts := items.filterMap fun | .const v _ => some v | _ => none }

/-- §2.2.1 The class `k` with what its items declare, as far as they have an answer. -/
def withAnswers (k : Class) (items : List (J Item')) : Class := withItems k (items.filterMap (·.toOption))

/-! ## A program -/

/-- §2.1.1.1 Every spelling that a program needs. Its number is its place. -/
structure Names where
  all : List String

/-- §1.3.1a `more`: what the sources and readings speak of. -/
def Names.of (more : List String) : Names := ⟨(["Object", "RefCounted", "Resource", "PackedScene", "Node"] ++ engineClasses.map (·.1) ++ more).eraseDups⟩

/-- §1.3.1a A name that is not there gets a number that none has. -/
def Names.id (n : Names) (s : String) : NameId := .ofNat (n.all.idxOf s)

/-- §1.3.1a -/
def Names.table (n : Names) : List (NameId × String) := n.all.zipIdx.map fun (s, i) => (.ofNat i, s)

/-- §2.1.1.1 The classes and structs of the files, with nothing in them. -/
structure Shells where
  classes : List Shell
  structs : List StructShell

/-- §2.1.1.1 -/
def rootItems : Syntax.Root → List Syntax.Item
  | .file _ items => items
  | _ => []

/-- §2.1.1.1 -/
def fillOf (n : Names) (i : Input) : Fill :=
  let items := rootItems i.root
  { text := i.text, id := n.id, said := i.said, types := typeNames i.text items, open_ := i.said.isNone && (baseIn items).isSome }

/-- §2.1.1.1 Without a reading an inner class or a struct has none. -/
def shellsOf (n : Names) (file : Nat) (i : Input) : Shells :=
  let f := fillOf n i
  let c := fileShell file f i.path (rootItems i.root)
  if i.said.isNone then ⟨[c], []⟩ else
    let (cs, ss, _) := shells f c 1 c.items
    ⟨c :: cs, ss⟩

/-- §2.1.1.1 A program of these classes and structs. -/
def programOf (n : Names) (files : Nat) (classes : List (Nat × Class)) (structs : List (Nat × Struct)) : Program where
  names := n.table
  files := (List.range files).map fun i =>
    { classes := (classes.filter (·.1 == i)).map (·.2), structs := (structs.filter (·.1 == i)).map (·.2) }

/-- §2.1.1.1 The classes and structs alone: what the claims of a reading are looked up in. -/
def outline (n : Names) (shells : List Shells) : Program :=
  programOf n shells.length (shells.flatMap fun s => s.classes.map fun c => (c.file, c.class_ (.engine (n.id "RefCounted"))))
    (shells.flatMap fun s => s.structs.map fun s => (s.file, s.struct_))

/-- §2.1.1.3 A class with its base and annotations. Without a reading a base has no answer. -/
def based (f : Fill) (c : Ctx) (s : Shell) : J Class :=
  let base : J (Option Extends × ClassRef) := match s.base with
    | none => .is (none, c.cls.base)
    | some ⟨loc, .path p⟩ => if f.said.isNone then .unsettled "a base" loc.id else
      (typed f c (.path p 0)).bind fun (w, t) => match t with
        | .cls k [] => .is (some ⟨.node loc.id, w⟩, k)
        | _ => .refused §"2.1.1.3" loc.id
    | some ⟨loc, _⟩ => .unsettled "a base by its path" loc.id
  (base.both (annotations f s.annotations)).map fun ((extends_, base), annotations) => { c.cls with extends_, base, annotations }

/-- §2.1.1.1 What the functions make of a program: its trees, as far as there are any, and why something has none. -/
structure Filled where
  program : Program
  lacks : List Lack

/-- §2.1.1.1 The whole way from the sources to the trees. -/
def fill (n : Names) (inputs : List Input) : Filled :=
  let shells := inputs.zipIdx.map fun (i, file) => (fillOf n i, shellsOf n file i)
  let classes := shells.flatMap fun (f, s) => s.classes.map (f, ·)
  let structs := shells.flatMap fun (f, s) => s.structs.map (f, ·)
  let ctx (P : Program) (file : Nat) (cls : Class) : Option Ctx := P.hier.map fun H => { P, H, file, cls }
  -- Bases and annotations.
  let P₀ := outline n (shells.map (·.2))
  let bases : List (Fill × Shell × J Class × Class) := classes.map fun (f, s) =>
    let k := s.class_ (.engine (n.id "RefCounted"))
    let b := match ctx P₀ s.file k with
      | some c => based f c s
      | none => .unsettled "the classes of the engine" s.loc
    (f, s, b, b.or k)
  let P₁ := programOf n inputs.length (bases.map fun (_, s, _, k) => (s.file, k)) (structs.map fun (_, s) => (s.file, s.struct_))
  -- What each class and struct declares.
  let headers : List (Fill × Shell × Class × List (J Item')) := bases.map fun (f, s, _, k) =>
    (f, s, k, match ctx P₁ s.file k with
      | some c => s.items.filterMap (declared f c s.way)
      | none => [])
  let fieldsOf (P : Program) (whole : Bool) (f : Fill) (s : StructShell) : J Struct :=
    match (P.class? s.outer).bind (ctx P s.file) with
    | none => .unsettled "the class of a struct" s.loc
    | some c =>
      let fields := s.members.filterMap fun
        | .field loc notes (some x) type _ init => some ((storage f c s.way loc notes false x type).bind fun v =>
            if whole then filledInit f { c with inStruct := true } false v init else .is { v with init := init.map fun e => (exprId e, .mk (.here .void) .same .void) })
        | .comment _ | .pass _ => none
        | .field loc .. | .method loc .. | .annotation (.mk loc ..) | .skipped loc => some (.unsettled "a member of a struct that is no field" loc.id)
      ((J.all fields).both (annotations f s.annotations)).map fun (fields, annotations) =>
        { s.struct_ with fields, head := { s.struct_.head with annotations } }
  let P₂ := programOf n inputs.length (headers.map fun (_, s, k, items) => (s.file, withAnswers k items))
    (structs.map fun (f, s) => (s.file, (fieldsOf P₁ false f s).or s.struct_))
  -- Bodies and first values.
  let whole : List (Fill × Shell × Class × List (J Item')) := headers.map fun (f, s, k, items) =>
    (f, s, k, match ctx P₂ s.file (withAnswers k items) with
      | some c => items.map (·.bind (filledItem f c))
      | none => items)
  let wholeStructs := structs.map fun (f, s) => (f, s, fieldsOf P₂ true f s)
  { program := programOf n inputs.length (whole.map fun (_, s, k, items) => (s.file, withAnswers k items))
      (wholeStructs.map fun (_, s, j) => (s.file, j.or s.struct_))
    lacks := bases.flatMap (fun (f, s, b, _) => lack f s.file b) ++ whole.flatMap (fun (f, s, _, items) => items.flatMap (lack f s.file))
      ++ wholeStructs.flatMap fun (f, s, j) => lack f s.file j }

end Judge
end Meaning
