/-
What a form means where the reading says which declaration a name stands for.

The reading says no more than that and which types were left out. The rest of a node follows from the declaration, so it is worked out here
and compared with what else the reading says (`Meaning.Judge.Agree`). Without a reading nothing here is asked.
-/
import Meaning.Judge.Rules

namespace Meaning
open Types (Ty NameId DeclId ClassRef)

/-- §2.3.4 What a name stands for. A variable of the function is found without a claim. -/
inductive Meant where
  | local
  /-- §2.2.1 Of a class or a struct. -/
  | member (m : Member)
  | type (means : TypeName)
  /-- §3.5.2.2 §6.2.1b What a type of the engine or the language has. -/
  | engine (owner name : String)
  /-- §2.3.3a -/
  | function (name : String)
  /-- §3.5.2.2b -/
  | key
  deriving DecidableEq, Repr

/-- §2.3.4 What a reading says of the parts of a file, by the words that they are made of. -/
structure Said where
  /-- §1.4.2a The words that are parentheses, by their character. -/
  parens : Array Char := #[]
  means : List (UInt32 × UInt32 × Meant) := []
  /-- §3.2.2a The types of names that are declared. -/
  types : List (UInt32 × UInt32 × Ty) := []
  /-- §3.2.2d -/
  gives : List (UInt32 × UInt32 × Ty) := []

/-- §1.4.2a The words of a part without the parentheses around it: the first that is no `(`, and the last that is no `)`. -/
def bareWords (parens : Array Char) (first stop : UInt32) : UInt32 × UInt32 :=
  let span := stop.toNat - first.toNat
  let ahead := ((List.range span).takeWhile fun k => parens[first.toNat + k]? == some '(').length
  let behind := ((List.range span).takeWhile fun k => parens[stop.toNat - 1 - k]? == some ')').length
  (first + .ofNat ahead, stop - .ofNat behind)

/-- §2.3.4 -/
def Said.at_ {α : Type} (all : List (UInt32 × UInt32 × α)) (first stop : UInt32) : Option α :=
  (all.find? fun (a, b, _) => a == first && b == stop).map (·.2.2)

namespace Judge

/-- §2.3.5a2 §2.3.5d What stands before a member. -/
inductive On where
  | bare
  | path (path : Path)
  | value (e : Expr)

/-- §2.3.5a2 §2.3.5d -/
def On.owner : On → Owner
  | .bare => .bare
  | .path p => .named p
  | .value e => .through e

/-- §2.3.3b -/
def self (c : Ctx) : Ty := .cls (.script c.cls.id) []

/-- §2.2.1 §2.3.3b §2.3.5a2 §2.3.5d §2.1.2.1 A member that the reading names. One whose type is still open is not there yet. -/
def member (c : Ctx) (id : UInt32) (loc : At) (m : Member) (on : On) : J Before :=
  let object : Option Expr := match on with
    | .bare => some (.here (self c))
    | .path _ => none
    | .value e => some e
  match (c.P.class? m.of).bind (·.member? m.name), object with
  | some (.var v), some e => .is (.value (.read (.member loc e m) v.ty))
  | some (.static v), _ => .is (.value (.read (.static loc on.owner m) v.ty))
  | some (.const v), _ => .is (.value (.const loc on.owner m v.ty))
  | some (.func g), object => if g.static then .is (.func (.static loc on.owner m) g) else match object with
    | some e => .is (.func (.method loc e m) g)
    | none => .refused §"2.3.3b" id
  | some (.var _), none => .refused §"2.3.3b" id
  | none, _ => match ((c.P.struct? m.of).bind fun s => s.fields.find? (·.head.name == m.name)), on with
    | some f, .value e => .is (.value (.field loc e m.name f.ty))
    | some _, _ => .refused §"2.3.4" id
    | none, _ => .unsettled s!"the name {c.P.text m.name}" id

/-- §3.5.5.2 -/
def property (c : Ctx) (id : UInt32) (loc : At) (e : Expr) (x : NameId) : J Before :=
  match c.P.property? e.ty x with
  | some t => .is (.value (.read (.prop loc e x) t))
  | none => .refused §"3.5.5.2" id

/-- §2.3.3a §2.3.3b §2.3.5a2 A name that nothing stands before. -/
def bareName (c : Ctx) (id : UInt32) (x : NameId) (meant : Meant) : J Before :=
  let loc := at_ c id
  match meant with
  | .local => .refused §"2.3.3b" id
  | .member m => member c id loc m .bare
  | .type t => .is (.type [⟨loc, x⟩] t)
  | .engine _ _ => property c id loc (.here (self c)) x
  | .function f => if f == c.P.text x then .is (.preset ⟨loc, x⟩) else .refused §"2.3.3a" id
  | .key => .unsettled "an entry of nothing" id

/-- §2.3.3a §2.3.3b §2.3.5a2 What a bare name stands for that the reading says nothing of. `called`: it is called right away. A name leads to one
declaration or to none, so nothing is tried here. -/
def lookedUp (c : Ctx) (x : NameId) (called : Bool) : Option Meant :=
  let name := c.P.text x
  if called && isPreset name then some (.function name) else
  match c.bare x with
  | .member of _ => some (.member ⟨of, x⟩)
  | .engine => some (.engine "" name)
  | .left => none
  | .type | .none => ((c.P.typeNamed (c.P.scopes c.cls) x).map (.type ·.means)).orElse fun _ => if isPreset name then some (.function name) else none

/-- §2.3.4 §2.3.5a2 §2.3.5d §3.5.2.2b §3.5.5.2 The same for `.x`, by the type of what stands before it. -/
def lookedUpOn (c : Ctx) (x : NameId) (before : Before) : Option Meant :=
  let name := c.P.text x
  let on (d : DeclId) : Option Meant := match c.on d x with
    | .member of _ => some (.member ⟨of, x⟩)
    | _ => none
  match before with
  | .value e => match e.ty with
    | .cls (.script d) [] => (on d).orElse fun _ => (c.P.property? e.ty x).map fun _ => .engine "" name
    | .cls (.engine _) [] => (c.P.property? e.ty x).map fun _ => .engine "" name
    | .struct_ d [] => some (.member ⟨d, x⟩)
    | t => match elementOf t, entryOf t with
      | some _, _ => some (.engine "Array" name)
      | none, some _ => some (if engineHas "methods:Dictionary" name then .engine "Dictionary" name else .key)
      | none, none => none
  | .type _ t => match c.P.typeIn t x, t with
    | some t, _ => some (.type t.means)
    | none, .cls (.script d) => on d
    | none, _ => none
  | .super _ => match c.find (c.P.supers c.cls).tail x with
    | .member of _ => some (.member ⟨of, x⟩)
    | _ => none
  | _ => none

/-- §2.3.4 §2.3.5a2 §2.3.5d §3.5.2.2 §3.5.2.2b §3.5.5.2 `.x` behind `before`, where `meant` says what `x` is. -/
def memberLink (c : Ctx) (id : UInt32) (x : NameId) (before : Before) (meant : Option Meant) : J Before :=
  let loc := at_ c id
  match before, meant with
  | .type path (.cls k), none =>
    -- §5.1.2.2: `new` belongs to every class, and nothing else can have the name.
    if c.P.text x == "new" then .is (.new path ⟨loc, x⟩ k) else .unsettled s!"the name {c.P.text x}" id
  | _, none => .unsettled s!"the name {c.P.text x}" id
  | .value e, some (.member m) => member c id loc m (.value e)
  | .value e, some (.engine owner _) =>
    if (builtinNames.lookup owner).isSome then .is (.method e ⟨loc, x⟩) else property c id loc e x
  | .value e, some .key => match entryOf e.ty with
    | some (k, v) => match Types.conv c.H [] {} (.builtin .string) k with
      | some kind => .is (.value (.read (.key loc e x kind k) v))
      | none => .refused §"3.5.2.2b" id
    | none => .refused §"3.5.2.2b" id
  | .type path _, some (.member m) => member c id loc m (.path path)
  | .type path _, some (.type t) => .is (.type (path ++ [⟨loc, x⟩]) t)
  | .super at_, some (.member m) => match (c.P.class? m.of).bind (·.member? m.name) with
    | some (.func g) => .is (.func (.super at_ (some loc) m) g)
    | _ => .refused §"2.6.3.3b" id
  | _, _ => .unsettled s!"the name {c.P.text x}" id

/-- §3.5.5.1 §4.3.2.2c §4.3.2.3b The place that an expression reads, if it is one that can be written. -/
def place? : Expr → Option Place
  | .read s t => match s with
    | .item loc (.read (.prop p e x) u) i => if (Expr.read (.prop p e x) u).isCopy then some (.mk (.prop p e x) u [.index loc i t]) else some (.mk s t [])
    | _ => some (.mk s t [])
  | .field loc e x t => (place? e).map fun | .mk s u steps => .mk s u (steps ++ [.field loc x t])
  | _ => none

/-- §3.5.2.2 §3.2.4 §3.2.4b An argument of a method of a container. -/
def taken (c : Ctx) (at_ : UInt32) (p : Term) : Takes → J Into
  | .to t => fit c at_ t p
  | .equal t => (p.build (if p.new then some t.peel.2 else if p.none then some t else none)).map fun e => .mk e .same e.ty
  | .items t => (p.build (if p.new then some (.array t) else none)).map fun e => .mk e .same e.ty
  | .entries k v => (p.build (if p.new then some (.dict k v) else none)).map fun e => .mk e .same e.ty

/-- §3.5.2.2 §4.3.2.3b -/
def containerCall (c : Ctx) (id : UInt32) (e : Expr) (link : Name) (args : List (UInt32 × Term)) : J Before :=
  match methodOf c.H e.ty (c.P.text link.id) args.length with
  | none => .refused §"3.5.2.2" id
  | some m =>
    let takes := m.takes ++ m.more
    if args.length < m.takes.length || takes.length < args.length then .refused §"3.5.2.2" id else
    (J.all ((takes.zip args).map fun (t, at_, p) => taken c at_ p t)).bind fun es =>
      if m.changes && e.isCopy then match place? e with
        | some p => .is (.value (.change (at_ c id) p link es m.gives))
        | none => .refused §"4.3.2.3b" id
      else .is (.value (.method (at_ c id) e link es m.gives))

/-- §1.4.2e An argument, with its name where it has one. -/
inductive ArgTerm where
  | value (id : UInt32) (p : Term)
  | named (id : UInt32) (name : NameId) (value : UInt32) (p : Term)

/-- §1.4.2e -/
def values (args : List ArgTerm) : J (List (UInt32 × Term)) :=
  J.all (args.map fun | .value id p => .is (id, p) | .named id .. => .unsettled "an argument with a name" id)

/-- §1.4.2e §5.1.2.1 §5.1.2.2c Those with a name, each for the field of `fields` that has it. -/
def configured (c : Ctx) (fields : List (NameId × Ty)) (args : List ArgTerm) : J (List Named) :=
  J.all (args.filterMap fun
    | .value .. => none
    | .named id x at_ p => some (match fields.lookup x with
      | some t => (fit c at_ t p).map fun e => .mk (Judge.at_ c id) x e
      | none => .refused §"5.1.2.2c" id))

/-- §1.4.2e -/
def ArgTerm.positional : ArgTerm → Option (UInt32 × Term)
  | .value id p => some (id, p)
  | .named .. => none

/-- §5.1.2.2 §5.1.2.2b1 §5.1.2.2b2 §5.1.2.2c -/
def construct (c : Ctx) (id : UInt32) (path : Path) (link : Name) (k : ClassRef) (args : List ArgTerm) : J Before :=
  let supers := match k with
    | .script d => ((c.P.class? d).map c.P.supers).toList.flatten
    | .engine _ => []
  let params := match supers.findSome? fun s => s.funcs.find? (c.P.text ·.head.name == "_init") with
    | some f => f.params.map (·.ty)
    | none => []   -- §5.1.2.2b1
  let vars := supers.flatMap fun s => s.vars.map fun v => (v.head.name, v.ty)
  ((arguments c id params (args.filterMap (·.positional))).both (configured c vars args)).map fun (es, config) =>
    .value (.new (at_ c id) path link k es config (.cls k []))

/-- §3.3.1a §3.3.2b §3.5.2.2 §3.5.3b §5.1.2.1 §5.1.2.2 `(...)` behind `before`. -/
def callLink (c : Ctx) (id : UInt32) (before : Before) (args : List ArgTerm) : J Before :=
  match before with
  | .value _ => .unsettled "a call of a value" id
  | .func of g => (values args).bind fun ps => (arguments c id (g.params.map (·.ty)) ps).map fun es => .value (.call (at_ c id) of es g.ret)
  | .method e link => (values args).bind (containerCall c id e link)
  | .new path link k => construct c id path link k args
  | .type path (.struct_ d) => match c.P.struct? d with
    | some s => (values (args.filter (·.positional.isSome))).bind fun ps => if !ps.isEmpty then .refused §"2.1.2.2" id else
        (configured c (s.fields.map fun f => (f.head.name, f.ty)) args).map fun fs => .value (.make (at_ c id) path d fs (.struct_ d []))
    | none => .refused §"2.3.4" id
  | .type path (.builtin b) => match path, args with
    | [name], [.value _ p] =>
      if (packedNames.any (·.2 == b)) && p.new then (p.build (some (.builtin b))).map fun e => .value (.packed (at_ c id) name e (.builtin b))
      else .unsettled "a conversion that is written" id
    | _, _ => .unsettled "a value of the engine" id
  | .preset name => (values args).bind fun ps => match c.P.text name.id with
    | "print" => (J.all (ps.map fun (at_, p) => shown at_ p)).map fun es => .value (.print (at_ c id) name es)
    | "str" => (J.all (ps.map fun (at_, p) => shown at_ p)).map fun es => .value (.text (at_ c id) name false es)
    | "len" => (J.all (ps.map fun (at_, p) => shown at_ p)).map fun es => .value (.text (at_ c id) name true es)
    | x => .unsettled s!"the function {x}" id
  | .type .. | .super _ => .unsettled "a call of what is no function" id

/-- §4.5.1a §4.3.2.2b `[i]` behind `before`. -/
def indexLink (c : Ctx) (id : UInt32) (before : Before) (at_ : UInt32) (i : Term) : J Before :=
  match before with
  | .value e => match elementOf e.ty, entryOf e.ty with
    | some t, _ => (fit c at_ (.builtin .int) i).map fun i => .value (.read (.item (Judge.at_ c id) e i) t)
    | none, some (k, v) => (fit c at_ k i).map fun i => .value (.read (.entry (Judge.at_ c id) e i) v)
    | none, none => .unsettled "an index into something else" id
  | _ => .unsettled "an index behind a name that is no value" id

/-- §2.3.4 -/
def Before.value (id : UInt32) : Before → J Expr
  | .value e => .is e
  | _ => .unsettled "a name that stands for no value here" id

end Judge
end Meaning
