/-
Admission checker for Core-K (spec §8.2.3).

`check` implements invariants 1 and 2 on the subset described below, plus the
pieces of invariant 5 that the soundness theorem needs (a `call` names an entry
of the program that has a contract and is not final, each `end` is an exit
that contract allows, and only a final entry's `end` hands holdings on). Invariants 3, 4 and 5 as a whole
are behind `checkInv3`, `checkInv4` and `checkInv5`, which report that they are
not implemented; `admit` runs all five. Before them, Σ and the program list
each key of a table once (§8.2.2), and no table has more rows than a 32-bit
word numbers.

Subset: no type parameters, existentials, static arguments or
function values. A fact says that a check primitive gives `true` on some atoms
and slot reads, or that one slot read is `true`; a block contract lists the
facts it needs, the `true` arm of a `case` on a `check` result adds the fact
checked, and a primitive, slot access, request or call with a precondition
runs only where its block's contract lists it. Facts that read slots do not
survive a `call`, `ask` or `park`. Value types are `int`, `bool`, `Fault`, `Reason`, `Site`,
`Ctx`, `()`, declared classes, `Empty+B` and `Ticket[B]` for one of the former
`B`, and `&A` and `Unowned[A]` of a class. What a type is (`Kind`) and whether
it carries a holding (`owns`) are defined for all types.
`case` takes `bool` or `Empty+B`. Primitives are the builtin table `Prim`.

The definition-site table the checker computes is validated by a separate
local check before use, so a wrong computation can only reject a program, never
admit one. Scope is local: a block sees its parameters, the variables its
contract carries over, and what it defines itself.
-/
import CoreK.Value
import Std.Data.HashSet.Lemmas

namespace CoreK

/-! ## Results -/

inductive Rule where
  | inv1 | inv2 | inv3 | inv4 | inv5
  /-- A construct outside the implemented subset. -/
  | subset
  /-- Σ itself is malformed. -/
  | sigma
  deriving Repr, DecidableEq, Inhabited

def Rule.name : Rule → String
  | .inv1 => "inv1" | .inv2 => "inv2" | .inv3 => "inv3" | .inv4 => "inv4" | .inv5 => "inv5"
  | .subset => "subset" | .sigma => "sigma"

structure Violation where
  rule : Rule
  /-- Stable short name of the failed check. -/
  code : String
  entry : String
  block : String
  detail : String
  deriving Repr, Inhabited

def Violation.show (v : Violation) : String :=
  s!"{v.rule.name}/{v.code} in {v.entry}{if v.block.isEmpty then "" else "." ++ v.block}: {v.detail}"

/-- Where a check runs: entry and block names for the report. -/
structure Where where
  entry : String := ""
  block : String := ""

abbrev CheckM := Except Violation

def fail {α : Type} (w : Where) (r : Rule) (code : String) (detail : Unit → String) : CheckM α :=
  .error { rule := r, code, entry := w.entry, block := w.block, detail := detail () }

def req (c : Bool) (w : Where) (r : Rule) (code : String) (detail : Unit → String) : CheckM Unit :=
  if c then .ok () else fail w r code detail

/-- Runs `f 0`, ..., `f (n-1)` and stops at the first violation. -/
def forIdx {ε : Type} (n : Nat) (f : Nat → Except ε Unit) : Except ε Unit := go 0
where
  go (i : Nat) : Except ε Unit :=
    if i < n then
      match f i with
      | .ok () => go (i + 1)
      | .error e => .error e
    else .ok ()
  termination_by n - i

/-! ## Subset types -/

/-- How a reference looks: the object alone, the object with a binding (a
script class or an interface, §8.2.2), or a task, which is no object. -/
inductive Ref where
  | object | bound | task
  deriving Repr, DecidableEq, Inhabited

/-- What the values of a type look like, with a named type opened. -/
inductive Kind where
  | int | bool | fault | reason | site
  /-- A class or an interface. -/
  | cls (r : Ref)
  /-- `Ctx`, the execution context. -/
  | ctx
  /-- `()`, the empty product, and a struct without fields. -/
  | unit
  | float
  | text (k : TextKind)
  /-- An array, dictionary, packed array, function value or signal. -/
  | handle
  | variant
  /-- A type of the engine whose values have no identity. -/
  | engine (type : String)
  /-- `Type[T]`, the description of a type. -/
  | type
  /-- An enum without payloads, by its numbers; an open one has others too. -/
  | enum (isOpen : Bool) (numbers : List Int64)
  /-- A tuple, record or struct with something in it. -/
  | prod (ts : List TyId)
  /-- A sum, `T?` included: each tag with the types of its payload. -/
  | sum (arms : List (String × List TyId))
  | opt (a : TyId)
  | ticket (a : TyId)
  /-- `Unowned[C]`: a reference to `C`'s object that does not keep it alive. -/
  | unowned (c : TyId)
  /-- `&A`. -/
  | ref (a : TyId)
  /-- A type parameter, an existential, or a type not taken yet. -/
  | other
  deriving Repr, DecidableEq, Inhabited

def Kind.isBase : Kind → Bool
  | .int | .bool | .fault | .reason | .site | .cls _ | .ctx | .unit => true
  | _ => false

def Kind.isCls : Kind → Bool
  | .cls _ => true
  | _ => false

/-- The types of which a value of the kind has values in it. -/
def Kind.parts : Kind → List TyId
  | .opt a => [a]
  | .prod ts => ts
  | .sum arms => arms.flatMap (·.2)
  | _ => []

def Kind.ofProd (ts : List TyId) : Kind := if ts.isEmpty then .unit else .prod ts

def Program.isIface (p : Program) (n : String) : Bool :=
  p.typeDecls.any fun
    | .iface m .. => m == n
    | _ => false

def Program.isClass (p : Program) (n : String) : Bool :=
  p.typeDecls.any fun
    | .cls m .. => m == n
    | _ => false

/-- The declaration of class `n`: its base class, type parameters and whether
it is `bound`. -/
def Program.classDecl? (p : Program) (n : String) : Option (Option String × Array String × Bool) :=
  p.typeDecls.findSome? fun
    | .cls m b ps bd .. => if m == n then some (b, ps, bd) else none
    | _ => none

/-- The number of type parameters class `n` declares. -/
def Program.classArity (p : Program) (n : String) : Option Nat := (p.classDecl? n).map (·.2.1.size)

/-- The direct base class of class `n`. -/
def Program.baseOf (p : Program) (n : String) : Option String := (p.classDecl? n).bind (·.1)

/-- Class `n` is marked `bound`: its values carry a binding (§8.2.2). -/
def Program.classBound (p : Program) (n : String) : Bool := ((p.classDecl? n).map (·.2.2)).getD false

/-- Class `n` and its base classes, nearest first. -/
def Program.chain (p : Program) (n : String) : List String := go p.typeDecls.size n
where
  go : Nat → String → List String
    | 0, n => [n]
    | k + 1, n => n :: ((p.baseOf n).map (go k)).getD []

/-- How the references of class `n` look. -/
def Program.classRef (p : Program) (n : String) : Ref :=
  if n == "Task" then .task else if p.classBound n || p.isIface n then .bound else .object

/-- The id of type `n`, or `noRef`. -/
def Program.tyIdOf (p : Program) (n : TyNode) : TyId :=
  ((p.types.findIdx? (· == n)).map UInt32.ofNat).getD noRef

/-- Type `t` with the types `args` for the parameters `ps`, as the type table
has it; `noRef` where it does not. `fuel` is the depth of the type. -/
def Program.subst (p : Program) (ps : List String) (args : List TyId) : Nat → TyId → TyId
  | 0, _ => noRef
  | fuel + 1, t =>
    let go := p.subst ps args fuel
    match p.types[t.toNat]? with
    | none => noRef
    | some (.named n as) =>
      if as.isEmpty then ((ps.zip args).lookup n).getD t else p.tyIdOf (.named n (as.map go))
    | some (.option a) => p.tyIdOf (.option (go a))
    | some (.tuple as) => p.tyIdOf (.tuple (as.map go))
    | some (.record fs) => p.tyIdOf (.record (fs.map fun (x, a) => (x, go a)))
    | some (.sum arms) => p.tyIdOf (.sum (arms.map fun (tag, fs) => (tag, fs.map fun (x, a) => (x, go a))))
    | some (.func as o rest r) => p.tyIdOf (.func (as.map go) o (rest.map go) (go r))
    | some (.emptyPlus a) => p.tyIdOf (.emptyPlus (go a))
    | some (.borrow a) => p.tyIdOf (.borrow (go a))
    | some (.exist x a) => p.tyIdOf (.exist x (go a))

/-- The kinds of the language's and the engine's own names. -/
def builtinKind : String → Option Kind
  | "int" => some .int
  | "bool" => some .bool
  | "float" => some .float
  | "Fault" => some .fault
  | "Reason" => some .reason
  | "Site" => some .site
  | "Ctx" => some .ctx
  | "String" => some (.text .string)
  | "StringName" => some (.text .name)
  | "NodePath" => some (.text .path)
  | "Variant" => some .variant
  | "Type" => some .type
  | "Array" | "Dictionary" | "Callable" | "Signal" | "PackedByteArray" | "PackedInt32Array" | "PackedInt64Array"
  | "PackedFloat32Array" | "PackedFloat64Array" | "PackedStringArray" | "PackedVector2Array" | "PackedVector3Array"
  | "PackedVector4Array" | "PackedColorArray" => some .handle
  | n => if engineValues.contains n then some (.engine n) else none
where
  engineValues : List String :=
    ["RID", "Vector2", "Vector2i", "Vector3", "Vector3i", "Vector4", "Vector4i", "Rect2", "Rect2i", "Transform2D",
     "Transform3D", "Plane", "Quaternion", "AABB", "Basis", "Projection", "Color"]

/-- The kind of the declared type `n[args]`. -/
def Program.declKind (p : Program) (n : String) (args : List TyId) : Kind :=
  (p.typeDecls.findSome? fun
    | .cls m _ ps .. | .iface m ps _ =>
      -- `Task` alone is the class whatever its arguments.
      if m == n && (args.isEmpty || ps.size == args.length) then some (.cls (p.classRef n)) else none
    | .enum m isOpen cases => if m == n && args.isEmpty then some (.enum isOpen (cases.toList.map (·.2))) else none
    | .data m ps body =>
      if m == n && ps.size == args.length then
        let ty := p.subst ps.toList args p.types.size
        match p.types[body.toNat]? with
        | some (.record fs) => some (.ofProd (fs.toList.map (ty ·.2)))
        | some (.sum arms) => some (.sum (arms.toList.map fun (tag, fs) => (tag, fs.toList.map (ty ·.2))))
        | _ => none
      else none).getD .other

def Program.kindOf (p : Program) (t : TyId) : Kind :=
  match p.types[t.toNat]? with
  | some (.named n args) =>
    if h : n == "Ticket" && args.size == 1 then
      .ticket (args[0]'(by have := eq_of_beq (Bool.and_eq_true_iff.mp h).2; omega))
    else if h : n == "Unowned" && args.size == 1 then
      .unowned (args[0]'(by have := eq_of_beq (Bool.and_eq_true_iff.mp h).2; omega))
    else match builtinKind n with
      | some k => if args.isEmpty || k == .handle || k == .type then k else .other
      | none => p.declKind n args.toList
  | some (.option a) => .sum [("None", []), ("Some", [a])]
  | some (.tuple es) => .ofProd es.toList
  | some (.record fs) => .ofProd (fs.toList.map (·.2))
  | some (.sum arms) => .sum (arms.toList.map fun (tag, fs) => (tag, fs.toList.map (·.2)))
  | some (.func ..) => .handle
  | some (.emptyPlus a) => .opt a
  | some (.borrow a) => .ref a
  | _ => .other

/-- `&A` of a class: a borrowed object. -/
def Program.isBorrow (p : Program) (t : TyId) : Bool :=
  match p.kindOf t with
  | .ref a => (p.kindOf a).isCls
  | _ => false

/-- A type that is or holds a borrow: `&A`, or `Empty+&A`. -/
def Program.borrowish (p : Program) (t : TyId) : Bool :=
  let isRef (u : TyId) : Bool := match p.kindOf u with
    | .ref _ => true
    | _ => false
  match p.kindOf t with
  | .opt a => isRef a
  | _ => isRef t

/-- `A` for `&A` and `Unowned[A]`, whose values are `A`'s, else `t`. -/
def Program.deref (p : Program) (t : TyId) : TyId :=
  match p.kindOf t with
  | .ref a | .unowned a => a
  | _ => t

/-- A value of the type may lead to an object without a holding on it: a
borrow, or an `Unowned`. -/
def Program.lent (p : Program) (t : TyId) : Bool :=
  p.borrowish t || (match p.kindOf t with
    | .unowned _ => true
    | _ => false)

/-- `u` may be a part of a value of kind `k`: no context, no slot's content, and
no borrow but the one that a slot is read as. -/
def Program.partOk (p : Program) (k : Kind) (u : TyId) : Bool :=
  match p.kindOf u, k with
  | .ctx, _ | .opt _, _ => false
  | .ref _, .opt _ => true
  | .ref _, _ | .unowned _, _ => false
  | _, _ => true

/-- The class a holding of type `t` is on: `A` for `Empty+A`, else `t`. -/
def relClass (p : Program) (t : TyId) : TyId :=
  match p.kindOf t with
  | .opt c => c
  | _ => t

/-- The name of a named type, whatever its arguments. -/
def Program.nameOf (p : Program) (t : TyId) : Option String :=
  match p.types[t.toNat]? with
  | some (.named n _) => some n
  | _ => none

/-- The class named by type `t`, a type of kind `cls`. -/
def Program.className (p : Program) (t : TyId) : Option String :=
  if (p.kindOf t).isCls then p.nameOf t else none

/-- Class `a` is class `t` or derives from it. -/
def Program.sub (p : Program) (a t : TyId) : Bool :=
  match p.className a, p.className t with
  | some m, some n => (p.chain m).contains n
  | _, _ => false

/-- Σ⑤ has a request that releases a holding of class `n`. -/
def Program.releases (p : Program) (n : String) : Bool :=
  p.requests.any fun r => r.releases && (r.params[0]?.bind p.nameOf) == some n

/-- A reference of class `n` carries a holding (§8.2.1): `n` or a base class is
`RefCounted` or has a request that releases it. One for `Object` speaks for
`Object` alone, whose values may be of any class. -/
def Program.classHolds (p : Program) (n : String) : Bool :=
  (p.chain n).any fun m => m == "RefCounted" || (p.releases m && (m == n || m != "Object"))

/-- A value of type `t` carries a holding for what it is itself, not for a part
of it (§8.2.1). A type parameter, an existential and a type not taken yet
count, as anything may stand there. -/
def Program.ownLeaf (p : Program) (t : TyId) : Bool :=
  match p.kindOf t with
  | .cls .task | .text _ | .handle | .variant | .other => true
  | .cls _ => (p.nameOf t).any fun n => p.isIface n || p.classHolds n
  | _ => false

/-- A value of type `t` carries a holding (§8.2.1): the type or one of which it
has values in it does so for itself. The search stops at types it has met, as
a struct can contain itself through `T?`. No proof looks at the search:
`checkSigma` verifies that the parts of a type that carries none carry none,
and a type too many here only releases what holds nothing. -/
def Program.owns (p : Program) (t : TyId) : Bool := go (p.types.size + 2) [t] []
where
  go : Nat → List TyId → List TyId → Bool
    | 0, _, _ => true
    | n + 1, front, seen =>
      let next := (front.flatMap fun u => (p.kindOf u).parts).eraseDups.filter (!seen.contains ·)
      front.any p.ownLeaf || (!next.isEmpty && go n next (seen ++ next))

/-- The positions of `tys` whose type carries a holding: what an entry takes,
and what a reply or an `ok` exit hands over. -/
def Program.ownPos (p : Program) (tys : Array TyId) : Array UInt32 :=
  ((List.range tys.size).filter fun j => p.owns (tys[j]?.getD noRef)).toArray.map UInt32.ofNat

def Program.subsetTy (p : Program) (t : TyId) : Bool :=
  match p.kindOf t with
  | .opt a => (p.kindOf a).isBase || p.isBorrow a
  | .ticket a => (p.kindOf a).isBase && !p.owns a
  | .ref a | .unowned a => (p.kindOf a).isCls
  | k => k.isBase

/-- The first type id of kind `k`, or `noRef`. -/
def Program.findTy (p : Program) (k : Kind) : TyId :=
  match (List.range p.types.size).find? (fun i => p.kindOf (UInt32.ofNat i) == k) with
  | some i => UInt32.ofNat i
  | none => noRef

def Program.contractOf (p : Program) (name : String) : Option Contract :=
  p.contracts.find? (·.name == name)

/-- The storage family named `s`, and its index. -/
def Program.storageId? (p : Program) (s : String) : Option Nat := p.storages.findIdx? (·.name == s)

def Program.storageNamed (p : Program) (s : String) : Option Storage := (p.storageId? s).bind (p.storages[·]?)

/-- What a `call` of an entry with contract `c` needs first: the call key's
checks, where the entry counts a layer (δ = 1). -/
def Program.callPresOf (p : Program) (c : Contract) : List Pre :=
  if c.delta == some true then p.callPres else []

def Lit.fits : Kind → Lit → Bool
  | .int, .int _ | .bool, .bool _ | .site, .loc _ => true
  | _, _ => false

structure PrimSig where
  args : List Kind
  res : Kind

def Prim.sig : Prim → PrimSig
  | .addInt | .subInt | .mulInt | .divInt => ⟨[.int, .int], .int⟩
  | .negInt => ⟨[.int], .int⟩
  | .modInt => ⟨[.int, .int], .int⟩
  | .eqInt | .ltInt | .leInt => ⟨[.int, .int], .bool⟩
  | .notBool => ⟨[.bool], .bool⟩
  | .eqBool => ⟨[.bool, .bool], .bool⟩
  | .divisorOk | .depthOk => ⟨[.int], .bool⟩
  | .isRun => ⟨[.ctx], .bool⟩

/-! ## Definition sites -/

/-- Where a variable is defined: a block parameter, a statement result, or a
payload name of arm `j` of a block's edge. -/
inductive Site where
  | none
  | param (b k : Nat)
  | stmt (b i : Nat)
  | arm (b j k : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- Payload names of each arm of an edge; `park`'s arms with payload are
`resume` and `stop`. -/
def Edge.armBinds : Edge → Array (Array VarId)
  | .case _ arms | .call _ _ _ arms | .ask _ _ _ arms => arms.map (·.binds)
  | .park _ z _ r _ _ => #[#[z], #[r]]
  | _ => #[]

def Edge.targets : Edge → Array Target
  | .jump t => #[t]
  | .case _ arms | .call _ _ _ arms | .ask _ _ _ arms => arms.map (·.target)
  | .park _ _ t1 _ t2 t3 => #[t1, t2] ++ t3.toArray
  | _ => #[]

/-- Records the last definition site of every variable. `validateSites` then
rejects any variable with a second site. -/
def defSites (e : Entry) : Array Site := Id.run do
  let mut ds := Array.replicate e.vars.size Site.none
  for hb : b in [0:e.blocks.size] do
    let blk := e.blocks[b]
    for hk : k in [0:blk.params.size] do
      ds := ds.setIfInBounds blk.params[k].1.toNat (.param b k)
    for hi : i in [0:blk.stmts.size] do
      ds := ds.setIfInBounds blk.stmts[i].dst.toNat (.stmt b i)
    let arms := blk.edge.armBinds
    for hj : j in [0:arms.size] do
      for hk : k in [0:arms[j].size] do
        ds := ds.setIfInBounds arms[j][k].toNat (.arm b j k)
  return ds

def siteOf (ds : Array Site) (x : VarId) : Site := ds[x.toNat]?.getD .none

/-- Declared type of a variable defined by a parameter or a statement. -/
def varTyAt (e : Entry) : Site → TyId
  | .param b k => ((e.blocks[b]?).bind (·.params[k]?) |>.map (·.2)).getD noRef
  | .stmt b i => ((e.blocks[b]?).bind (·.stmts[i]?) |>.map Stmt.ty).getD noRef
  | _ => noRef

/-! ## Per-entry context -/

def Entry.useSets (e : Entry) : Array (Std.HashSet VarId) :=
  e.blocks.map fun blk => Std.HashSet.ofList blk.contract.uses.toList

structure Ctx where
  p : Program
  e : Entry
  ds : Array Site
  /-- Built once per entry. The equality ties the index to the block contracts. -/
  useSets : { sets : Array (Std.HashSet VarId) // sets = e.useSets } := ⟨_, rfl⟩
  /-- This entry's contract λ. -/
  c : Contract
  faultTy : TyId
  reasonTy : TyId
  /-- `int` and `&Task`: what the `sync` and `run` arms of a `case` on a `Ctx` bind. -/
  intTy : TyId
  taskRefTy : TyId

def ctxOf (p : Program) (eid : Nat) : Ctx :=
  let e := p.entries[eid]?.getD default
  { p, e, ds := defSites e
    c := (p.contractOf e.name).getD default
    faultTy := p.findTy .fault, reasonTy := p.findTy .reason
    intTy := p.findTy .int, taskRefTy := p.tyIdOf (.borrow (p.tyIdOf (.named "Task" #[]))) }

def Ctx.varTy (cx : Ctx) (x : VarId) : TyId := varTyAt cx.e (siteOf cx.ds x)

def Ctx.kind (cx : Ctx) (t : TyId) : Kind := cx.p.kindOf t

def Ctx.varName (cx : Ctx) (x : VarId) : String := cx.e.vars[x.toNat]?.getD s!"?{x}"

/-- The variables block `b` carries over from its predecessors. -/
def Ctx.uses (cx : Ctx) (b : Nat) : Array VarId := ((cx.e.blocks[b]?).map (·.contract.uses)).getD #[]

abbrev Ctx.carries (cx : Ctx) (b : Nat) (x : VarId) : Bool := (cx.uses b).contains x

def Ctx.carriesFast (cx : Ctx) (b : Nat) (x : VarId) : Bool :=
  cx.useSets.val[b]?.any (·.contains x)

@[csimp] theorem Ctx.carries_eq_fast : Ctx.carries = Ctx.carriesFast := by
  funext cx b x
  rw [carries, carriesFast, cx.useSets.property, Entry.useSets, Array.getElem?_map, Ctx.uses]
  cases cx.e.blocks[b]? <;> simp

/-- `x` is available at position `i` of block `b`: a parameter of `b`, an
earlier statement of `b`, or a parameter or statement of another block that
`b` carries over. Arm payload names are never in scope. -/
def Ctx.inScope (cx : Ctx) (b i : Nat) (x : VarId) : Bool :=
  match siteOf cx.ds x with
  | .param d _ => d == b || (d != b && cx.carries b x)
  | .stmt d j => (d == b && j < i) || (d != b && cx.carries b x)
  | _ => false

def Ctx.where_ (cx : Ctx) (b : Nat) : Where :=
  { entry := cx.e.name, block := (cx.e.blocks[b]?.map (·.name)).getD "" }

/-- Types the payload names of the arm being checked. -/
abbrev ArmCtx := Array (VarId × TyId)

def Ctx.atomOk (cx : Ctx) (b i : Nat) (arm : ArmCtx) (a : Atom) (t : TyId) : Bool :=
  match a with
  | .var x =>
    match arm.find? (·.1 == x) with
    | some (_, u) => u == t
    | none => cx.inScope b i x && cx.varTy x == t
  | .lit l => l.fits (cx.kind t)

def Ctx.atomKindOk (cx : Ctx) (b i : Nat) (a : Atom) (k : Kind) : Bool :=
  match a with
  | .var x => cx.inScope b i x && cx.kind (cx.varTy x) == k
  | .lit l => l.fits k

/-- `a` where a `t` is only borrowed: a `t`, lent for the step, or a borrow
`&t`; as the locator of a slot also an `Unowned[t]` (§8.2.2). -/
def Ctx.lendOk (cx : Ctx) (b i : Nat) (a : Atom) (t : TyId) (slot : Bool := false) : Bool :=
  match a with
  | .var x => cx.inScope b i x && (cx.varTy x == t || cx.kind (cx.varTy x) == .ref t ||
      slot && cx.kind (cx.varTy x) == .unowned t)
  | .lit l => l.fits (cx.kind t)

/-- `a` for an input of type `t` of a called entry: where `t` is `&u`, a `u`
lent or a borrow passed on; otherwise a `t`. -/
def Ctx.inputOk (cx : Ctx) (b i : Nat) (a : Atom) (t : TyId) : Bool :=
  match cx.kind t with
  | .ref u => cx.lendOk b i a u
  | _ => cx.atomOk b i #[] a t

/-- The variables a block starts holding: its parameters and carried variables
whose type carries a holding (§8.2.3 point 1). -/
def Ctx.blockHolds (cx : Ctx) (blk : Block) : List VarId :=
  (blk.params.toList.filter (cx.p.owns ·.2)).map (·.1) ++
    blk.contract.uses.toList.filter fun x => cx.p.owns (cx.varTy x)

/-- The held variable that `x` rests on, where `x` is an `Unowned` that `view`
took from it, maybe through another one (§8.2.1). A variable has one
definition, so this holds in every block. `fuel` bounds the steps back. -/
def Ctx.lender (cx : Ctx) (x : VarId) : Option VarId := go (cx.ds.size + 1) x
where
  go : Nat → VarId → Option VarId
    | 0, x => some x
    | fuel + 1, x =>
      match siteOf cx.ds x with
      | .stmt b i => match ((cx.e.blocks[b]?).bind (·.stmts[i]?)) with
        | some (.pure _ ty _ #[.var z]) => match cx.kind ty with
          | .unowned _ => if cx.p.owns (cx.varTy z) then some z else go fuel z
          | _ => none
        | _ => none
      | _ => none

/-- What `a` rests on is still held. -/
def Ctx.backed (cx : Ctx) (S : List VarId) : Atom → Bool
  | .var x => (cx.lender x).all S.contains
  | .lit _ => true

/-- A variable whose type carries a holding is used only while it has it,
that is, before it moves (§8.2.3 point 2), and one that rests on a holding
only while that is there. -/
def Ctx.live (cx : Ctx) (S : List VarId) (a : Atom) : Bool :=
  (match a with
    | .var x => !cx.p.owns (cx.varTy x) || S.contains x
    | .lit _ => true) && cx.backed S a

/-- Block `b` ends in a `case` on a `Ctx`, whose `run` arm lends the running
task for as long as the run lasts. -/
def Ctx.ctxCase (cx : Ctx) (b : Nat) : Bool :=
  match (cx.e.blocks[b]?).map (·.edge) with
  | some (Edge.case (Atom.var x) _) => cx.kind (cx.varTy x) == .ctx
  | _ => false

/-- A borrow read from a slot (by `load`, or a `case` on one). Unlike a borrowed
input, it is good only until the next `swap` or yield (§8.2.3 point 3). -/
def Ctx.slotBorrow (cx : Ctx) (x : VarId) : Bool :=
  cx.p.borrowish (cx.varTy x) && (match siteOf cx.ds x with
    | .param .. => false
    | .arm d _ _ => !cx.ctxCase d
    | _ => true)

/-- No `swap` among statements `j + 1` to `i - 1` of block `b`. -/
def Ctx.noSwap (cx : Ctx) (b j i : Nat) : Bool :=
  let ss := ((cx.e.blocks[b]?).map (·.stmts)).getD #[]
  (List.range i).all fun k => k ≤ j || !(ss[k]? matches some (Stmt.swap ..))

/-- `a` at position `i` of block `b` is not a slot borrow gone stale: one read
by a statement of this block with no `swap` since. -/
def Ctx.fresh (cx : Ctx) (b i : Nat) : Atom → Bool
  | .var x => !cx.slotBorrow x || (match siteOf cx.ds x with
      | .stmt d j => d == b && cx.noSwap b j i
      | _ => false)
  | .lit _ => true

/-- `a` is no slot borrow: it may cross a yield or reach another block. -/
def Ctx.stable (cx : Ctx) : Atom → Bool
  | .var x => !cx.slotBorrow x
  | .lit _ => true

/-- `a` rests on nothing in this frame, so a block's parameter may stand for it. -/
def Ctx.loose (cx : Ctx) : Atom → Bool
  | .var x => !cx.slotBorrow x && (cx.lender x).isNone
  | .lit _ => true

/-! ## Holdings -/

/-- Removes one holding for each atom in order. A literal supplies none. -/
def takeAll : List VarId → List Atom → Option (List VarId)
  | S, [] => some S
  | S, .var x :: as => if S.contains x then takeAll (S.erase x) as else none
  | _, .lit _ :: _ => none

def picks (xs : Array Atom) (pos : Array UInt32) : List Atom :=
  pos.toList.map fun k => (xs[k.toNat]?).getD (.lit .none)

def pickVars (xs : Array VarId) (pos : Array UInt32) : List VarId :=
  pos.toList.filterMap fun k => xs[k.toNat]?

/-- Atom that a target's parameter `y` stands for on this edge. -/
def substParam (params : Array (VarId × TyId)) (args : Array Atom) (y : VarId) : Atom :=
  match params.findIdx? (·.1 == y) with
  | some k => (args[k]?).getD (.var y)
  | none => .var y

/-- Holdings on an arm of a `case`: the scrutinee's holding moves to the arm's
payload name at the same position, or goes when the arm has no payload. -/
def refine (S : List VarId) (x : VarId) (binds : Array VarId) : List VarId :=
  match binds[0]? with
  | some z => S.map fun y => if y == x then z else y
  | none => S.filter (· != x)

/-! ## Facts -/

def CArg.ofAtom : Atom → CArg
  | .var x => .var x
  | .lit l => .lit l

/-- What precondition `pr` states of an op's operands `as`. -/
def Pre.inst (pr : Pre) (as : Array Atom) : Fact :=
  let atom : PArg → Atom
    | .arg i => as[i]?.getD (.lit .none)
    | .lit l => .lit l
  { pred := pr.check
    args := (pr.args.map fun
      | .val a => CArg.ofAtom (atom a)
      | .read s ts ls => .read s ts (ls.map atom).toArray).toArray }

/-- The fact reads a slot, so a step that may change the store may undo it. -/
def Fact.reads (f : Fact) : Bool := f.args.any (· matches .read ..)

/-- That primitive `q` gives `true` on `as`. -/
def factOf (q : Prim) (as : List Atom) : Fact := { pred := q.name, args := (as.map CArg.ofAtom).toArray }

def CArg.litValue : CArg → Option Value
  | .lit l => l.value
  | _ => none

/-- A fact on literals alone whose primitive gives `true` on them: it holds
wherever it is read, so no block has to list it. -/
def Fact.ground (f : Fact) : Bool :=
  match Prim.byName f.pred, f.args.toList.mapM CArg.litValue with
  | some q, some vs => q.eval vs == some (.bool true)
  | _, _ => false

/-- The precondition of primitive `q` on operands `args`, if it has one. -/
def preFact (q : Prim) (args : Array Atom) : Option Fact :=
  q.pre.map fun pr => factOf pr.check (pr.args.map fun k => args[k]?.getD (.lit .none))

/-- An argument of a target block's fact, read at an edge that passes `args`
to its parameters. -/
def substArg (params : Array (VarId × TyId)) (args : Array Atom) : CArg → CArg
  | .var y => CArg.ofAtom (substParam params args y)
  | .read s ts ls => .read s ts (ls.map fun
    | .var y => substParam params args y
    | a => a)
  | a => a

def substFact (params : Array (VarId × TyId)) (args : Array Atom) (f : Fact) : Fact :=
  { f with args := f.args.map (substArg params args) }

/-- The facts block `b` needs on arrival, and knows throughout. -/
def Ctx.facts (cx : Ctx) (b : Nat) : Array Fact := ((cx.e.blocks[b]?).map (·.contract.facts)).getD #[]

/-- Whether fact `f` is known in block `b`, at an edge that also learns `extra`. -/
def Ctx.knows (cx : Ctx) (b : Nat) (extra : List Fact) (f : Fact) : Bool :=
  f.ground || ((cx.facts b).toList ++ extra).contains f

/-- Whether fact `f` is known on an edge that knows the facts `known`. -/
def Fact.knownIn (f : Fact) (known : List Fact) : Bool := f.ground || known.contains f

/-- What the `true` arm of a `case` on `x` at the edge of block `b` (after `n`
statements) learns: if statement `j` of this block defined `x` by `check f`,
that `f` holds. No statement changes a slot a fact may read, so it still
holds at the edge. -/
def Ctx.armFact (cx : Ctx) (b n : Nat) (x : VarId) : List Fact :=
  match siteOf cx.ds x with
  | .stmt d j =>
    if d == b && j < n then
      match (cx.e.blocks[b]?).bind (·.stmts[j]?) with
      | some (.check _ _ f) => [f]
      | _ => []
    else []
  | _ => []

/-- The facts of block `b` that still hold after a `call`, `ask` or `park`:
code that the step runs may change any slot (§8.2.3 point 4). -/
def Ctx.kept (cx : Ctx) (b : Nat) : List Fact := (cx.facts b).toList.filter (!·.reads)

/-- That `Ctx` value `x` is `run(t)`. -/
def isRunOf (x : VarId) : Fact := { pred := Prim.isRun.name, args := #[.var x] }

/-- Block `b` runs only in `run(t)`: the entry accepts no other context, or the
block knows a fact `isRun` (§8.2.3 point 5). Every `Ctx` value of a run is the
run's context, so any such fact will do. -/
def Ctx.inRun (cx : Ctx) (b : Nat) : Bool :=
  cx.c.ctxs == [.run] || (cx.facts b).any (·.pred == Prim.isRun.name)

/-- An argument of a `check` at position `i` of block `b` gives a `k`: a usable
atom, or a read of a read-only family on usable locators. A locator of a class
may be an object of a derived class: it is the same object. -/
def Ctx.cargOk (cx : Ctx) (b i : Nat) (S : List VarId) (k : Kind) : CArg → Bool
  | .var x => cx.atomKindOk b i (.var x) k && cx.live S (.var x) && cx.fresh b i (.var x)
  | .lit l => l.fits k
  | .read s ts ls =>
    match cx.p.storageNamed s with
    | some st =>
      ts.isEmpty && st.access == .read && cx.kind st.content == k && ls.size == st.locators.size &&
        (List.range ls.size).all fun j =>
          let a := ls[j]?.getD (.lit .none)
          let t := st.locators[j]?.getD noRef
          (cx.lendOk b i a t (slot := true) || (match a with
            | .var x => cx.inScope b i x && cx.p.sub (cx.varTy x) t
            | .lit _ => false)) && cx.live S a && cx.fresh b i a
    | none => false

/-- `check f` at position `i` of block `b` is well typed: its primitive gives
`bool` and takes its arguments, or its one argument is a `bool`. -/
def Ctx.checkOk (cx : Ctx) (b i : Nat) (S : List VarId) (f : Fact) : Bool :=
  if f.pred.isEmpty then f.args.size == 1 && f.args.all (cx.cargOk b i S .bool)
  else match Prim.byName f.pred with
    | some q =>
      q.sig.res == .bool && q.sig.args.length == f.args.size &&
        (List.range f.args.size).all fun j => cx.cargOk b i S (q.sig.args.getD j .other) (f.args[j]?.getD default)
    | none => false

/-! ## Statements -/

/-- The locators of a slot are borrowed for the step: each is a locator's type,
a borrow of it, or an `Unowned` of it, and still usable. -/
def locatorsOk (cx : Ctx) (b i : Nat) (S : List VarId) (w : Where) (name : String) (args : Array Atom)
    (st : Storage) : CheckM Unit :=
  forIdx args.size fun j => do
    let a := args[j]?.getD (.lit .none)
    req (cx.lendOk b i a (st.locators[j]?.getD noRef) (slot := true)) w .inv1 "operand"
      fun _ => s!"statement {i}: locator {j} of {name}"
    req (cx.live S a && cx.fresh b i a) w .inv2 "moved"
      fun _ => s!"statement {i}: locator {j} of {name} is used after it moved or went stale"

def checkStmt (cx : Ctx) (b i : Nat) (S : List VarId) (s : Stmt) : CheckM (List VarId) := do
  let w := cx.where_ b
  req (cx.p.subsetTy s.ty) w .subset "type" fun _ => s!"statement {i}: type outside the subset"
  match s with
  | .pure x ty op args =>
    match cx.kind ty, op.name with
    | .opt a, "Full" =>
      let arg := args[0]?.getD (.lit .none)
      req (args.size == 1 && cx.atomOk b i #[] arg a) w .inv1 "operand"
        fun _ => s!"statement {i}: Full takes one {a}"
      req (cx.live S arg && cx.fresh b i arg) w .inv2 "moved"
        fun _ => s!"statement {i}: Full uses a value after it moved or went stale"
      -- The operand's holding moves to the result.
      match arg with
      | .var z => return refine S z #[x]
      | .lit _ => return S
    | .opt _, "Empty" =>
      req args.isEmpty w .inv1 "operand" fun _ => s!"statement {i}: Empty takes nothing"
      -- Where the type carries a holding, `Empty` comes with one that holds no object.
      return if cx.p.owns ty then S ++ [x] else S
    | .cls _, "view" =>
      let arg := args[0]?.getD (.lit .none)
      req (args.size == 1 && (match arg with
        | .var z => cx.inScope b i z && cx.p.sub (cx.varTy z) ty && (cx.p.owns ty || !cx.p.owns (cx.varTy z))
        | .lit _ => false)) w .inv1 "operand"
        fun _ => s!"statement {i}: view takes one value of the class or a derived one"
      req (cx.live S arg && cx.fresh b i arg) w .inv2 "moved"
        fun _ => s!"statement {i}: view uses a value after it moved or went stale"
      -- Where the class carries a holding, the operand's moves to the result,
      -- which has one on nothing if the operand had none (§8.2.1).
      match arg, cx.p.owns ty with
      | .var z, true => return if cx.p.owns (cx.varTy z) then refine S z #[x] else S ++ [x]
      | _, _ => return S
    | .unowned c, "view" =>
      -- The operand keeps its holding, and `x` rests on that (`Ctx.lender`).
      let arg := args[0]?.getD (.lit .none)
      req (args.size == 1 && (match arg with
        | .var z => cx.inScope b i z && cx.p.sub (cx.p.deref (cx.varTy z)) c
        | .lit _ => false)) w .inv1 "operand"
        fun _ => s!"statement {i}: view takes a reference of the class or a derived one"
      req (cx.live S arg && cx.stable arg) w .inv2 "moved"
        fun _ => s!"statement {i}: view uses a value after it moved, or a borrow read from a slot"
      return S
    | k, _ =>
      let some prim := Prim.all[op.ref.toNat]? | fail w .inv1 "unknown-op" fun _ => s!"no primitive {op.name}"
      req op.args.isEmpty w .subset "static-args" fun _ => s!"{op.name}: static arguments"
      let sig := prim.sig
      req (args.size == sig.args.length) w .inv1 "arity" fun _ => s!"statement {i}: {op.name} arity"
      forIdx args.size fun j =>
        req (cx.atomKindOk b i (args[j]?.getD (.lit .none)) (sig.args.getD j .other)) w .inv1 "operand"
          fun _ => s!"statement {i}: operand {j} of {op.name}"
      req (k == sig.res) w .inv1 "result" fun _ => s!"statement {i}: {op.name} result type"
      req ((preFact prim args).all (cx.knows b [])) w .inv1 "domain"
        fun _ => s!"statement {i}: {op.name} runs where its precondition is not known"
      return S
  | .load _ ty op args =>
    let some st := cx.p.storages[op.ref.toNat]? | fail w .inv1 "unknown-op" fun _ => s!"no storage {op.name}"
    req op.args.isEmpty w .subset "static-args" fun _ => s!"{op.name}: static arguments"
    req (args.size == st.locators.size) w .inv1 "arity" fun _ => s!"statement {i}: {op.name} arity"
    locatorsOk cx b i S w op.name args st
    req (st.pres.all fun pr => cx.knows b [] (pr.inst args)) w .inv4 "pre"
      fun _ => s!"statement {i}: {op.name} runs where its precondition is not known"
    req (match cx.kind ty with
      | .opt r => if cx.p.owns st.content then cx.kind r == .ref st.content else r == st.content
      | _ => false) w .inv1 "result"
      fun _ => s!"statement {i}: load gives Empty+ of the content, borrowed where it carries a holding"
    return S
  | .swap x ty op args new =>
    let some st := cx.p.storages[op.ref.toNat]? | fail w .inv1 "unknown-op" fun _ => s!"no storage {op.name}"
    req op.args.isEmpty w .subset "static-args" fun _ => s!"{op.name}: static arguments"
    req (args.size == st.locators.size) w .inv1 "arity" fun _ => s!"statement {i}: {op.name} arity"
    locatorsOk cx b i S w op.name args st
    req (st.pres.all fun pr => cx.knows b [] (pr.inst args)) w .inv4 "pre"
      fun _ => s!"statement {i}: {op.name} runs where its precondition is not known"
    req (cx.kind ty == .opt st.content) w .inv1 "result" fun _ => s!"statement {i}: swap gives Empty+ of the content"
    req (st.access == .readWrite) w .inv1 "read-only" fun _ => s!"statement {i}: {op.name} is read-only"
    -- A slot whose content carries a holding owns it: the new value's holding
    -- moves in, and the old value's comes out with `x`.
    match new with
    | none => return if cx.p.owns st.content then S ++ [x] else S
    | some a =>
      req (cx.atomOk b i #[] a st.content) w .inv1 "operand" fun _ => s!"statement {i}: stored value type"
      if cx.p.owns st.content then
        match takeAll S [a] with
        | some S' => return S' ++ [x]
        | none => fail w .inv2 "store-unheld" fun _ => s!"statement {i}: stores a value without its holding"
      else return S
  | .check _ ty f =>
    req (cx.kind ty == .bool) w .inv1 "result" fun _ => s!"statement {i}: check gives bool"
    req (cx.checkOk b i S f) w .inv1 "operand"
      fun _ => s!"statement {i}: check takes usable values and reads of read-only families"
    return S

/-! ## Edges -/

/-- The edge to `t`, which knows the facts `known`. -/
def checkTarget (cx : Ctx) (b n : Nat) (arm : ArmCtx) (S : List VarId) (known : List Fact) (t : Target) :
    CheckM Unit := do
  let w := cx.where_ b
  let some tb := cx.e.blocks[t.block.toNat]? | fail w .inv1 "no-block" fun _ => s!"target {t.block} does not exist"
  req (t.args.size == tb.params.size) w .inv1 "target-arity" fun _ => s!"{tb.name} takes {tb.params.size}"
  forIdx t.args.size fun j => do
    req (cx.atomOk b n arm (t.args[j]?.getD (.lit .none)) ((tb.params[j]?.map (·.2)).getD noRef)) w .inv1
      "target-type" fun _ => s!"argument {j} to {tb.name}"
    req (cx.loose (t.args[j]?.getD (.lit .none))) w .inv3 "escape"
      fun _ => s!"argument {j} to {tb.name} is a borrow read from a slot, or rests on a holding here"
  forIdx tb.contract.uses.size fun j => do
    req (cx.inScope b n (tb.contract.uses[j]?.getD 0)) w .inv1 "carried"
      fun _ => s!"{tb.name} carries over {cx.varName (tb.contract.uses[j]?.getD 0)}, not available here"
    req (cx.stable (.var (tb.contract.uses[j]?.getD 0))) w .inv3 "escape"
      fun _ => s!"{tb.name} carries over a borrow read from a slot"
  req ((S.map Atom.var).isPerm ((cx.blockHolds tb).map (substParam tb.params t.args))) w .inv2 "edge-holds"
    fun _ => s!"holdings on the edge to {tb.name} differ from its contract"
  forIdx tb.contract.facts.size fun j =>
    req ((substFact tb.params t.args (tb.contract.facts[j]?.getD default)).knownIn known)
      w .inv1 "edge-facts" fun _ => s!"fact {j} of {tb.name} is not known on the edge"

/-- One arm: payload names typed by `tys`, positions `give` acquire holdings. -/
def checkArm (cx : Ctx) (b n : Nat) (S : List VarId) (known : List Fact) (tys : Array TyId) (give : Array UInt32)
    (arm : Arm) : CheckM Unit := do
  let w := cx.where_ b
  req (arm.binds.size == tys.size) w .inv1 "payload-arity" fun _ => s!"arm {arm.tag} binds {arm.binds.size}"
  checkTarget cx b n (arm.binds.zip tys) (S ++ pickVars arm.binds give) known arm.target

/-- Each tag in `tags` has exactly one arm, and every arm has one of them. -/
def checkCover (w : Where) (tags : Array String) (arms : Array Arm) : CheckM Unit := do
  forIdx tags.size fun k =>
    let tag := tags[k]?.getD ""
    req ((arms.filter (·.tag == tag)).size == 1) w .inv1 "arm-cover"
      fun _ => s!"answer {tag} needs exactly one arm"
  forIdx arms.size fun j =>
    let tag := (arms[j]?.getD default).tag
    req (tags.contains tag) w .inv1 "arm-extra" fun _ => s!"no answer {tag}"

def exitTys (cx : Ctx) (c : Contract) : ExitKind → Array TyId
  | .ok => c.outputs
  | .fault => #[cx.faultTy]
  | .stop => #[cx.reasonTy]

/-- The payload positions of exit `k` that hand a holding to the receiver. -/
def exitGive (cx : Ctx) (c : Contract) (k : ExitKind) : Array UInt32 := cx.p.ownPos (exitTys cx c k)

/-- Arguments a step lends, at positions `lent`, still have their holdings
after it takes those at its other positions, and so does what any argument
rests on. -/
def lentLive (cx : Ctx) (S : List VarId) (args : Array Atom) (lent : List Nat) : Bool :=
  (lent.all fun j => cx.live S (args[j]?.getD (.lit .none))) && args.all (cx.backed S)

def findArm (arms : Array Arm) (tag : String) : Option Arm := arms.find? (·.tag == tag)

def checkEdge (cx : Ctx) (b : Nat) (S : List VarId) (edge : Edge) (n : Nat) : CheckM Unit := do
  let w := cx.where_ b
  match edge with
  | .jump t => checkTarget cx b n #[] S (cx.facts b).toList t
  | .case a arms =>
    let .var x := a | fail w .subset "case-literal" fun _ => "case on a literal"
    req (cx.inScope b n x) w .inv1 "undefined" fun _ => s!"case on undefined {cx.varName x}"
    req (cx.live S (.var x) && cx.fresh b n (.var x)) w .inv2 "moved"
      fun _ => s!"case on {cx.varName x} after it moved or went stale"
    match cx.kind (cx.varTy x) with
    | .bool =>
      checkCover w #["false", "true"] arms
      forIdx arms.size fun j =>
        let arm := arms[j]?.getD default
        checkArm cx b n (refine S x arm.binds)
          ((cx.facts b).toList ++ if arm.tag == "true" then cx.armFact b n x else []) #[] #[] arm
    | .opt c =>
      checkCover w #["Empty", "Full"] arms
      forIdx arms.size fun j =>
        let arm := arms[j]?.getD default
        let tys := if arm.tag == "Full" then #[c] else #[]
        checkArm cx b n (refine S x arm.binds) (cx.facts b).toList tys #[] arm
    | .ctx =>
      checkCover w #["sync", "run"] arms
      forIdx arms.size fun j =>
        let arm := arms[j]?.getD default
        if arm.tag == "run" then checkArm cx b n S ((cx.facts b).toList ++ [isRunOf x]) #[cx.taskRefTy] #[] arm
        else checkArm cx b n S (cx.facts b).toList #[cx.intTy] #[] arm
    | _ => fail w .subset "case-type" fun _ => "case on a type other than bool, Empty+B or Ctx"
  | .call (.var _) _ _ _ => fail w .subset "call-value" fun _ => "call through a function value"
  | .call (.slot o) _ _ _ => fail w .subset "call-slot" fun _ => s!"dispatch {o.name}: calls through a slot are not implemented yet"
  | .call (.op o) args _ arms =>
    req o.args.isEmpty w .subset "static-args" fun _ => s!"{o.name}: static arguments"
    let some ce := cx.p.entries[o.ref.toNat]? | fail w .inv5 "no-entry" fun _ => s!"no entry {o.name}"
    let some c := cx.p.contractOf ce.name | fail w .inv5 "no-contract" fun _ => s!"no contract {o.name}"
    req (!c.final) w .inv5 "final-call" fun _ => s!"{o.name} is a final entry, not entered by call"
    req (cx.c.ctxs.all (c.ctxs.contains ·)) w .inv5 "ctx"
      fun _ => s!"{o.name} does not accept every execution context this entry runs in"
    req (args.size == c.inputs.size) w .inv1 "arity" fun _ => s!"{o.name} takes {c.inputs.size}"
    forIdx args.size fun j =>
      req (cx.inputOk b n (args[j]?.getD (.lit .none)) (c.inputs[j]?.getD noRef)) w .inv1 "operand"
        fun _ => s!"argument {j} to {o.name}"
    req (args.all cx.stable) w .inv3 "yield" fun _ => s!"{o.name} gets a borrow read from a slot across the call"
    req ((cx.p.callPresOf c).all fun pr => cx.knows b [] (pr.inst args)) w .inv4 "pre"
      fun _ => s!"{o.name} is called where the call's precondition is not known"
    let some S' := takeAll S (picks args (cx.p.ownPos c.inputs)) | fail w .inv2 "take-unheld" fun _ => s!"{o.name} takes a holding not held"
    req (lentLive cx S' args ((List.range args.size).filter fun j => cx.p.isBorrow (c.inputs[j]?.getD noRef)))
      w .inv2 "moved" fun _ => s!"{o.name} is lent a value, or given one that rests on it, after it moved"
    -- A sync context never stops (§8.2.3 point 5): a caller that runs only in
    -- sync(i) takes no stop arm, and the stop arm learns that this run is run(t).
    let needs := c.exits.filter fun x => x.kind != .stop || cx.c.ctxs.contains .run
    let ran := (args.toList.zip c.inputs.toList).filterMap fun
      | (.var y, t) => if cx.kind t == .ctx then some (isRunOf y) else none
      | _ => none
    checkCover w (needs.map (·.kind.tag)) (arms.filter fun a => needs.any (·.kind.tag == a.tag))
    forIdx arms.size fun j =>
      let tag := (arms[j]?.map (·.tag)).getD ""
      req (c.exits.any (·.kind.tag == tag) && (arms.filter (·.tag == tag)).size == 1) w .inv1 "arm-extra"
        fun _ => s!"no answer {tag}, or two arms for it"
    forIdx c.exits.size fun k =>
      let x := c.exits[k]?.getD default
      match findArm arms x.kind.tag with
      | some arm =>
        checkArm cx b n S' (cx.kept b ++ if x.kind == .stop then ran else []) (exitTys cx c x.kind)
          (exitGive cx c x.kind) arm
      | none => .ok ()
  | .ask o args _ arms =>
    req o.args.isEmpty w .subset "static-args" fun _ => s!"{o.name}: static arguments"
    let some r := cx.p.requests[o.ref.toNat]? | fail w .inv1 "unknown-op" fun _ => s!"no request {o.name}"
    req (args.size == r.params.size) w .inv1 "arity" fun _ => s!"{o.name} takes {r.params.size}"
    forIdx args.size fun j => do
      let a := args[j]?.getD (.lit .none)
      let t := r.params[j]?.getD noRef
      req (if r.borrows.contains (UInt32.ofNat j) then cx.lendOk b n a t else cx.atomOk b n #[] a t) w .inv1
        "operand" fun _ => s!"argument {j} to {o.name}"
      req (cx.fresh b n a && (!r.yields || cx.stable a)) w .inv3 "yield"
        fun _ => s!"argument {j} to {o.name} is a borrow read from a slot, gone stale or kept across a yield"
    req (r.pres.all fun pr => cx.knows b [] (pr.inst args)) w .inv4 "pre"
      fun _ => s!"{o.name} is asked where its precondition is not known"
    let some S' := takeAll S (picks args r.take) | fail w .inv2 "take-unheld" fun _ => s!"{o.name} takes a holding not held"
    req (lentLive cx S' args (r.borrows.toList.map (·.toNat))) w .inv2 "moved"
      fun _ => s!"{o.name} is lent a value, or given one that rests on it, after it moved"
    checkCover w (r.replies.map (·.tag)) arms
    forIdx r.replies.size fun k =>
      let y := r.replies[k]?.getD default
      match findArm arms y.tag with
      | some arm => checkArm cx b n S' (cx.kept b) y.payload (cx.p.ownPos y.payload) arm
      | none => fail w .inv1 "arm-cover" fun _ => s!"no arm {y.tag}"
  | .park a z t1 r t2 t3 =>
    let .var q := a | fail w .subset "park-literal" fun _ => "park on a literal"
    req (cx.inScope b n q) w .inv1 "undefined" fun _ => s!"park on undefined {cx.varName q}"
    let .ticket ta := cx.kind (cx.varTy q) | fail w .inv1 "ticket" fun _ => "park needs a Ticket[B]"
    req (cx.inRun b) w .inv5 "sync" fun _ => "park where the context may be sync(i), which never waits"
    req cx.c.final w .inv5 "park" fun _ => "park outside a task body: only the task's own frame sleeps"
    checkArm cx b n S (cx.kept b) #[ta] #[] { tag := "resume", binds := #[z], target := t1 }
    checkArm cx b n S (cx.kept b) #[cx.reasonTy] #[] { tag := "stop", binds := #[r], target := t2 }
    match t3, cx.p.callPres with
    | some t3, _ :: _ => checkArm cx b n S (cx.kept b) #[] #[] { tag := "deep", binds := #[], target := t3 }
    | none, [] => pure ()
    | _, _ => fail w .inv1 "arm-cover" fun _ => "park has a deep arm exactly where the call key has a precondition"
  | .endOk vals hand =>
    let some x := cx.c.exits.find? (·.kind == .ok) | fail w .inv5 "exit" fun _ => "the contract has no ok exit"
    req (vals.size == cx.c.outputs.size) w .inv1 "arity" fun _ => s!"ok gives {cx.c.outputs.size}"
    forIdx vals.size fun j =>
      req (cx.atomOk b n #[] (vals[j]?.getD (.lit .none)) (cx.c.outputs[j]?.getD noRef)) w .inv1 "operand"
        fun _ => s!"result {j}"
    req (cx.c.final || hand.isEmpty) w .inv5 "hand" fun _ => "only a final exit hands holdings to the finisher"
    match takeAll S (picks vals (exitGive cx cx.c x.kind)) with
    | some rest => req (rest.isPerm hand.toList) w .inv2 "leak" fun _ => "holdings left at the ok exit differ from its hand list"
    | none => fail w .inv2 "give-unheld" fun _ => "the ok exit gives a holding not held"
  | .endFault a hand =>
    req (cx.c.exits.any (·.kind == .fault)) w .inv5 "exit" fun _ => "the contract has no fault exit"
    req (cx.atomKindOk b n a .fault) w .inv1 "operand" fun _ => "fault gives a Fault"
    req (cx.c.final || hand.isEmpty) w .inv5 "hand" fun _ => "only a final exit hands holdings to the finisher"
    req (S.isPerm hand.toList) w .inv2 "leak" fun _ => "holdings left at the fault exit differ from its hand list"
  | .endStop a hand =>
    req (cx.c.exits.any (·.kind == .stop)) w .inv5 "exit" fun _ => "the contract has no stop exit"
    req (cx.atomKindOk b n a .reason) w .inv1 "operand" fun _ => "stop gives a Reason"
    req (cx.inRun b) w .inv5 "sync" fun _ => "end stop where the context may be sync(i), which never stops"
    req (cx.c.final || hand.isEmpty) w .inv5 "hand" fun _ => "only a final exit hands holdings to the finisher"
    req (S.isPerm hand.toList) w .inv2 "leak" fun _ => "holdings left at the stop exit differ from its hand list"

/-- Statements from position `i`, then the edge. -/
def checkFrom (cx : Ctx) (b : Nat) (blk : Block) (i : Nat) (S : List VarId) : CheckM Unit :=
  if i < blk.stmts.size then
    match checkStmt cx b i S (blk.stmts[i]?.getD default) with
    | .ok S' => checkFrom cx b blk (i + 1) S'
    | .error v => .error v
  else checkEdge cx b S blk.edge blk.stmts.size
  termination_by blk.stmts.size - i

def checkBlock (cx : Ctx) (b : Nat) : CheckM Unit := do
  let w := cx.where_ b
  let blk := cx.e.blocks[b]?.getD default
  req blk.contract.borrows.isEmpty w .subset "contract" fun _ => "borrows in a block contract"
  req (b != 0 || blk.contract.uses.isEmpty) w .inv1 "carried" fun _ => "the first block carries nothing over"
  req (b != 0 || blk.contract.facts.isEmpty) w .inv1 "first-facts" fun _ => "the first block needs no facts"
  forIdx blk.contract.facts.size fun k =>
    req ((blk.contract.facts[k]?.getD default).args.all fun
      | .var x => cx.inScope b 0 x
      | .lit _ => true
      | .read s _ ls => ((cx.p.storageNamed s).map (·.access == .read)).getD false && ls.all fun
        | .var x => cx.inScope b 0 x
        | .lit _ => true) w .inv1 "contract-scope"
      fun _ => s!"contract fact {k} is not defined on arrival, or reads a family that is not read-only"
  forIdx blk.contract.uses.size fun k =>
    let x := blk.contract.uses[k]?.getD 0
    req (match siteOf cx.ds x with
      | .param d _ | .stmt d _ => d != b
      | _ => false) w .inv1 "carried" fun _ => s!"{cx.varName x} is not defined in another block"
  forIdx blk.params.size fun k =>
    req (cx.p.subsetTy ((blk.params[k]?.map (·.2)).getD noRef)) w .subset "type"
      fun _ => s!"parameter {k}: type outside the subset"
  checkFrom cx b blk 0 (cx.blockHolds blk)

/-! ## Tables -/

/-- Every definition site is the one recorded: no variable is defined twice. -/
def validateSites (cx : Ctx) : CheckM Unit :=
  forIdx cx.e.blocks.size fun b => do
    let blk := cx.e.blocks[b]?.getD default
    let w := cx.where_ b
    let dup := fun (x : VarId) (_ : Unit) => s!"{cx.e.vars[x.toNat]?.getD "?"} is defined more than once"
    forIdx blk.params.size fun k =>
      let x := (blk.params[k]?.map (·.1)).getD 0
      req (siteOf cx.ds x == .param b k) w .inv1 "redefined" (dup x)
    forIdx blk.stmts.size fun i =>
      let x := (blk.stmts[i]?.map Stmt.dst).getD 0
      req (siteOf cx.ds x == .stmt b i) w .inv1 "redefined" (dup x)
    let arms := blk.edge.armBinds
    forIdx arms.size fun j =>
      let bs := arms[j]?.getD #[]
      forIdx bs.size fun k =>
        let x := bs[k]?.getD 0
        req (siteOf cx.ds x == .arm b j k) w .inv1 "redefined" (dup x)

/-- Every recorded site defines its variable. -/
def validateSitesBack (cx : Ctx) : CheckM Unit :=
  forIdx cx.ds.size fun x =>
    let v := UInt32.ofNat x
    let real := match cx.ds[x]?.getD .none with
      | .none => true
      | .param b k => ((cx.e.blocks[b]?).bind (·.params[k]?) |>.map (·.1 == v)).getD false
      | .stmt b i => ((cx.e.blocks[b]?).bind (·.stmts[i]?) |>.map (·.dst == v)).getD false
      | .arm b j k =>
        ((cx.e.blocks[b]?).bind (fun blk => (blk.edge.armBinds[j]?).bind (·[k]?)) |>.map (· == v)).getD false
    req real { entry := cx.e.name } .inv1 "vars" fun _ => s!"variable {x}"

def validatePos (w : Where) (code : String) (pos : Array UInt32) (size : Nat) : CheckM Unit :=
  forIdx pos.size fun k =>
    req ((pos[k]?.map (fun i => decide (i.toNat < size))).getD false) w .sigma code
      fun _ => s!"position {k} out of range"

def checkContract (p : Program) (c : Contract) : CheckM Unit := do
  let w : Where := { entry := c.name }
  req (c.typeParams.isEmpty && c.pres.isEmpty) w .subset "contract" fun _ => "type parameters or preconditions"
  req ((c.inputs ++ c.outputs).all p.subsetTy) w .subset "type" fun _ => "contract type outside the subset"
  -- An input may be borrowed (`&A`); nothing else in a contract is a borrow. A
  -- result is no `Unowned` either: the caller would not know what it rests on.
  req (c.inputs.all (fun t => p.isBorrow t || !p.borrowish t) && c.outputs.all (!p.lent ·)) w .sigma
    "borrow" fun _ => "only an input is borrowed, and only as &A, and no result is an Unowned"

/-- The Σ⑤ marks a Core-E program reads: an error reply carries one `Fault`
and a stop reply one `Reason`, neither handing over holdings; a release
request takes its one parameter, of a class, and has one plain reply. A
release request and one that raises an error need no check first: cleanup and
a failed check ask them as they are. -/
def checkMarks (p : Program) : CheckM Unit :=
  forIdx p.requests.size fun k => do
    let r := p.requests[k]?.getD default
    let w : Where := { entry := r.name }
    forIdx r.replies.size fun j => do
      let y := r.replies[j]?.getD default
      let want : Option Kind := match y.kind with
        | .normal => none
        | .fault => some .fault
        | .stop => some .reason
      req (want.all fun t => y.payload.map p.kindOf == #[t]) w .sigma "reply-kind"
        fun _ => s!"reply {y.tag}: an error carries one Fault and a stop one Reason"
    if r.releases then
      let cls := r.params[0]?.getD noRef
      req (r.params.size == 1 && r.take == #[0] && (p.kindOf cls).isCls && r.replies.size == 1 &&
          r.replies.all (fun y => y.payload.isEmpty && y.kind == .normal) && r.pres.isEmpty) w .sigma "release"
        fun _ => "a release request takes one class value, has one reply without payload and no precondition"
    if r.fails.isSome then
      req (r.params.map p.kindOf == #[.site] && r.take.isEmpty && r.replies.size == 1 &&
          r.replies.all (fun y => y.payload.map p.kindOf == #[.fault] && y.kind == .fault) && r.pres.isEmpty)
        w .sigma "fails" fun _ => "a request that raises an error takes its site, has one error reply and no precondition"

/-- An operand or literal of a precondition gives a `k`. -/
def Program.pargOk (p : Program) (tys : Array TyId) (k : Kind) : PArg → Bool
  | .arg i => (tys[i]?.map fun t => p.kindOf t == k).getD false
  | .lit l => l.fits k

/-- A leaf of a precondition gives a `k`: an operand, a literal, or a read of
a read-only family on operands or literals. -/
def Program.leafOk (p : Program) (tys : Array TyId) (k : Kind) : PLeaf → Bool
  | .val a => p.pargOk tys k a
  | .read s _ ls =>
    match p.storageNamed s with
    | some st =>
      st.access == .read && p.kindOf st.content == k && ls.length == st.locators.size &&
        (ls.zip st.locators.toList).all fun (a, t) => p.pargOk tys (p.kindOf t) a
    | none => false

/-- Precondition `pr` of an op whose operands have types `tys` is a `bool`
term: a check primitive on leaves, or one `bool` leaf. -/
def Program.preOk (p : Program) (tys : Array TyId) (pr : Pre) : Bool :=
  if pr.check.isEmpty then (match pr.args with
    | [l] => p.leafOk tys .bool l
    | _ => false)
  else match Prim.byName pr.check with
    | some q =>
      q.sig.res == .bool && q.sig.args.length == pr.args.length &&
        (q.sig.args.zip pr.args).all fun (k, l) => p.leafOk tys k l
    | none => false

/-- The type names that no declaration may take: the language's types that
have none (§2.6.1) and the internal ones (`TyNode`). -/
def builtinTyNames : List String :=
  ["int", "bool", "Fault", "Reason", "Site", "Ctx", "Ticket", "Type", "Unowned", "Seg",
   "float", "String", "StringName", "NodePath", "RID", "Variant", "Callable", "Signal", "Array", "Dictionary",
   "Vector2", "Vector2i", "Vector3", "Vector3i", "Vector4", "Vector4i", "Rect2", "Rect2i", "Transform2D",
   "Transform3D", "Plane", "Quaternion", "AABB", "Basis", "Projection", "Color",
   "PackedByteArray", "PackedInt32Array", "PackedInt64Array", "PackedFloat32Array", "PackedFloat64Array",
   "PackedStringArray", "PackedVector2Array", "PackedVector3Array", "PackedVector4Array", "PackedColorArray"]

/-- The first row or mark of `p` that the checker, the lowering and the
semantics do not take yet. A type they do not take is refused where it is
used (`subsetTy`), an operation where it stands. -/
def Program.pending (p : Program) : Option String :=
  let marks (what name : String) (absent : Bool) : List String := if absent then [] else [s!"{what} {name}"]
  let reads (name : String) (pres : List Pre) : List String :=
    marks "type arguments of a read in a precondition of" name (pres.all (·.args.all fun
      | .read _ ts _ => ts.isEmpty
      | .val _ => true))
  (p.units.toList.map (s!"unit {·.name}") ++ p.prims.toList.map (s!"prim {·.name}") ++
    p.insts.toList.map (s!"inst {·.name}") ++ p.impls.toList.map (fun i => s!"impl {i.owner}: {i.key}") ++
    p.typeDecls.toList.flatMap (fun
      | .cls n _ _ _ baseArgs ifaces =>
        marks "the base class's type arguments of" n baseArgs.isEmpty ++ marks "the interfaces of" n ifaces.isEmpty
      | .iface n .. => [s!"interface {n}"]
      | .enum n .. => [s!"enum {n}"]
      | .data .. => []) ++
    p.storages.toList.flatMap (fun s =>
      marks "the type arguments of storage" s.name s.targs.isEmpty ++
        marks "the write preconditions of storage" s.name s.wpres.isEmpty ++ reads s.name s.pres) ++
    p.requests.toList.flatMap (fun r =>
      marks "the type arguments of request" r.name r.targs.isEmpty ++ marks "the entry entered by" r.name r.enters.isNone ++
        reads r.name r.pres) ++ reads "call direct" p.callPres ++
    p.contracts.toList.flatMap fun c => marks "slot" c.name (!c.slot)).head?

/-! ## Tables -/

/-- The tables of `p` whose rows a 32-bit word numbers, with their sizes: the
type table (`TyId`), Σ's storage families, requests and the entries (`OpRef.ref`,
and a slot's key in the store), Σ① (Core-E's `direct`), each entry's variables
(`VarId`) and blocks (`BlockId`), and the lists that `UInt32` positions index:
a request's parameters (`take`, `borrows`), a reply's payload and a contract's
inputs and outputs (`Program.ownPos`). The executor numbers them in 32-bit
words too, with `0xFFFFFFFF` for none (src/exec/code.h and exec.h on
rebuild-0.6). -/
def Program.tableSizes (p : Program) : List (String × Nat) :=
  [("the type table", p.types.size), ("Σ①", p.contracts.size), ("Σ③", p.storages.size),
    ("Σ⑤", p.requests.size), ("the entries", p.entries.size)] ++
  p.requests.toList.flatMap (fun r => (s!"the parameters of {r.name}", r.params.size) ::
    r.replies.toList.map fun y => (s!"the payload of {r.name} {y.tag}", y.payload.size)) ++
  p.contracts.toList.flatMap (fun c =>
    [(s!"the inputs of {c.name}", c.inputs.size), (s!"the outputs of {c.name}", c.outputs.size)]) ++
  p.entries.toList.flatMap fun e =>
    [(s!"the variables of {e.name}", e.vars.size), (s!"the blocks of {e.name}", e.blocks.size)]

/-- A table of `p` with `bound` rows or more. Admission takes `noRef` for
`bound`, so that a row's number converts to `UInt32` and back unchanged and
is never `noRef`. -/
def Program.oversized (p : Program) (bound : Nat) : Option String :=
  (p.tableSizes.find? (bound ≤ ·.2)).map (·.1)

/-- The first key `ks` lists twice. -/
def firstDup {α : Type} [BEq α] : List α → Option α
  | [] => none
  | k :: ks => if ks.contains k then some k else firstDup ks

/-- No key of `table` names two rows. -/
def reqKeys {α : Type} [BEq α] (w : Where) (table : String) (name : α → String) (ks : List α) : CheckM Unit :=
  match firstDup ks with
  | some k => fail w .sigma "unique" fun _ => s!"{name k} is listed twice in {table}"
  | none => .ok ()

/-- Each key a lookup reads names one row of its table (§8.2.2). Types are
hash-consed, so the type table lists a type once; the named types, the builtin
ones included, Σ①, Σ③, Σ⑤ and the entries go by name, a request's replies by
tag, a contract's exits by kind; one request at most releases a given class
(`EProgram.releaseOf`) or raises a given program error (`EProgram.failOf`).
The builtin primitives Σ④ are distinct by definition. -/
def checkKeys (p : Program) : CheckM Unit := do
  reqKeys {} "the type table" (fun _ => "a type") p.types.toList
  reqKeys {} "the type names, builtin ones included" id (builtinTyNames ++ p.typeDecls.toList.map TypeDecl.name)
  reqKeys {} "Σ①" id (p.contracts.toList.map (·.name))
  reqKeys {} "Σ③" (·.1) (p.storages.toList.map fun s => (s.name, s.targs))
  reqKeys {} "Σ⑤" (·.1) (p.requests.toList.map fun r => (r.name, r.targs))
  reqKeys {} "the entries" id (p.entries.toList.map (·.name))
  reqKeys {} "the release requests" id
    (p.requests.toList.filterMap fun r => if r.releases then r.params[0]?.bind p.className else none)
  reqKeys {} "the requests that raise an error" id (p.requests.toList.filterMap (·.fails))
  forIdx p.requests.size fun k =>
    let r := p.requests[k]?.getD default
    reqKeys { entry := r.name } "its replies" (s!"reply {·}") (r.replies.toList.map (·.tag))
  forIdx p.contracts.size fun k =>
    let c := p.contracts[k]?.getD default
    reqKeys { entry := c.name } "its exits" ExitKind.tag (c.exits.toList.map (·.kind))

/-- The types a type node is built from. -/
def TyNode.parts : TyNode → List TyId
  | .named _ args => args.toList
  | .option a | .emptyPlus a | .borrow a | .exist _ a => [a]
  | .tuple es => es.toList
  | .record fs => fs.toList.map (·.2)
  | .sum arms => arms.toList.flatMap (·.2.toList.map (·.2))
  | .func ps _ rest res => ps.toList ++ rest.toList ++ [res]

/-- A type that carries no holding has no part that carries one, so what a part
has to release is not lost in a value of the type (`Program.owns`). And
neither a borrow nor `Ctx` is part of a value. -/
def checkTypes (p : Program) : CheckM Unit :=
  forIdx p.types.size fun k => do
    let t := UInt32.ofNat k
    let parts := (p.kindOf t).parts
    req (p.owns t || !parts.any p.owns) {} .sigma "owns" fun _ => s!"type {k} carries no holding, but a part of it does"
    req (parts.all (p.partOk (p.kindOf t))) {} .sigma "part" fun _ => s!"type {k} has Ctx, a slot's content or a borrow as a part"
    req (match p.kindOf t with
      | .unowned c => (p.kindOf c).isCls && p.owns c
      | _ => true) {} .sigma "unowned" fun _ => s!"type {k} is Unowned of a type that is no class or carries no holding"

/-- The classes and their bases. -/
def checkClasses (p : Program) : CheckM Unit := do
  -- A task is no object: `Task` has no base class, no class derives from it, and
  -- its values carry no binding.
  req (!p.classBound "Task" && (p.baseOf "Task").isNone) {} .sigma "bound" fun _ => "Task is bound or has a base class"
  forIdx p.typeDecls.size fun k =>
    match p.typeDecls[k]?.getD default with
    | .cls n (some b) _ bd .. => do
      req (p.isClass b && b != "Task" && (p.chain n).eraseDups.length == (p.chain n).length) { entry := n } .sigma "base"
        fun _ => s!"the base class {b} is not a class, or the bases form a cycle"
      -- A class whose values carry no binding derives from no class whose values do (§8.2.2).
      req (bd || !p.classBound b) { entry := n } .sigma "bound"
        fun _ => s!"the base class {b} is bound and {n} is not"
    | _ => .ok ()

def checkStorages (p : Program) : CheckM Unit :=
  forIdx p.storages.size fun k => do
    let st := p.storages[k]?.getD default
    req (st.locators.all (fun t => p.subsetTy t && !p.borrowish t) && (p.kindOf st.content).isBase)
      { entry := st.name } .subset "storage"
      fun _ => "storage type outside the subset"
    req (st.pres.all (p.preOk st.locators)) { entry := st.name } .sigma "pre"
      fun _ => "a precondition is a bool term on the locators and reads of read-only families"

def checkRequests (p : Program) : CheckM Unit :=
  forIdx p.requests.size fun k => do
    let r := p.requests[k]?.getD default
    let w : Where := { entry := r.name }
    req (r.params.all fun t => p.subsetTy t && !p.borrowish t) w .subset "request"
      fun _ => "request outside the subset"
    req (r.pres.all (p.preOk r.params)) w .sigma "pre"
      fun _ => "a precondition is a bool term on the arguments and reads of read-only families"
    validatePos w "take" r.take r.params.size
    validatePos w "borrow" r.borrows r.params.size
    -- Σ⑤ marks each argument whose type carries a holding as taken or borrowed,
    -- and takes only such an argument; it may also borrow an object whose
    -- reference holds nothing, an `Unowned` too.
    forIdx r.params.size fun j => do
      let t := r.params[j]?.getD noRef
      let taken := r.take.contains (UInt32.ofNat j)
      let lent := r.borrows.contains (UInt32.ofNat j)
      let object := match p.kindOf t with
        | .cls _ | .unowned _ => true
        | _ => false
      req (if p.owns t then taken != lent else !taken && (!lent || object)) w .sigma "take"
        fun _ => s!"argument {j}: a holding is taken or borrowed, and only a holding is taken"
    forIdx r.replies.size fun j => do
      let y := r.replies[j]?.getD default
      req (y.payload.all fun t => p.subsetTy t && !p.borrowish t) w .subset "request"
        fun _ => "reply type outside the subset"

/-- Σ tables the subset reads. -/
def checkSigma (p : Program) : CheckM Unit := do
  req p.pending.isNone {} .subset "pending" fun _ => s!"{p.pending.getD ""}: not implemented yet"
  req (p.oversized noRef.toNat).isNone {} .sigma "size"
    fun _ => s!"{(p.oversized noRef.toNat).getD ""} has more rows than a 32-bit word numbers"
  checkKeys p
  -- A run's `Ctx` values all come through entry inputs, so each is the run's
  -- context (§8.2.3 point 5): `Ctx` is no part of another type (so no value
  -- holds one inside it, and no resume gives one), and no slot or reply gives one.
  req (p.types.all (·.parts.all (p.kindOf · != .ctx)) && p.storages.all (p.kindOf ·.content != .ctx) &&
      p.requests.all (·.replies.all (·.payload.all (p.kindOf · != .ctx))))
    {} .sigma "ctx" fun _ => "Ctx is part of another type, or a slot or a reply gives one"
  checkTypes p
  checkClasses p
  checkStorages p
  checkRequests p
  req (p.callPres.length ≤ 1 && p.callPres.all (p.preOk #[])) { entry := "call direct" } .sigma "pre"
    fun _ => "the call key has at most one precondition, a bool term on reads of read-only families"
  forIdx p.contracts.size fun k => checkContract p (p.contracts[k]?.getD default)
  checkMarks p

/-- The entry against its contract λ, then every block. -/
def checkEntry (p : Program) (eid : Nat) : CheckM Unit := do
  let cx := ctxOf p eid
  let e := cx.e
  let w : Where := { entry := e.name }
  req (p.contractOf e.name).isSome w .inv1 "no-contract" fun _ => "no contract λ for this entry"
  req (e.typeParams.isEmpty && e.inputs == cx.c.inputs && e.outputs == cx.c.outputs) w .inv1 "signature"
    fun _ => "entry head differs from its contract"
  req (cx.ds.size == e.vars.size) w .inv1 "vars" fun _ => "variable table"
  req (decide (0 < e.blocks.size)) w .inv1 "blocks" fun _ => "the entry has no block"
  validateSites cx
  validateSitesBack cx
  let first := e.blocks[0]?.getD default
  req (first.params.map (·.2) == cx.c.inputs) (cx.where_ 0) .inv1 "first-block"
    fun _ => "first block parameters differ from the entry inputs"
  forIdx e.blocks.size fun b => checkBlock cx b

/-- Invariants 1 and 2 on the subset. -/
def check (p : Program) : CheckM Unit := do
  checkSigma p
  forIdx p.entries.size fun eid => checkEntry p eid

def notImplemented (r : Rule) : CheckM Unit :=
  fail {} r "not-implemented" fun _ => "this invariant is not checked yet"

def checkInv3 (_ : Program) : CheckM Unit := notImplemented .inv3
def checkInv4 (_ : Program) : CheckM Unit := notImplemented .inv4
def checkInv5 (_ : Program) : CheckM Unit := notImplemented .inv5

/-- Admission by all five invariants of §8.2.3. Fails until 3, 4 and 5 exist. -/
def admit (p : Program) : CheckM Unit := do
  check p
  checkInv3 p
  checkInv4 p
  checkInv5 p

end CoreK
