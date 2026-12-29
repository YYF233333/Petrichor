/-
Admission checker for Core-K (spec §8.2.3).

`check` decides whether a program may run. A program that passes never gets
stuck in the semantics, and each entry leaves with the holdings that its exit
says: theorem 1 (`CoreK.soundness`, `exits_clean`). Before the entries come Σ
and the program itself: each key of a table is there once (§8.2.2), and no table
has more rows than a 32-bit word numbers.

Subset: no type parameters, existentials or calls through function values, no calls of entries
that are not in the program, neither directly nor through a slot, no `Seg` or type
descriptions as operands. What is
outside is refused as `subset/...`. What a type is (`Kind`) and whether it
carries a holding (`owns`) are defined for all types.

The definition-site table the checker computes is validated by a separate
local check before use, so a wrong computation can only reject a program, never
admit one. Scope is local: a block sees its parameters, the variables its
contract carries over, and what it defines itself.

Who keeps each clause of §8.2.3. `rule/code` is a rule below. Theorem 2
(`CoreE.lowering_preserves`) speaks of what the lowering writes alone, so whoever
writes Core-K by hand sees to those clauses by themselves.

1. Definitions and blocks
   - Entry and definitions: `inv1/blocks`, `first-block`, `first-facts`,
     `carried`, `contract-scope`, `redefined`, `undefined`, and theorem 1. What a
     block holds follows from its types (`Ctx.blockHolds`). What a literal may
     stand for: `Lit.fits`.
   - A step and its arms: `inv1/unknown-op`, `static-args`, `arity`, `operand`,
     `result`, `read-only`, `arm-cover`, `arm-extra`, `payload-arity`, `ticket`.
     Every tag needs an arm: no evidence rules one out.
   - What each edge carries: `checkArm` and `checkTarget`, that is
     `inv2/edge-holds`, `inv1/edge-facts`, `inv3/escape`.
   - Jumps: `inv1/no-block`, `target-arity`, `target-type`, `carried`, and the
     three above. That `@loc` names the right place: tests only, since a site is
     one value in both semantics.
2. Holdings
   - Balance on every edge: `inv2/...`, `sigma/owns`, `take`, `part`, and theorem 1.
   - Out of the slot before the release: no form does otherwise, as only `swap`
     takes a value out of a slot, and a request takes a holding before it runs.
     That the binding is still there at the write: `inv4/pre`.
   - The order of releases: theorem 2.
   - A cleanup goes on where a release brings an error or a stop: it cannot, by
     `sigma/release`.
   - What the finisher gets: `inv2/leak`, `inv5/hand`. That it takes the child
     tasks first: the run time (§5.3.2).
3. Loans
   - One from a slot ends with the next `swap`, and with a step that may run
     other code: `inv3/yield`, `escape`, `inv2/moved`, and theorem 1 (`Stuck.dead`).
   - What a loan rests on stays: `inv2/moved`, `inv3/contract`, `escape`,
     `lender`, and theorem 1.
   - No loan through a `park`: `inv3/escape` for one from a slot. One of the
     caller's is not there, as a task borrows no input (`sigma/borrow`).
   - What an entry was lent stays until it returns: for a `call` `inv2/moved`,
     for a call from outside whoever calls (`Ready` in Statement.lean).
   - An `Unowned`, or an engine object that nothing keeps, is not used after it
     has gone: the preconditions in Σ, `rt.object_alive` and `rt.binding_live`.
     tests/core-e/alive.py goes over the rows of the library.
4. Facts
   - What a step may have undone is forgotten: `Ctx.kept`, `inv1/edge-facts`,
     `contract-scope`, and theorem 1. An answer guarantees nothing, since Σ has
     no place to say so, except that a stop arm knows that the run is `run(t)`.
   - Preconditions: `inv4/pre`, `inv1/domain`, and theorem 1 (`Stuck.badOp`).
   - Which error a false one raises, and that nothing is evaluated twice: theorem 2.
5. Exits, stops and depth
   - Calls: `inv5/no-entry`, `no-contract`, `no-slot`, `final-call`, `ctx`. That a request is
     what the host really does: src/ops/library.e and whoever implements its rows.
   - Dispatch: a caller goes by the slot alone (`checkCall`). That every entry in it does
     what the slot says: `sigma/slot`, `impl`, `dispatch`, `inv5/no-entry`, and theorem 1
     (`slot_enters`). That the binding holds: `inv4/pre`. That a row names the method that
     the source means, and that a class which overrides a method has a row for every slot it
     serves: whoever writes the rows, since a missed one finds the base class's entry.
   - Exits: `inv5/exit`, `hand`, `inv1/arity`, `operand`, `inv2/leak`.
   - A report comes after the tasks are closed: the run time (§4.1.3, §5.3.2).
   - The check for a stop: whoever writes the program. Theorem 2 gives it for the
     lowering (`CoreE.step_plan`).
   - `sync(i)` never stops: `inv5/sync`, `ctx`, `sigma/ctx`.
   - Depth: `inv4/pre`, for an entry whose contract says `delta 1`. That it says so
     is left to whoever writes the contract. The `deep` arm: `inv1/arm-cover`.
   - `park`: `inv5/park`, `sync`, `inv1/ticket`. That the ticket is of this wait and
     is taken once, and what the sleeping frame keeps: the run time.
-/
module

public import CoreK.Prims
public import Std.Data.HashSet.Lemmas

public section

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

def Kind.isCls : Kind → Bool
  | .cls _ => true
  | _ => false

/-- The types of which a value of the kind has values in it. -/
def Kind.parts : Kind → List TyId
  | .opt a | .seg a => [a]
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
    | some (.tuple as) => p.tyIdOf (.tuple (as.map go))
    | some (.record fs) => p.tyIdOf (.record (fs.map fun (x, a) => (x, go a)))
    | some (.sum arms role) => p.tyIdOf (.sum (arms.map fun (tag, fs) => (tag, fs.map fun (x, a) => (x, go a))) role)
    | some (.func as o rest r) => p.tyIdOf (.func (as.map go) o (rest.map go) (go r))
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

/-- The tags of a closed enum: of the cases with one number only the first, as
they are one value (§8.2.1). -/
def enumTags (cases : List (String × Int64)) : List (String × List TyId) :=
  (cases.foldl (init := []) fun seen a => if seen.any (·.2 == a.2) then seen else seen ++ [a]).map fun a => (a.1, [])

/-- The kind of the declared type `n[args]`. -/
def Program.declKind (p : Program) (n : String) (args : List TyId) : Kind :=
  (p.typeDecls.findSome? fun
    | .cls m _ ps .. | .iface m ps _ =>
      -- `Task` alone is the class whatever its arguments.
      if m == n && (args.isEmpty || ps.size == args.length) then some (.cls (p.classRef n)) else none
    | .enum m isOpen cases => if m == n && args.isEmpty then some (if isOpen then .enum else .sum (enumTags cases.toList))
      else none
    | .data m ps body =>
      if m == n && ps.size == args.length then
        let ty := p.subst ps.toList args p.types.size
        match p.types[body.toNat]? with
        | some (.record fs) => some (.ofProd (fs.toList.map (ty ·.2)))
        | some (.tuple as) => some (.ofProd (as.toList.map ty))
        | some (.sum arms .value) => some (.sum (arms.toList.map fun (tag, fs) => (tag, fs.toList.map (ty ·.2))))
        | _ => none
      else none).getD .other

/-- The kind of the named type `n[args]`. -/
def Program.namedKind (p : Program) (n : String) (args : List TyId) : Kind :=
  match n, args with
  | "Ticket", [a] => .ticket a
  | "Unowned", [a] => .unowned a
  | "Seg", [a] => .seg a
  | _, _ => match builtinKind n with
    | some k => if args.isEmpty || k == .handle || k == .type then k else .other
    | none => p.declKind n args

def Program.kindOf (p : Program) (t : TyId) : Kind :=
  match p.types[t.toNat]? with
  | some (.named n args) => p.namedKind n args.toList
  | some (.tuple es) => .ofProd es.toList
  | some (.record fs) => .ofProd (fs.toList.map (·.2))
  | some (.sum _ .context) => .ctx
  | some (.sum arms .storage) => .opt ((TyNode.sum arms .storage).stored?.getD noRef)
  | some (.sum arms .value) => .sum (arms.toList.map fun (tag, fs) => (tag, fs.toList.map (·.2)))
  | some (.func ..) => .handle
  | some (.borrow a) => .ref a
  | _ => .other

/-- The `T` of the type `Type[T]`. -/
def Program.described (p : Program) (t : TyId) : Option TyId :=
  match p.types[t.toNat]? with
  | some (.named "Type" args) => if args.size == 1 then args[0]? else none
  | _ => none

/-- `&A` of a value that stands for itself, or of an `Empty+B`. -/
def Program.isBorrow (p : Program) (t : TyId) : Bool :=
  match p.kindOf t with
  | .ref a => match p.kindOf a with
    | .ctx | .ticket _ | .ref _ | .unowned _ | .other => false
    | _ => true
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
no borrow but the one that a slot is read as. So whoever holds a value holds all
that its parts lead to, and an arm of a `case` can take over the parts' holdings.
A context is the exception this keeps out: its `run` arm lends the running task,
which the context does not hold. A new kind of type that lends something it does
not hold must be refused here as well. -/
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

/-- What class or interface `n` names above itself: its base class and the interfaces
that it lists, or the parents of an interface and `Object` (§2.6.2 point 2). -/
def Program.supers (p : Program) (n : String) : List String :=
  (p.typeDecls.findSome? fun
    | .cls m b _ _ _ is => if m == n then some (b.toList ++ is.toList.filterMap p.nameOf) else none
    | .iface m _ is => if m == n then some ("Object" :: is.toList.filterMap p.nameOf) else none
    | _ => none).getD []

/-- Class or interface `n` and all that stand above it. -/
def Program.above (p : Program) (n : String) : List String := go (p.typeDecls.size + 1) [n] []
where
  go : Nat → List String → List String → List String
    | 0, front, seen => seen ++ front
    | k + 1, front, seen =>
      let next := (front.flatMap p.supers).eraseDups.filter (!(seen ++ front).contains ·)
      if next.isEmpty then seen ++ front else go k next (seen ++ front)

/-- The nominal part of a class view, before checking arguments. -/
def Program.classBelow (p : Program) (a t : TyId) : Bool :=
  match p.className a, p.className t with
  | some m, some n => (p.above m).contains n
  | _, _ => false

/-- A reference that looks like the first may be seen as one that looks like the second:
an object with a binding may lose it, and a task stays one. -/
def Ref.viewOk : Ref → Ref → Bool
  | .task, .task | .bound, .bound | .bound, .object | .object, .object => true
  | _, _ => false

/-- Σ⑤ has a request that releases a holding of class `n`. -/
def Program.releases (p : Program) (n : String) : Bool :=
  p.requests.any fun r => r.releases && (r.params[0]?.bind p.nameOf) == some n

/-- A reference of class `n` carries a holding (§8.2.1): `n` is `Object`, whose
values may be of any class, or `n` or a base class is `RefCounted` or has a
request that releases it. One for `Object` speaks for `Object` alone. -/
def Program.classHolds (p : Program) (n : String) : Bool :=
  n == "Object" || (p.chain n).any fun m => m == "RefCounted" || (p.releases m && (m == n || m != "Object"))

/-- A value of type `t` carries a holding for what it is itself, not for a part
of it (§8.2.1). A type parameter, an existential and a type not taken yet
count, as anything may stand there. -/
def Program.ownLeaf (p : Program) (t : TyId) : Bool :=
  match p.kindOf t with
  | .cls .task | .text _ | .handle | .variant | .seg _ | .other => true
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

/-- The container that type `t` is, where its items are `Variant`s: `Array` and
`Array[Variant]` are one, and so are `Dictionary` and `Dictionary[Variant, Variant]`. -/
def Program.bareBox (p : Program) (t : TyId) : Option String :=
  match p.types[t.toNat]? with
  | some (.named n args) =>
    if (n == "Array" || n == "Dictionary") && args.all (p.types[·.toNat]? == some (.named "Variant" #[])) then some n else none
  | _ => none

/-- A value of type `t` stands for itself, and is no object and no context. -/
def Program.simple (p : Program) (t : TyId) : Bool :=
  match p.kindOf t with
  | .cls _ | .ctx | .opt _ | .ticket _ | .ref _ | .unowned _ | .other => false
  | _ => true

def covariantSum (n : String) : Bool := ["Option", "Result", "Settled"].contains n

/-- Inside a task or scene the result type can change without changing
the representation of the handle. A raw class forgets its arguments.
The admitted subset has no instantiated base classes (`pending`). -/
def Program.argView (p : Program) : Nat → TyId → TyId → Bool
  | 0, _, _ => false
  | k + 1, a, t =>
    a == t || match p.types[a.toNat]?, p.types[t.toNat]? with
    | some (.named m xs), some (.named n ys) =>
      if ys.isEmpty then p.classBelow a t
      else m == n && (covariantSum n || n == "Task" || n == "PackedScene") &&
        xs.toList.isEqv ys.toList (p.argView k)
    | _, _ => false

/-- A class view respects the arguments even when both names are identical. -/
def Program.sub (p : Program) (a t : TyId) : Bool :=
  p.classBelow a t && p.argView (p.types.size + 1) a t

/-- Only these named sums have covariant arguments (§2.6.2). Equal layouts
or equal constructor names do not make two declarations interchangeable. -/
def Program.covariant (p : Program) (a t : TyId) : Bool :=
  match p.types[a.toNat]?, p.types[t.toNat]? with
  | some (.named n _), some (.named m _) => n == m && covariantSum n
  | _, _ => false

/-- The calling shape of a function's parameters `ps`: minimum argument count, fixed parameter
types, and optional variadic tail element type (§8.2.1 point 3). -/
def Program.argShape (p : Program) (ps : Array TyId) : Nat × List TyId × Option TyId :=
  match ps.toList with
  | [t] => match p.types[t.toNat]? with
    | some (.sum arms .value) =>
      let arms := arms.toList.map fun (tag, fs) => (tag, fs.toList.map (·.2))
      let last := (arms.getLastD ("", [])).2
      let (fixed, rest) := match last.getLast? with
        | some s => match p.kindOf s with
          | .seg w => (last.dropLast, some w)
          | _ => (last, none)
        | none => (last, none)
      let least := fixed.length + 1 - arms.length
      let ok := (rest.isSome || arms.length > 1) && arms.length > 0 && arms.length ≤ fixed.length + 1 &&
        arms == ((List.range (fixed.length + 1)).drop least).map fun j =>
          let tail := if j == fixed.length then last.drop fixed.length else []
          (s!"A{j}", fixed.take j ++ tail)
      if ok then (least, fixed, rest) else (1, [t], none)
    | _ => (1, [t], none)
  | ts => (ts.length, ts, none)

/-- A function that takes all that one of type `t` does. The call regroups the arguments. -/
def Program.funcView (p : Program) (a t : TyId) : Bool :=
  match p.types[a.toNat]?, p.types[t.toNat]? with
  | some (.func ps o rest r), some (.func qs o' rest' u) =>
    if o == 0 && o' == 0 && rest.isNone && rest'.isNone && r == u then
      let (leastF, fixedF, restF) := p.argShape ps
      let (leastG, fixedG, restG) := p.argShape qs
      let bound := if restG.isSome then max fixedG.length fixedF.length + 1 else fixedG.length
      leastF ≤ leastG &&
        (restF.isSome || (restG.isNone && fixedG.length ≤ fixedF.length)) &&
        (List.range bound).all fun i => (fixedF[i]? <|> restF) == (fixedG[i]? <|> restG)
    else false
  | _, _ => false

/-- A view leaves each constructor and its holdings in place. Compare the
instantiated payloads, including the unchanged ones. The fuel bounds descent
through a type table that has not yet been admitted. -/
def Program.viewPart (p : Program) : Nat → TyId → TyId → Bool
  | 0, _, _ => false
  | k + 1, a, t =>
    a == t || (p.owns a == p.owns t &&
      (((p.bareBox a).isSome && p.bareBox a == p.bareBox t) ||
       (p.sub a t && p.kindOf a == p.kindOf t) ||
       (p.covariant a t && match p.kindOf a, p.kindOf t with
         | .sum xs, .sum ys => xs.isEqv ys fun x y => x.1 == y.1 && x.2.isEqv y.2 (p.viewPart k)
         | _, _ => false) ||
       p.funcView a t))

/-- Classes themselves have a separate view, which can discard a binding. -/
def Program.same (p : Program) (a t : TyId) : Bool :=
  p.simple a && p.simple t && p.viewPart (p.types.size + 1) a t

/-- A value of type `a`, only lent, can be seen as one of type `t`: it is one as it is, or an
object of a class below. -/
def Program.sameLent (p : Program) (a t : TyId) : Bool :=
  p.same a t || p.sub a t && (p.owns t || !p.owns a)

/-- The names of a product's items, in order. -/
def Program.fieldNames (p : Program) (t : TyId) : List String :=
  let record (t : TyId) : List String := match p.types[t.toNat]? with
    | some (.record fs) => fs.toList.map (·.1)
    | some (.tuple as) => (List.range as.size).map (s!"_{·}")
    | _ => []
  match p.types[t.toNat]? with
  | some (.named n _) => (p.typeDecls.findSome? fun
    | .data m _ body => if m == n then some (record body) else none
    | _ => none).getD []
  | _ => record t

/-- The Core-K operation `field.x`. -/
def fieldOp (x : String) : String := "field." ++ x

/-- What the operation `name` reads of a product of type `t`: the place of the
field, and its type. -/
def Program.fieldAt (p : Program) (t : TyId) (name : String) : Option (Nat × TyId) := do
  let .prod ts := p.kindOf t | none
  let k ← (p.fieldNames t).findIdx? (name == fieldOp ·)
  return (k, ← ts[k]?)

/-- The name of the Core-K operation that makes a value, of a sum with `tag`. -/
def makeName (tag : String) : String := if tag.isEmpty then "make" else "make." ++ tag

/-- What the operation `name` makes of `n` values as type `t`: the tag, and the
types of the values. -/
def Program.making (p : Program) (t : TyId) (name : String) (n : Nat) : Option (Option String × List TyId) :=
  match p.kindOf t with
  | .unit => if name == makeName "" then some (none, []) else none
  | .prod ts => if name == makeName "" then some (none, ts) else none
  | .seg w => if name == makeName "" then some (none, List.replicate n w) else none
  | .sum arms => do
    let (tag, _) ← arms.find? fun a => name == makeName a.1
    return (some tag, ← arms.lookup tag)
  | _ => none

/-- The tags of a `case` on a value of type `t`, each with the types of its
payload. The one of a product is `fields`. -/
def Program.armsOf (p : Program) (t : TyId) : Option (List (String × List TyId)) :=
  match p.kindOf t with
  | .bool => some [("false", []), ("true", [])]
  | .opt a => some [("Empty", []), ("Full", [a])]
  | .sum arms => some arms
  | .unit => some [("fields", [])]
  | .prod ts => some [("fields", ts)]
  | _ => none

/-- What a `case` on a value of type `t` takes apart, and whether the payload
takes over its holding. A value that is only lent lends its parts. -/
def Program.opened (p : Program) (t : TyId) : TyId × Bool :=
  match p.kindOf t with
  | .ref a => (a, false)
  | _ => (t, !p.lent t)

/-- What a part of type `t` is where the whole is only lent: a borrow, if the
type carries a holding. -/
def Program.lentTy (p : Program) (t : TyId) : TyId := if p.owns t then p.tyIdOf (.borrow t) else t

/-- The positions of `tys` whose type carries a holding: what an entry takes,
and what a reply or an `ok` exit hands over. -/
def Program.ownPos (p : Program) (tys : Array TyId) : Array UInt32 :=
  ((List.range tys.size).filter fun j => p.owns (tys[j]?.getD noRef)).toArray.map UInt32.ofNat

/-- Those of `as` whose type, at the same place of `tys`, carries a holding. -/
def Program.ownArgs {α : Type} (p : Program) (as : List α) (tys : List TyId) : List α :=
  (as.zip tys).filterMap fun (a, t) => if p.owns t then some a else none

/-- A type whose values stand for themselves: no borrow, no slot's content, no ticket. -/
def Program.plainTy (p : Program) (t : TyId) : Bool :=
  match p.kindOf t with
  | .opt _ | .ticket _ | .ref _ | .unowned _ | .other => false
  | _ => true

def Program.subsetTy (p : Program) (t : TyId) : Bool :=
  match p.kindOf t with
  | .opt a => p.plainTy a || p.isBorrow a
  | .ticket a => p.plainTy a
  | .ref _ => p.isBorrow t
  | .unowned a => (p.kindOf a).isCls
  | _ => p.plainTy t

/-- The first type id of kind `k`, or `noRef`. -/
def Program.findTy (p : Program) (k : Kind) : TyId :=
  match (List.range p.types.size).find? (fun i => p.kindOf (UInt32.ofNat i) == k) with
  | some i => UInt32.ofNat i
  | none => noRef

def Program.contractOf (p : Program) (name : String) : Option Contract :=
  p.contracts.find? (·.name == name)

/-- The primitive that the program lists, where `ref` of an `OpRef` is one. -/
def Program.rowAt (p : Program) (ref : UInt32) : Option PrimDecl :=
  if ref == noRef || ref.toNat < Prim.all.size then none else p.prims[ref.toNat - Prim.all.size]?

/-- The storage family `s` at the type arguments `ts`, and its index. -/
def Program.storageId? (p : Program) (s : String) (ts : Array TyId) : Option Nat :=
  p.storages.findIdx? fun st => st.name == s && st.targs == ts

def Program.storageNamed (p : Program) (s : String) (ts : Array TyId) : Option Storage :=
  (p.storageId? s ts).bind (p.storages[·]?)

/-- What a `call` by contract `c` needs first, in order: for a slot that the
receiver's binding holds, then the call key's checks, where a layer is counted (δ = 1). -/
def Program.callPresOf (p : Program) (c : Contract) : List Pre :=
  c.pres ++ if c.delta == some true then p.callPres else []

/-! ## Dispatch

A call through a slot goes by the slot's contract alone. The class of the receiver's
binding says which entry it enters, and `checkDispatch` has compared the two contracts. -/

/-- A slot that a call may go through. One with type parameters is not taken yet. -/
def Contract.isSlot (c : Contract) : Bool := c.slot && c.typeParams.isEmpty

/-- The class or interface of the receiver that `c` takes behind the context. A receiver
has a binding and carries no holding: where references of its class do, it is an `Unowned`. -/
def Program.receiver (p : Program) (c : Contract) : Option String :=
  match c.inputs[1]? with
  | some t => if p.kindOf (p.deref t) == .cls .bound && !p.owns t && !p.borrowish t then p.nameOf (p.deref t) else none
  | none => none

/-- The slots, each with the class or interface that it is seen through. -/
def Program.slots (p : Program) : List (Contract × String) :=
  p.contracts.toList.filterMap fun c => if c.isSlot then (p.receiver c).map (c, ·) else none

/-- The rows of class `n`, then those of its base classes, the nearest first. -/
def Program.rowsOf (p : Program) (n : String) : List Impl :=
  (p.chain n).flatMap fun c => p.impls.toList.filter (·.owner == c)

/-- The entry that the first of `rows` for `key` names. -/
def rowFor (rows : List Impl) (key : String) : Option String := (rows.find? (·.key == key)).map (·.entry)

/-- The name of the entry that implements slot `key` for the objects of class `n`: that
of the nearest row up the class's chain. -/
def Program.dispatchTo (p : Program) (n key : String) : Option String := rowFor (p.rowsOf n) key

/-- Each slot that is seen through class `n`, or what stands above it, has an entry for its objects. -/
def Program.filled (p : Program) (n : String) : Bool :=
  let above := p.above n
  let rows := p.rowsOf n
  p.slots.all fun (g, r) => !above.contains r || (rowFor rows g.name).isSome

/-- The key of the row that says where the objects of a class come from: the entry that
gives a new one its first values (§5.1.1). An abstract class has no such row, whether it
leaves a method open or not. -/
def attachKey : String := "class.attach"

/-- The key of the row for what an object does once, before its first `_ready` (§5.1.1): the
`@onready` variables of its class and of the bases. A class without such a row has that of
the nearest base. -/
def readyKey : String := "class.ready"

/-- The row is for a member of the class that the host may reach by name. -/
def Impl.isMember (i : Impl) : Bool := i.key.startsWith "extends."

/-- The row says what the host enters: once for each object, or for a member. -/
def Impl.isHost (i : Impl) : Bool := i.key == attachKey || i.key == readyKey || i.isMember

/-- The row gives a field of a struct its default (§5.1.2). -/
def Impl.isDefault (i : Impl) : Bool := i.key.startsWith "default."

/-- Class `n` has objects of its own. -/
def Program.hasObjects (p : Program) (n : String) : Bool := p.impls.any fun i => i.owner == n && i.key == attachKey

/-- The entry of name `n`, by its number. -/
def Program.entryId (p : Program) (n : String) : Option Nat := p.entries.findIdx? (·.name == n)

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

/-- Block `b` ends in a `case` on a `Ctx`, whose `run` arm lends the running
task for as long as the run lasts. -/
def Ctx.ctxCase (cx : Ctx) (b : Nat) : Bool :=
  match (cx.e.blocks[b]?).map (·.edge) with
  | some (Edge.case (Atom.var x) _) => cx.kind (cx.varTy x) == .ctx
  | _ => false

/-- The one variable that a `pure` statement makes its result of. -/
def Stmt.source : Stmt → Option VarId
  | .pure _ _ _ args => match args.toList with
    | [.var z] => some z
    | _ => none
  | _ => none

/-- The loan that the contract of `blk` names for its parameter `y`. -/
def Block.loan (blk : Block) (y : VarId) : Option Lender :=
  (blk.contract.borrows.find? (·.var == y)).map (·.lender)

/-- What a use of `x` rests on, where its value is only lent or an `Unowned`
(§8.2.3 point 3). A `view`, `borrow` or field of a held value rests on its
holding, and one of a lent value on what that rests on. A variable has one
definition, so this holds in every block. What a block's parameter rests on its
contract says; a borrow without an entry there is the caller's. An arm's payload
name has no type (`varTyAt`) and is only an argument of its arm: `argLender`.
`fuel` bounds the steps back. -/
def Ctx.lender (cx : Ctx) (x : VarId) : Option Lender := go (cx.ds.size + 1) x
where
  go : Nat → VarId → Option Lender
    | 0, _ => some .slot
    | fuel + 1, x =>
      if !cx.p.lent (cx.varTy x) then none else
      match siteOf cx.ds x with
      | .param b _ =>
        match (cx.e.blocks[b]?).bind (·.loan x) with
        | some l => some l
        | none => if cx.p.borrowish (cx.varTy x) then some .caller else none
      | .stmt b i =>
        match ((cx.e.blocks[b]?).bind (·.stmts[i]?)).bind Stmt.source with
        | some z => if cx.p.owns (cx.varTy z) then some (.held z) else go fuel z
        | none => some .slot
      | _ => some .slot

/-- What `a` rests on is still held. -/
def Ctx.backed (cx : Ctx) (S : List VarId) : Atom → Bool
  | .var x => match cx.lender x with
    | some (.held z) => S.contains z
    | _ => true
  | .lit _ => true

/-- A variable whose type carries a holding is used only while it has it,
that is, before it moves (§8.2.3 point 2), and one that rests on a holding
only while that is there. -/
def Ctx.live (cx : Ctx) (S : List VarId) (a : Atom) : Bool :=
  (match a with
    | .var x => !cx.p.owns (cx.varTy x) || S.contains x
    | .lit _ => true) && cx.backed S a

/-- A borrow read from a slot (by `load`, or a `case` on one), or a part of one.
Unlike a borrow of a held value or of an input, it is good only until the next
`swap` or yield (§8.2.3 point 3). -/
def Ctx.slotBorrow (cx : Ctx) (x : VarId) : Bool := cx.lender x == some .slot

/-- No `swap` among statements `lo` to `i - 1` of block `b`. -/
def Ctx.noSwap (cx : Ctx) (b lo i : Nat) : Bool :=
  let ss := ((cx.e.blocks[b]?).map (·.stmts)).getD #[]
  (List.range i).all fun k => k < lo || !(ss[k]? matches some (Stmt.swap ..))

/-- `a` at position `i` of block `b` is not a slot borrow gone stale: there was no
`swap` since the statement of this block that read it, or since the block was entered.
On the way into the block it was good (`slotReaches`). -/
def Ctx.fresh (cx : Ctx) (b i : Nat) : Atom → Bool
  | .var x => !cx.slotBorrow x || (match siteOf cx.ds x with
      | .param .. => cx.noSwap b 0 i
      | .stmt d j => cx.noSwap b (if d == b then j + 1 else 0) i
      | _ => false)
  | .lit _ => true

/-- `a` is no slot borrow: it may cross a yield. -/
def Ctx.stable (cx : Ctx) : Atom → Bool
  | .var x => !cx.slotBorrow x
  | .lit _ => true

/-- Atom that a target's parameter `y` stands for on this edge. -/
def substParam (params : Array (VarId × TyId)) (args : Array Atom) (y : VarId) : Atom :=
  match params.findIdx? (·.1 == y) with
  | some k => (args[k]?).getD (.var y)
  | none => .var y

/-- What the payload of an arm of block `b` rests on: that of a `case` on what the
scrutinee does, whose type says which part of it is lent, and that of an answer on
nothing, as Σ lets no reply, exit or ticket give a borrow. -/
def Ctx.payLender (cx : Ctx) (b : Nat) : Option Lender :=
  -- The `run` arm lends the running task for as long as the run lasts.
  if cx.ctxCase b then some .caller else
  match (cx.e.blocks[b]?).map (·.edge) with
  | some (Edge.case (Atom.var y) _) => cx.lender y
  | _ => none

/-- What argument `x` of a target of block `b` rests on. -/
def Ctx.argLender (cx : Ctx) (b : Nat) (x : VarId) : Option Lender :=
  match siteOf cx.ds x with
  | .arm .. => cx.payLender b
  | _ => cx.lender x

/-- Block `b` ends in a step that runs no other code and changes no slot. -/
def Ctx.quietEdge (cx : Ctx) (b : Nat) : Bool :=
  match (cx.e.blocks[b]?).map (·.edge) with
  | some (Edge.jump _) | some (Edge.case ..) => true
  | _ => false

/-- A borrow read from a slot reaches a target of block `b`, which has `n`
statements, as argument or carried variable `x`: no control is handed over on the way, and no `swap`
came since. `checkEdge` looks for that `swap` where `x` is of a `case`'s payload. -/
def Ctx.slotReaches (cx : Ctx) (b n : Nat) (x : VarId) : Bool :=
  cx.quietEdge b && (siteOf cx.ds x matches .arm .. || cx.fresh b n (.var x))

/-- Argument `j` of a target of block `b` may stand for parameter `j` of block
`tb`: what it rests on is there as long as the contract of `tb` says, or as the
entry runs. -/
def Ctx.lentTo (cx : Ctx) (b n : Nat) (tb : Block) (args : Array Atom) (j : Nat) : Bool :=
  match args[j]?.getD (.lit .none), tb.params[j]? with
  | .var x, some (y, t) => !cx.p.lent t || (match cx.argLender b x, tb.loan y with
      | some .slot, l => l == some .slot && cx.slotReaches b n x
      | some (.held z), some (.held h) => substParam tb.params args h == .var z
      | some (.held _), _ => false
      | _, _ => true)
  | _, _ => true

/-- Variable `x`, carried into block `tb`, number `t`, does not rest on a name that
the block gives to another value. It may rest on a holding that is gone: then no
use of it is live. The proof of theorem 1 needs this rule. No program is known that
only this one refuses: on every path from the start the name is defined before `x`,
so the block that defines it is entered before `x` is there to be carried. -/
def Ctx.lenderStays (cx : Ctx) (t : Nat) (tb : Block) (args : Array Atom) (x : VarId) : Bool :=
  match cx.lender x with
  | some (.held z) => (match siteOf cx.ds z with
    | .param d _ => d != t || substParam tb.params args z == .var z
    | .stmt d _ => d != t
    | _ => true)
  | _ => true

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
  match Fn.byName f.pred, f.args.toList.mapM CArg.litValue with
  | some q, some vs => q.run vs == some (.bool true)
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
    match cx.p.storageNamed s ts with
    | some st =>
      st.access == .read && cx.kind st.content == k && ls.size == st.locators.size &&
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
  else match Fn.byName f.pred with
    | some q =>
      q.res == .bool && q.args.length == f.args.size &&
        (List.range f.args.size).all fun j => cx.cargOk b i S (q.args.getD j .other) (f.args[j]?.getD default)
    | none => false

/-! ## Statements -/

/-- The locators of a slot, and the operands of a primitive that the program
lists, are borrowed for the step: each is of its type in `tys`, a borrow of it, or
for a slot an `Unowned` of it, and still usable. -/
def operandsOk (cx : Ctx) (b i : Nat) (S : List VarId) (w : Where) (name : String) (args : Array Atom)
    (tys : Array TyId) (slot : Bool) : CheckM Unit :=
  forIdx args.size fun j => do
    let a := args[j]?.getD (.lit .none)
    req (cx.lendOk b i a (tys[j]?.getD noRef) slot) w .inv1 "operand"
      fun _ => s!"statement {i}: operand {j} of {name}"
    req (cx.live S a && cx.fresh b i a) w .inv2 "moved"
      fun _ => s!"statement {i}: operand {j} of {name} is used after it moved or went stale"

def checkStmt (cx : Ctx) (b i : Nat) (S : List VarId) (s : Stmt) : CheckM (List VarId) := do
  let w := cx.where_ b
  req (cx.p.subsetTy s.ty) w .subset "type" fun _ => s!"statement {i}: type outside the subset"
  match s with
  | .pure x ty op args =>
    let arg := args[0]?.getD (.lit .none)
    -- What is lent of a lent value rests on what that does. `Ctx.lender` finds the
    -- same for both, unless the definitions refer to each other in a circle.
    req (!cx.p.lent ty || (match arg with
      | .var z => cx.p.owns (cx.varTy z) || cx.lender x == cx.lender z
      | .lit _ => true)) w .inv3 "lender" fun _ => s!"statement {i}: what is lent rests on itself"
    if let some q := cx.p.rowAt op.ref then
      req (op.args == q.targs) w .inv1 "static-args" fun _ => s!"{op.name}: the row has other type arguments"
      req (args.size == q.params.size) w .inv1 "arity" fun _ => s!"statement {i}: {op.name} arity"
      operandsOk cx b i S w op.name args q.params (slot := false)
      req (q.pres.all fun pr => cx.knows b [] (pr.inst args)) w .inv1 "domain"
        fun _ => s!"statement {i}: {op.name} runs where its precondition is not known"
      req (ty == q.result) w .inv1 "result" fun _ => s!"statement {i}: {op.name} result type"
      return S
    else if let some t := op.args[0]? then
      -- The product is lent, and so is a part that carries a holding.
      let some (_, a) := cx.p.fieldAt t op.name | fail w .inv1 "unknown-op" fun _ => s!"no {op.name} of that type"
      req (op.args.size == 1 && args.size == 1 && (match arg with
        | .var z => cx.inScope b i z && (cx.varTy z == t || cx.kind (cx.varTy z) == .ref t)
        | .lit _ => false) && ty == cx.p.lentTy a) w .inv1 "operand"
        fun _ => s!"statement {i}: {op.name} takes a value of its type, or a borrow of one"
      req (cx.live S arg && cx.fresh b i arg) w .inv2 "moved"
        fun _ => s!"statement {i}: {op.name} of a value after it moved or went stale"
      return S
    else if let some (_, tys) := cx.p.making ty op.name args.size then
      -- The holdings of the parts move into the value.
      req (op.args.isEmpty && args.size == tys.length) w .inv1 "arity" fun _ => s!"statement {i}: {op.name} arity"
      forIdx args.size fun j =>
        req (cx.atomOk b i #[] (args[j]?.getD (.lit .none)) (tys.getD j noRef)) w .inv1 "operand"
          fun _ => s!"statement {i}: part {j} of {op.name}"
      match takeAll S (cx.p.ownArgs args.toList tys) with
      | some S' => return if cx.p.owns ty then S' ++ [x] else S'
      | none => fail w .inv2 "take-unheld" fun _ => s!"statement {i}: {op.name} takes a holding not held"
    else match cx.kind ty, op.name with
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
    | .type, "type" =>
      req (op.args.isEmpty && args.isEmpty && (cx.p.described ty).isSome) w .inv1 "operand"
        fun _ => s!"statement {i}: type takes nothing and describes the T of its type Type[T]"
      return S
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
    | .ref a, "view" =>
      -- The same, only lent: the operand keeps its holding, and `x` rests on what the
      -- operand does (`Ctx.lender`).
      let arg := args[0]?.getD (.lit .none)
      req (args.size == 1 && cx.p.isBorrow ty && (match arg with
        | .var z => cx.inScope b i z && (match cx.kind (cx.varTy z) with
          | .ref u => cx.p.sameLent u a
          | _ => cx.p.sameLent (cx.varTy z) a)
        | .lit _ => false)) w .inv1 "operand"
        fun _ => s!"statement {i}: view lends a value of the type, or of a class below"
      req (cx.live S arg && cx.fresh b i arg) w .inv2 "moved"
        fun _ => s!"statement {i}: view uses a value after it moved or went stale"
      return S
    | _, "view" =>
      let arg := args[0]?.getD (.lit .none)
      req (args.size == 1 && (match arg with
        | .var z => cx.inScope b i z && cx.p.same (cx.varTy z) ty
        | .lit _ => false)) w .inv1 "operand"
        fun _ => s!"statement {i}: view takes a value that is one of the type as it is"
      req (cx.live S arg && cx.fresh b i arg) w .inv2 "moved"
        fun _ => s!"statement {i}: view uses a value after it moved or went stale"
      -- The operand's holding moves to the result.
      match arg with
      | .var z => return refine S z #[x]
      | .lit _ => return S
    | k, _ =>
      if op.name == "borrow" then
        req (op.args.isEmpty && args.size == 1 && (match arg with
          | .var z => cx.inScope b i z && (k == .ref (cx.varTy z) || cx.p.isBorrow ty && ty == cx.varTy z)
          | .lit _ => false)) w .inv1 "operand" fun _ => s!"statement {i}: borrow lends one variable"
        req (cx.live S arg && cx.fresh b i arg) w .inv2 "moved"
          fun _ => s!"statement {i}: borrow of a value after it moved or went stale"
        return S
      else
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
    req (op.args == st.targs) w .inv1 "static-args" fun _ => s!"{op.name}: the row has other type arguments"
    req (args.size == st.locators.size) w .inv1 "arity" fun _ => s!"statement {i}: {op.name} arity"
    operandsOk cx b i S w op.name args st.locators (slot := true)
    req (st.pres.all fun pr => cx.knows b [] (pr.inst args)) w .inv4 "pre"
      fun _ => s!"statement {i}: {op.name} runs where its precondition is not known"
    req (match cx.kind ty with
      | .opt r => if cx.p.owns st.content then cx.kind r == .ref st.content else r == st.content
      | _ => false) w .inv1 "result"
      fun _ => s!"statement {i}: load gives Empty+ of the content, borrowed where it carries a holding"
    return S
  | .swap x ty op args new =>
    let some st := cx.p.storages[op.ref.toNat]? | fail w .inv1 "unknown-op" fun _ => s!"no storage {op.name}"
    req (op.args == st.targs) w .inv1 "static-args" fun _ => s!"{op.name}: the row has other type arguments"
    req (args.size == st.locators.size) w .inv1 "arity" fun _ => s!"statement {i}: {op.name} arity"
    operandsOk cx b i S w op.name args st.locators (slot := true)
    req (st.writePres.all fun pr => cx.knows b [] (pr.inst args)) w .inv4 "pre"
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
    req (cx.lentTo b n tb t.args j) w .inv3 "escape"
      fun _ => s!"argument {j} to {tb.name} rests on a slot or a holding that the contract does not name, or on a slot that may have changed"
  forIdx tb.contract.uses.size fun j => do
    req (cx.inScope b n (tb.contract.uses[j]?.getD 0)) w .inv1 "carried"
      fun _ => s!"{tb.name} carries over {cx.varName (tb.contract.uses[j]?.getD 0)}, not available here"
    req (cx.stable (.var (tb.contract.uses[j]?.getD 0)) || cx.slotReaches b n (tb.contract.uses[j]?.getD 0)) w .inv3 "escape"
      fun _ => s!"{tb.name} carries over a borrow read from a slot, which has ended"
    req (cx.lenderStays t.block.toNat tb t.args (tb.contract.uses[j]?.getD 0)) w .inv3 "escape"
      fun _ => s!"{tb.name} carries over {cx.varName (tb.contract.uses[j]?.getD 0)}, and gives the name it rests on to another value"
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

/-- A `call` by contract `c`, of what the program names `name`: an entry's own contract,
or that of a slot, which says all that the caller needs of every entry in it. -/
def checkCall (cx : Ctx) (b : Nat) (S : List VarId) (n : Nat) (name : String) (c : Contract) (args : Array Atom)
    (arms : Array Arm) : CheckM Unit := do
  let w := cx.where_ b
  req c.typeParams.isEmpty w .inv5 "type-args" fun _ => s!"{name} is called without type arguments"
  req (!c.final) w .inv5 "final-call" fun _ => s!"{name} is a final entry, not entered by call"
  req (cx.c.ctxs.all (c.ctxs.contains ·)) w .inv5 "ctx"
    fun _ => s!"{name} does not accept every execution context this entry runs in"
  req (args.size == c.inputs.size) w .inv1 "arity" fun _ => s!"{name} takes {c.inputs.size}"
  forIdx args.size fun j =>
    req (cx.inputOk b n (args[j]?.getD (.lit .none)) (c.inputs[j]?.getD noRef)) w .inv1 "operand"
      fun _ => s!"argument {j} to {name}"
  req (args.all cx.stable) w .inv3 "yield" fun _ => s!"{name} gets a borrow read from a slot across the call"
  req ((cx.p.callPresOf c).all fun pr => cx.knows b [] (pr.inst args)) w .inv4 "pre"
    fun _ => s!"{name} is called where the call's precondition is not known"
  let some S' := takeAll S (picks args (cx.p.ownPos c.inputs)) | fail w .inv2 "take-unheld" fun _ => s!"{name} takes a holding not held"
  req (lentLive cx S' args ((List.range args.size).filter fun j => cx.p.isBorrow (c.inputs[j]?.getD noRef)))
    w .inv2 "moved" fun _ => s!"{name} is lent a value, or given one that rests on it, after it moved"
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
    | .ctx =>
      checkCover w #[ExecCtx.sync.tag, ExecCtx.run.tag] arms
      forIdx arms.size fun j =>
        let arm := arms[j]?.getD default
        if arm.tag == ExecCtx.run.tag then checkArm cx b n S ((cx.facts b).toList ++ [isRunOf x]) #[cx.taskRefTy] #[] arm
        else checkArm cx b n S (cx.facts b).toList #[cx.intTy] #[] arm
    | _ =>
      let (t, whole) := cx.p.opened (cx.varTy x)
      let some tags := cx.p.armsOf t | fail w .subset "case-type" fun _ => "case on a type without tags"
      checkCover w (tags.map (·.1)).toArray arms
      forIdx arms.size fun j =>
        let arm := arms[j]?.getD default
        let tys := (tags.lookup arm.tag).getD []
        checkArm cx b n (if whole then S.erase x ++ cx.p.ownArgs arm.binds.toList tys else S) (cx.facts b).toList
          (if whole then tys else tys.map cx.p.lentTy).toArray #[] arm
  | .call (.var _) _ _ _ => fail w .subset "call-value" fun _ => "call through a function value"
  | .call (.slot o) args _ arms =>
    req o.args.isEmpty w .subset "static-args" fun _ => s!"{o.name}: static arguments"
    let some c := cx.p.contracts[o.ref.toNat]? | fail w .inv5 "no-contract" fun _ => s!"no contract {o.name}"
    req (c.slot && c.name == o.name) w .inv5 "no-slot" fun _ => s!"{o.name} is no slot"
    checkCall cx b S n o.name c args arms
  | .call (.op o) args _ arms =>
    req o.args.isEmpty w .subset "static-args" fun _ => s!"{o.name}: static arguments"
    let some ce := cx.p.entries[o.ref.toNat]? | fail w .inv5 "no-entry" fun _ => s!"no entry {o.name}"
    let some c := cx.p.contractOf ce.name | fail w .inv5 "no-contract" fun _ => s!"no contract {o.name}"
    checkCall cx b S n o.name c args arms
  | .ask o args _ arms =>
    let some r := cx.p.requests[o.ref.toNat]? | fail w .inv1 "unknown-op" fun _ => s!"no request {o.name}"
    req (o.args == r.targs) w .inv1 "static-args" fun _ => s!"{o.name}: the row has other type arguments"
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
    checkArm cx b n S (cx.kept b) #[ta] (cx.p.ownPos #[ta]) { tag := "resume", binds := #[z], target := t1 }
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
  req (blk.contract.borrows.all fun l => blk.params.any (·.1 == l.var) && cx.p.lent (cx.varTy l.var) &&
      (match l.lender with
        | .held h => (cx.blockHolds blk).contains h
        | .slot => cx.p.borrowish (cx.varTy l.var)
        | .caller => false)) w .inv3 "contract" fun _ => "a borrow in the contract is no parameter, or rests on nothing the block holds"
  req (b != 0 || blk.contract.uses.isEmpty) w .inv1 "carried" fun _ => "the first block carries nothing over"
  req (b != 0 || blk.contract.facts.isEmpty) w .inv1 "first-facts" fun _ => "the first block needs no facts"
  forIdx blk.contract.facts.size fun k =>
    req ((blk.contract.facts[k]?.getD default).args.all fun
      | .var x => cx.inScope b 0 x
      | .lit _ => true
      | .read s ts ls => ((cx.p.storageNamed s ts).map (·.access == .read)).getD false && ls.all fun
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

/-- An operand or literal of a precondition gives a `k`. -/
def Program.pargOk (p : Program) (tys : Array TyId) (k : Kind) : PArg → Bool
  | .arg i => (tys[i]?.map fun t => p.kindOf (p.deref t) == k).getD false
  | .lit l => l.fits k

/-- A leaf of a precondition gives a `k`: an operand, a literal, or a read of
a read-only family on operands or literals. -/
def Program.leafOk (p : Program) (tys : Array TyId) (k : Kind) : PLeaf → Bool
  | .val a => p.pargOk tys k a
  | .read s ts ls =>
    match p.storageNamed s ts with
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
  else match Fn.byName pr.check with
    | some q =>
      q.res == .bool && q.args.length == pr.args.length &&
        (q.args.zip pr.args).all fun (k, l) => p.leafOk tys k l
    | none => false

def checkContract (p : Program) (c : Contract) : CheckM Unit := do
  let w : Where := { entry := c.name }
  req (c.typeParams.isEmpty && (c.slot || c.pres.isEmpty)) w .subset "contract"
    fun _ => "type parameters, or preconditions of an entry"
  req (c.pres.all (p.preOk c.inputs)) w .sigma "pre"
    fun _ => "a precondition is a bool term on the inputs and reads of read-only families"
  req ((c.inputs ++ c.outputs).all p.subsetTy) w .subset "type" fun _ => "contract type outside the subset"
  -- An input may be borrowed (`&A`); nothing else in a contract is a borrow. A
  -- result is no `Unowned` either: the caller would not know what it rests on.
  req (c.inputs.all (fun t => p.isBorrow t || !p.borrowish t) && c.outputs.all (!p.lent ·)) w .sigma
    "borrow" fun _ => "only an input is borrowed, and only as &A, and no result is an Unowned"
  -- An entry gets its context as an input (§8.2.3 point 5).
  req (c.outputs.all (p.kindOf · != .ctx)) w .sigma "ctx" fun _ => "an entry gives a Ctx as its result"
  -- Whoever starts a task does not wait for it, so nobody keeps for it what it is lent (§8.2.3 point 3).
  req (!(c.final && c.ctxs.contains .run) || !c.inputs.any p.isBorrow) w .sigma "borrow"
    fun _ => "a task borrows an input, which nobody keeps until it ends"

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
      req (r.params.size == 1 && r.take == #[0] && p.owns cls && !(p.kindOf cls matches .opt _) && r.replies.size == 1 &&
          r.replies.all (fun y => y.payload.isEmpty && y.kind == .normal) && r.pres.isEmpty) w .sigma "release"
        fun _ => "a release request takes one value with a holding, has one reply without payload and no precondition"
    if r.fails.isSome then
      req (r.params.map p.kindOf == #[.site] && r.take.isEmpty && r.replies.size == 1 &&
          r.replies.all (fun y => y.payload.map p.kindOf == #[.fault] && y.kind == .fault) && r.pres.isEmpty)
        w .sigma "fails" fun _ => "a request that raises an error takes its site, has one error reply and no precondition"

/-- The type names that no declaration may take: the language's types that
have none (§2.6.1) and the internal ones (`TyNode`). -/
def builtinTyNames : List String :=
  ["int", "bool", "Fault", "Reason", "Site", "Ctx", "Ticket", "Type", "Unowned", "Seg",
   "float", "String", "StringName", "NodePath", "RID", "Variant", "Callable", "Signal", "Array", "Dictionary",
   "Vector2", "Vector2i", "Vector3", "Vector3i", "Vector4", "Vector4i", "Rect2", "Rect2i", "Transform2D",
   "Transform3D", "Plane", "Quaternion", "AABB", "Basis", "Projection", "Color",
   "PackedByteArray", "PackedInt32Array", "PackedInt64Array", "PackedFloat32Array", "PackedFloat64Array",
   "PackedStringArray", "PackedVector2Array", "PackedVector3Array", "PackedVector4Array", "PackedColorArray"]

/-- The fixed-arity synchronous function of entry or slot `c` (§8.2.1 point 3, §8.2.2).
After the context it takes the values kept at creation, then every argument of the
function. An object method keeps only the binding, an engine's the object. A static function
of a class keeps nothing, though its entry stands in a slot and takes a receiver: a call gives it
one whose binding has ended. Its slot is looked into for an object when the function is made. A closure owns what the entry
borrows, with no holding on the arguments of subsequent calls. -/
def Program.functionRequest (p : Program) (name : String) (c : Contract) (f : TyId) : Option Request := do
  let .func ps 0 none result ← p.types[f.toNat]? | none
  let ctx :: inputs := c.inputs.toList | none
  guard (!c.final && c.typeParams.isEmpty && c.ctxs.contains .sync && p.kindOf ctx == .ctx)
  let outputs := if p.types[result.toNat]? == some (.tuple #[]) then #[] else #[result]
  guard (c.outputs == outputs && inputs.length ≥ ps.size && ps.all p.plainTy)
  let n := inputs.length - ps.size
  guard (inputs.drop n == ps.toList)
  let kept := (inputs.take n).toArray
  let make (params : Array TyId) (take borrows : Array UInt32) (pres : List Pre := []) : Request :=
    { name, params, take, borrows, yields := false, enters := some c.name, pres
      replies := #[{ tag := "made", payload := #[f] }] }
  if name == "func.method." ++ c.name || (c.slot && name == "func.static." ++ c.name) then
    let cls ← p.receiver c
    guard (n == 1)
    let live (i : Nat) : Pre := { check := "", args := [.read ("rt.binding_live." ++ cls) #[] [.arg i]], fault := "BindingTerminated" }
    guard (c.pres == (if c.slot then [live 1] else []))
    return make kept #[] #[0] [live 0]
  guard (!c.slot && c.pres.isEmpty)
  if name.startsWith "func.method.engine." then
    let #[self] := kept | none
    let object := p.deref self
    guard (p.kindOf object == .cls .object && (if p.owns object then p.kindOf self == .unowned object else self == object))
    let cls ← p.nameOf object
    let m ← (name.splitOn ".")[3 + (cls.splitOn ".").length]?
    guard (name == s!"func.method.engine.{cls}.{m}.{c.name}")
    return make #[object] #[] #[0] [{ check := "", args := [.read "rt.object_alive" #[] [.arg 0]], fault := "ObjectFreed" }]
  if name == "func.static." ++ c.name then
    guard (n == 0 || (n == 1 && (p.receiver c).isSome))
    return make #[] #[] #[]
  if name.startsWith "func.static.engine." || name.startsWith "func.static.new." then
    guard (n == 0 && name.endsWith ("." ++ c.name))
    return make #[] #[] #[]
  if name == "func.self." ++ c.name then
    let some first := kept[0]? | none
    guard (p.kindOf first == .ref f)
    let rest := kept.extract 1 kept.size
    let params := rest.map p.deref
    guard ((rest.zip params).all fun (a, t) => p.plainTy t && p.kindOf t != .ctx &&
      (if p.owns t then p.kindOf a == .ref t else a == t))
    return make params (p.ownPos params) #[]
  let params := kept.map p.deref
  if name == "func.bind." ++ c.name then
    let first ← params[0]?
    let .func .. ← p.types[first.toNat]? | none
    pure ()
  else guard (name == "func.new." ++ c.name)
  guard ((kept.zip params).all fun (a, t) => p.plainTy t && p.kindOf t != .ctx &&
    (if p.owns t then p.kindOf a == .ref t else a == t))
  return make params (p.ownPos params) #[]

def taskBodyName (name : String) (self : Bool) : String :=
  name ++ (if self then ".run" else ".run_static")

def Program.taskRequest (p : Program) (c : Contract) (task : TyId) (convert : Option TyId := none) : Option Request := do
  let some (.named "Task" #[r]) := p.types[task.toNat]? | none
  let outputs := if p.types[r.toNat]? == some (.tuple #[]) then #[] else #[r]
  if let some f := convert then
    let some (.func params 0 none result) := p.types[f.toNat]? | none
    guard (params.size == 1 && params == c.outputs && outputs == #[result])
  else guard (c.outputs == outputs)
  guard (c.final && !c.slot && c.ctxs == [.run] && c.inputs[0]?.any (p.kindOf · == .ctx))
  guard (c.typeParams.isEmpty && c.pres.isEmpty && c.delta == some true)
  guard (c.name.endsWith ".run_static" || (c.name.endsWith ".run" && (p.receiver c).isSome))
  let fault := p.tyIdOf (.named "Fault" #[])
  guard (fault != noRef)
  let targs := convert.toList.toArray
  let params := c.inputs ++ targs
  return { name := "task.start." ++ c.name, enters := some c.name, params, targs
           take := p.ownPos params, borrows := #[], yields := true
           replies := #[{ tag := "started", payload := #[task] }, { tag := "failed", kind := .fault, payload := #[fault] }] }

def Program.wrapsEntry (p : Program) (r : Request) (entry : String) : Bool :=
  ((p.contractOf entry).bind fun c => do
    if c.final then
      let t ← r.replies[0]?.bind (·.payload[0]?)
      return ← p.taskRequest c t r.targs[0]?
    let #[{ payload := #[f], .. }] := r.replies | none
    p.functionRequest r.name c f) == some r

/-- The first row or mark of `p` that the checker, the lowering and the
semantics do not take yet. A type they do not take is refused where it is
used (`subsetTy`), an operation where it stands. -/
def Program.pending (p : Program) : Option String :=
  let marks (what name : String) (absent : Bool) : List String := if absent then [] else [s!"{what} {name}"]
  let plain (t : TyId) : Bool := match p.types[t.toNat]? with
    | some (.named _ args) => args.isEmpty
    | _ => true
  (p.typeDecls.toList.flatMap (fun
      | .cls n _ _ _ baseArgs ifaces =>
        marks "the base class's type arguments of" n baseArgs.isEmpty ++
          marks "the type arguments of an interface of" n (ifaces.all plain)
      | .iface n ps parents =>
        marks "the type parameters of interface" n ps.isEmpty ++ marks "the type arguments of a parent of" n (parents.all plain)
      | .enum .. | .data .. => []) ++
    p.requests.toList.flatMap fun r => marks "the entry entered by" r.name (r.enters.all (p.wrapsEntry r))).head?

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
    ("Σ④", p.prims.size), ("Σ⑤", p.requests.size), ("the entries", p.entries.size)] ++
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
ones included, and Σ① to Σ⑤ and the entries go by name, a request's replies by
tag, a contract's exits by kind; one request at most releases a given class
(`EProgram.releaseOf`) or raises a given program error (`EProgram.failOf`). -/
def checkKeys (p : Program) : CheckM Unit := do
  reqKeys {} "the type table" (fun _ => "a type") p.types.toList
  reqKeys {} "the type names, builtin ones included" id (builtinTyNames ++ p.typeDecls.toList.map TypeDecl.name)
  reqKeys {} "Σ①" id (p.contracts.toList.map (·.name))
  reqKeys {} "the type arguments of Σ①" (·.1) (p.insts.toList.map fun i => (i.name, i.targs))
  reqKeys {} "Σ③" (·.1) (p.storages.toList.map fun s => (s.name, s.targs))
  reqKeys {} "Σ④, those without a line included" (·.1)
    (Prim.all.toList.map (fun q => (q.name, #[])) ++ p.prims.toList.map fun q => (q.name, q.targs))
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
  | .borrow a | .exist _ a => [a]
  | .tuple es => es.toList
  | .record fs => fs.toList.map (·.2)
  | .sum arms _ => arms.toList.flatMap (·.2.toList.map (·.2))
  | .func ps _ rest res => ps.toList ++ rest.toList ++ [res]

/-- A type that carries no holding has no part that carries one, so what a part
has to release is not lost in a value of the type (`Program.owns`). And
neither a borrow nor `Ctx` is part of a value. -/
def checkTypes (p : Program) : CheckM Unit :=
  forIdx p.types.size fun k => do
    let t := UInt32.ofNat k
    req (match p.types[k]? with
      | some (.named "Option" args) => match args.toList with
        | [a] => p.kindOf t == .sum [("None", []), ("Some", [a])]
        | _ => false
      | _ => true) {} .sigma "option" fun _ => "Option must declare None() and Some(T)"
    let parts := (p.kindOf t).parts
    req (p.owns t || !parts.any p.owns) {} .sigma "owns" fun _ => s!"type {k} carries no holding, but a part of it does"
    req (!parts.contains noRef) {} .sigma "part" fun _ => s!"the type table lacks the type of a part of type {k}"
    req (parts.all (p.partOk (p.kindOf t))) {} .sigma "part" fun _ => s!"type {k} has Ctx, a slot's content or a borrow as a part"
    req (match p.kindOf t with
      | .unowned c => (p.kindOf c).isCls && p.owns c
      | _ => true) {} .sigma "unowned" fun _ => s!"type {k} is Unowned of a type that is no class or carries no holding"
    -- What a wait gives comes from somewhere else, where nobody keeps it for the frame.
    req (match p.kindOf t with
      | .ticket a => !p.lent a
      | _ => true) {} .sigma "ticket" fun _ => s!"type {k} is the ticket of a borrow or an Unowned"

/-- The classes and their bases. -/
def checkClasses (p : Program) : CheckM Unit := do
  -- A task is no object: `Task` has no base class, no class derives from it, and
  -- its values carry no binding.
  let task := p.tyIdOf (.named "Task" #[])
  req (!p.classBound "Task" && (p.baseOf "Task").isNone && (task == noRef || (p.kindOf task).isCls)) {} .sigma "bound"
    fun _ => "Task is no class, is bound or has a base class"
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
    req (st.locators.all (fun t => p.subsetTy t && !p.borrowish t) && p.plainTy st.content)
      { entry := st.name } .subset "storage"
      fun _ => "storage type outside the subset"
    req (st.writePres.all (p.preOk st.locators)) { entry := st.name } .sigma "pre"
      fun _ => "a precondition is a bool term on the locators and reads of read-only families"

/-- A primitive only reads its operands, and gives a value that nobody has to
release and that rests on nothing. -/
def checkPrims (p : Program) : CheckM Unit :=
  forIdx p.prims.size fun k => do
    let q := p.prims[k]?.getD default
    req (q.params.all (fun t => p.subsetTy t && !p.borrowish t) && (p.kindOf q.result).isScalar)
      { entry := q.name } .subset "prim" fun _ => "operand or result type outside the subset"
    req (q.pres.all (p.preOk q.params)) { entry := q.name } .sigma "pre"
      fun _ => "a precondition is a bool term on the operands and reads of read-only families"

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

/-- The contract of row `i` at its type arguments. -/
def Program.instContract (p : Program) (i : Inst) : Option Contract :=
  (p.contractOf i.name).map fun c => { c with typeParams := #[], inputs := i.inputs, outputs := i.outputs }

/-- A contract with type parameters says nothing by itself. It is called at the type
arguments of a row only, and that row is checked. -/
def checkContracts (p : Program) : CheckM Unit := do
  forIdx p.contracts.size fun k =>
    let c := p.contracts[k]?.getD default
    if c.typeParams.isEmpty then checkContract p c else .ok ()
  forIdx p.insts.size fun k =>
    let i := p.insts[k]?.getD default
    match p.instContract i with
    | some c => if i.targs.isEmpty then fail { entry := i.name } .sigma "inst" fun _ => "no type arguments" else checkContract p c
    | none => fail { entry := i.name } .sigma "inst" fun _ => "no contract of that name"

/-- What stands above each class and interface. `Program.above` searches for it, and
this verifies what it found: all that one of them names is there as well, and a reference
can be seen as each of them. -/
def checkAbove (p : Program) : CheckM Unit :=
  forIdx p.typeDecls.size fun k =>
    let one (n : String) (is : Array TyId) : CheckM Unit := do
      let above := p.above n
      req (is.all fun t => (p.nameOf t).any p.isIface) { entry := n } .sigma "interface"
        fun _ => "it lists a type that is no interface"
      req (above.all fun m => (p.supers m).all above.contains && (p.classRef n).viewOk (p.classRef m)) { entry := n } .sigma "above"
        fun _ => "its references cannot be seen as what stands above it: a class with an interface is bound, and Task has none"
      req (!(p.supers n).any fun m => (p.above m).contains n) { entry := n } .sigma "above" fun _ => "it stands above itself"
    match p.typeDecls[k]?.getD default with
    | .cls n _ _ _ _ is | .iface n _ is => one n is
    | _ => .ok ()

/-- Entry contract `f` may stand in slot `g`: a call by `g` is one by `f`, but for the
receiver, which `Program.takes` is about. Nothing is converted on the way in or out. An
entry whose signature is another has one of its own in the slot, which converts and calls it. -/
def Program.stands (p : Program) (g f : Contract) : Bool :=
  f.typeParams.isEmpty && !f.final && !f.slot && (p.receiver f).isSome && f.inputs.size == g.inputs.size &&
    ((List.range g.inputs.size).all fun j => j == 1 || f.inputs[j]? == g.inputs[j]?) && f.outputs == g.outputs &&
    g.ctxs.all f.ctxs.contains && f.exits.all (fun x => g.exits.any (·.kind == x.kind)) &&
    (f.delta != some true || g.delta == some true)

/-- Entry contract `f` takes every object of class `n` as its receiver. One that is
`RefCounted` is so in the type of the receiver too, which says whether to keep it alive. -/
def Program.takes (p : Program) (n : String) (f : Contract) : Bool :=
  (p.receiver f).any (p.above n).contains && (p.owns (p.deref (f.inputs[1]?.getD noRef)) || !p.classHolds n)

/-- The check that the binding holds of the receiver behind the context, a `C` (Σ③). -/
def Pre.isLive (c : String) (pr : Pre) : Bool :=
  pr.check.isEmpty && pr.args == [.read ("rt.binding_live." ++ c) #[] [.arg 1]]

/-- What a call through a slot rests on (§8.2.2), whoever makes it, as far as the rows of
one unit tell.

- A slot takes the context and a receiver whose binding is known to hold.
- A row for a slot names an entry that may stand in it. That it takes the objects of each
  class that finds it, and that no slot is left open, `checkWhole` looks at.
- A row for the host names a final entry on an object of the class. What runs once for each
  object goes through the class and its bases, so an entry for the objects of a base would
  leave the class itself out.

That a row names the method that the source means no rule here can see: whoever writes
the program compares its rows with its declarations. -/
def checkDispatch (p : Program) : CheckM Unit := do
  reqKeys {} "the implementations" (fun (o, k) => s!"{k} of {o}") (p.impls.toList.map fun i => (i.owner, i.key))
  forIdx p.contracts.size fun k =>
    let g := p.contracts[k]?.getD default
    if !g.isSlot then .ok () else do
      let w : Where := { entry := g.name }
      req (!g.final && g.inputs[0]?.any (p.kindOf · == .ctx)) w .sigma "slot" fun _ => "a slot is called, with the context first"
      let some r := p.receiver g | fail w .sigma "slot" fun _ => "behind the context stands no receiver with a binding and no holding"
      req (g.pres.any (·.isLive r)) w .sigma "slot" fun _ => s!"it does not need that the receiver's binding of {r} holds"
  forIdx p.impls.size fun k =>
    let i := p.impls[k]?.getD default
    let w : Where := { entry := i.owner }
    match (p.contractOf i.key).filter (·.isSlot) with
    | some g => do
      req (p.isClass i.owner && (p.receiver g).any (p.above i.owner).contains) w .sigma "impl"
        fun _ => s!"{i.key} is no slot of the class"
      let some f := p.contractOf i.entry | fail w .sigma "impl" fun _ => s!"{i.key}: no contract of the entry"
      req f.typeParams.isEmpty w .subset "impl" fun _ => s!"{i.entry}: dispatch to an entry with type parameters"
      req (p.stands g f) w .sigma "impl" fun _ => s!"{i.entry} takes or gives other than {i.key}"
    | none => if !i.isHost then .ok () else do
      let on := ((p.contractOf i.entry).filter fun f => f.final && f.ctxs.contains .sync).bind p.receiver
      req (p.isClass i.owner && on.any (p.above i.owner).contains) w .sigma "host"
        fun _ => s!"{i.key}: {i.entry} is no final entry on an object of the class that runs in sync"
      req (i.isMember || on == some i.owner) w .sigma "attach" fun _ => s!"{i.key}: {i.entry} is for objects of another class"

/-- What a program says of others names rows that it has. That a row of another unit is
the same there is for the loader to see to (§8.2.2). -/
def checkOthers (p : Program) : CheckM Unit := do
  forIdx p.units.size fun k =>
    let u := p.units[k]?.getD default
    req (u.names.all fun n => p.typeDecls.any (·.name == n) || (p.contractOf n).isSome || p.storages.any (·.name == n))
      { entry := u.name } .sigma "unit" fun _ => "it lists a name that no row has"
  forIdx p.impls.size fun k =>
    let i := p.impls[k]?.getD default
    req (p.typeDecls.any (·.name == i.owner) && (p.contractOf i.entry).isSome) { entry := i.owner } .sigma "impl"
      fun _ => s!"{i.key}: no type of that name, or no contract of the entry"
  for s in p.signals do
    let arity : Option Nat := do
      let .named "Signal" args ← p.types[s.type.toNat]? | none
      let [t] := args.toList | none
      match ← p.types[t.toNat]? with
      | .tuple ts => some ts.size
      | _ => some 1
    req (p.isClass s.owner && arity == some s.names.size) { entry := s.owner } .sigma "signal"
      fun _ => s!"{s.name} needs a class and a parameter name for each value it delivers"

/-- Only the context of the current execution may be used as `Ctx`
(§8.2.3 point 5). It is not a type argument, even on a row with no
explicit type application in its operands or results. -/
def checkContext (p : Program) : CheckM Unit := do
  -- A run's `Ctx` values all come through entry inputs, so each is the run's
  -- context (§8.2.3 point 5): `Ctx` is no part of another type (so no value
  -- holds one inside it, and no resume gives one), and no slot or reply gives one.
  req (p.types.all (·.parts.all (p.kindOf · != .ctx)) && p.storages.all (p.kindOf ·.content != .ctx) &&
      p.requests.all (·.replies.all (·.payload.all (p.kindOf · != .ctx))))
    {} .sigma "ctx" fun _ => "Ctx is part of another type, or a slot or a reply gives one"
  let allowed (ts : Array TyId) := ts.all (p.kindOf · != .ctx)
  req (p.prims.all (allowed ·.targs) && p.storages.all (allowed ·.targs) &&
      p.requests.all (allowed ·.targs) && p.insts.all (allowed ·.targs))
    {} .sigma "ctx" fun _ => "Ctx is a type argument of a row"
  let task := p.tyIdOf (.named "Task" #[])
  -- The checker grants special control-flow facts to just this sum.
  -- A declaration with the same arm names has the ordinary value role.
  let serial := p.tyIdOf (.named "int" #[])
  let taskRef := p.tyIdOf (.borrow task)
  req (p.types.all fun t => match t with
    | .sum _ .context => serial != noRef && task != noRef && taskRef != noRef && t == .context serial taskRef
    | _ => true) {} .sigma "ctx" fun _ => "Ctx has sync(int) and run(&Task)"

/-- Σ tables the subset reads. -/
def checkSigma (p : Program) : CheckM Unit := do
  req p.pending.isNone {} .subset "pending" fun _ => s!"{p.pending.getD ""}: not implemented yet"
  req (p.oversized noRef.toNat).isNone {} .sigma "size"
    fun _ => s!"{(p.oversized noRef.toNat).getD ""} has more rows than a 32-bit word numbers"
  checkKeys p
  checkContext p
  checkTypes p
  checkClasses p
  checkStorages p
  checkPrims p
  checkRequests p
  req (p.callPres.length ≤ 1 && p.callPres.all (p.preOk #[])) { entry := "call direct" } .sigma "pre"
    fun _ => "the call key has at most one precondition, a bool term on reads of read-only families"
  checkContracts p
  checkMarks p
  checkOthers p
  checkAbove p
  checkDispatch p

/-- The entry against its contract λ, then every block. -/
def checkEntry (p : Program) (eid : Nat) : CheckM Unit := do
  let cx := ctxOf p eid
  let e := cx.e
  let w : Where := { entry := e.name }
  req (p.contractOf e.name).isSome w .inv1 "no-contract" fun _ => "no contract λ for this entry"
  req (cx.c.typeParams.isEmpty && e.typeParams.isEmpty && e.inputs == cx.c.inputs && e.outputs == cx.c.outputs) w .inv1 "signature"
    fun _ => "entry head differs from its contract"
  req (cx.ds.size == e.vars.size) w .inv1 "vars" fun _ => "variable table"
  req (decide (0 < e.blocks.size)) w .inv1 "blocks" fun _ => "the entry has no block"
  validateSites cx
  validateSitesBack cx
  let first := e.blocks[0]?.getD default
  req (first.params.map (·.2) == cx.c.inputs) (cx.where_ 0) .inv1 "first-block"
    fun _ => "first block parameters differ from the entry inputs"
  forIdx e.blocks.size fun b => checkBlock cx b

/-- What only the whole program tells, with the rows and entries of all its units.

- No entry has the name of a slot (§8.2.2). One would be a body that a direct call by that
  name enters, past what the class of the receiver has there.
- Each row is for a slot, for the host or for a field of a struct. Nothing would look a row
  of another key up: the class would do what its base does, and no one would hear of it.
- What a dispatch, a function value or the host can enter has its body here, as what a direct call enters
  has (`inv5/no-entry`).
- What a class finds in a slot, of its own or from a base class, takes its objects.
- A class that has objects leaves no slot open. Its row of `attachKey` says that it has
  some. Where the source's own word stands beside it (`decls`), the two agree: a concrete
  class has the row, and an abstract one has not, whether it leaves a slot open or not. -/
def checkWhole (p : Program) : CheckM Unit := do
  forIdx p.requests.size fun k => do
    let r := p.requests[k]?.getD default
    if let some name := r.enters then
      req ((p.contractOf name).any (·.isSlot) || (p.entryId name).isSome) { entry := r.name }
        .inv5 "no-entry" fun _ => s!"no entry {name}"
  forIdx p.entries.size fun k =>
    let e := p.entries[k]?.getD default
    req (!(p.contractOf e.name).any (·.slot)) { entry := e.name } .sigma "slot"
      fun _ => "a slot has no entry of its name: its rows say what a call through it enters"
  forIdx p.impls.size fun k => do
    let i := p.impls[k]?.getD default
    req ((p.contractOf i.key).any (·.slot) || i.isHost || (i.isDefault && !p.isClass i.owner)) { entry := i.owner }
      .sigma "impl" fun _ => s!"{i.key} is no slot, and nothing that the host enters or that gives a field its default"
    req (!(i.isHost || (p.contractOf i.key).any (·.isSlot)) || (p.entryId i.entry).isSome) { entry := i.owner }
      .inv5 "no-entry" fun _ => s!"{i.key}: no entry {i.entry}"
  forIdx p.decls.size fun k =>
    let d := p.decls[k]?.getD default
    req (match d.form with
      | .concrete => p.isClass d.name && p.hasObjects d.name
      | .abstract => p.isClass d.name && !p.hasObjects d.name
      | .interface => p.isIface d.name) { entry := d.name } .sigma "decl"
      fun _ => s!"its rows say otherwise: a class has one for {attachKey} exactly where it is not abstract"
  let slots := p.slots
  forIdx p.typeDecls.size fun k =>
    match p.typeDecls[k]?.getD default with
    | .cls n .. =>
      let above := p.above n
      let rows := p.rowsOf n
      let objects := p.hasObjects n
      let bad := slots.find? fun (g, r) => above.contains r && (match rowFor rows g.name with
        | some f => !(p.contractOf f).any (p.takes n)
        | none => objects)
      req bad.isNone { entry := n } .sigma "dispatch" fun _ =>
        s!"{(bad.map (·.1.name)).getD ""}: the class leaves it open and has objects, or the entry there does not take them"
    | _ => .ok ()

/-- The program may run (§8.2.3). -/
def check (p : Program) : CheckM Unit := do
  checkSigma p
  checkWhole p
  forIdx p.entries.size fun eid => checkEntry p eid

end CoreK
