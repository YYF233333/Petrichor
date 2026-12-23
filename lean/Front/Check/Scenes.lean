import Front.Check.Tasks

/-
Nodes, scenes and resources (§6.6), and what else of the engine's classes gives a type that
its API does not say.

Such a type comes from the project: the class at `$Head` in the scenes that mount the script,
what `@parent(T)` promises, the root of a scene file. The checker's part `engine` finds it and
says it by `Around.wanted`. Without it, each entry gives what holds anywhere.

The members that `scene.instantiate(hp = 3)` sets are written between `instantiated` and
`delivered`, by the call (Call.lean), as those of `C.new(hp = 3)` are.
-/

namespace Check.Builtin
open Types CoreK Out
open Front (HostFunc)

def nodeTy : Ty := .cls (.engine Front.Word.Node) []
def resourceTy : Ty := .cls (.engine Front.Word.Resource) []
def errorTy : Ty := .enum_ (.engine none Front.Word.Error) []

/-- What is there, or the program error `kind`. -/
def promised {Γ : List Ty} {t : Ty} (kind : String) (x : Form Γ (.option t)) : Form Γ t :=
  .case x (fun _ => .option) (.raise kind (.cons (.arg Γ.length (by simp)) .nil))

/-! ## Nodes -/

/-- `$Path`, `%Unique` and `$/root/Main`: the node there, which is a `t`. An autoload by its name
is no path; the tree can have another node of that name (§6.6.2 point 4). -/
def nodeAt (t : Ty) (path : String) : Form [nodeTy] t :=
  of2 (Library.node_get · t) (.arg 0) (.text path .path)

/-- `$".."`, `get_node("..")` and `get_parent()` where the class has `@parent(t)`. -/
def parentAs (t : Ty) : Form [nodeTy] t := promised "ParentType" (of1 (Library.node_parent · t) (.arg 0))

/-- `node.owner`: a `Node?`, or `t` where the class has `@owner(t)`. -/
def owner : Option Ty → (r : Ty) × Form [nodeTy] r
  | none => ⟨_, of1 (Library.node_owner · nodeTy) (.arg 0)⟩
  | some t => ⟨t, promised "ParentType" (of1 (Library.node_owner · t) (.arg 0))⟩

/-- An autoload by its global name. -/
def autoload (name : String) (t : Ty) : Form [] t :=
  .row (request · (.str `autoload name) [] [] { fails := true, tag := "ok" }) .nil

/-- `node.m.rpc(...)`, or `rpc_id(peer, ...)`, for the method that is published as `name` and has
the parameters `ps`. What the engine answers is dropped. -/
def rpcOf (toPeer : Bool) (name : String) (ps : List Ty) : Option Entry :=
  let name {Γ : List Ty} : Form Γ (.builtin .stringName) := .text name .name
  let row (m : NameId) {ps : List Ty} : Names → Row ps errorTy := Host.call Front.Word.Node m []
  if toPeer then
    (gathered (nodeTy :: int :: ps) 2).map fun xs => onSelf nodeTy (int :: ps) .void <|
      .seq (.row (row Front.Word.rpc_id) (.cons (.arg 0) (.cons (.arg 1) (.cons name (.cons xs .nil))))) .unit
  else
    (gathered (nodeTy :: ps) 1).map fun xs => onSelf nodeTy ps .void <|
      .seq (.row (row Front.Word.rpc) (.cons (.arg 0) (.cons name (.cons xs .nil)))) .unit

/-! ## Instances that come from the engine -/

/-- The last step of a new instance: every node in it has what it needs (§5.1.2). -/
def deliver (t : Ty) (N : Names) : Row [t] t := request N `object.deliver [t] [] { yields := true, fails := true }

def delivered {Γ : List Ty} {t : Ty} (x : Form Γ t) : Form Γ t := of1 (deliver t) x

/-- An object of the class `b`, which is known to be a `t`: the engine copies the class with the
object. No kind of error is for an engine that does something else, and `NullFromEngine` is the
nearest: it broke what its API promises. -/
def knownAs {Γ : List Ty} {b : Ty} (t : Ty) (x : Form Γ b) : Form Γ t :=
  if h : b = t then h ▸ x else promised "NullFromEngine" (of1 (Library.object_as · t) (asObject b x))

/-- What the engine made and may have failed to, as a `t`. -/
def arrived {Γ : List Ty} : (r : Ty) → (t : Ty) → Form Γ r → Form Γ t
  | .option b, t, x => knownAs t (promised (t := b) "NullFromEngine" x)
  | _, t, x => knownAs t x

/-- `scene.instantiate(...)` before its members are set: the engine has made it, and its root is
a `t`. -/
def instantiated (t : Ty) : Entry :=
  onRest [.packedScene t] [] t fun Γ xs =>
    if h : Γ[0]? = some (.packedScene t) then some (of2 (Library.scene_instantiate · t) (.arg 0 h) xs) else none

/-- `f` after the code of the entry, whose result is an `r`. -/
def Entry.andThen (e : Entry) (r t : Ty) (f : (Γ : List Ty) → Form Γ r → Form Γ t) : Entry :=
  { e with
    result := fun _ => t
    form := fun ts given => (e.form ts given).bind fun x =>
      if h : e.result ts = r then some (f _ (h ▸ x)) else none }

/-- The methods of a `PackedScene[t]`. -/
def ofScene (t : Ty) (n : NameId) : List Entry :=
  match n with
  | Front.Word.instantiate => [(instantiated t).andThen t t fun _ x => delivered x]
  -- The parameter stays a `Node`: the scene may be packed anew with any (§6.6.3 point 1).
  | Front.Word.pack => [onSelf (.packedScene t) [nodeTy] errorTy
      (.openEnum (of2 (Library.scene_pack · t) (.arg 0) (.arg 1)))]
  | _ => []

/-! ## Resources -/

/-- `load(path)`: a `t?`, where a literal path says what is there, or a `Resource?`. -/
def load (wanted : Option Ty) : Entry :=
  let t := wanted.getD resourceTy
  .plain [string] (.option t) (of1 (Library.resource_load · t) (.arg 0))

/-- `preload(path)`, whose path is the one in the project that was found for it. -/
def preloaded {Γ : List Ty} (t : Ty) (path : String) : Form Γ t := of1 (Library.resource_preloaded · t) (.text path)

namespace Host

/-! ## Properties by name

An extension cannot reach the accessors that begin with `_`, as the one that sets the `position`
of a `Control`: the engine leaves them out of its API. Such a property is read and written by its
name, which goes to the same accessor. -/

/-- `x.name` for a property of the type `t`. -/
def readByName (c : Ty) (name : String) (t : Ty) : Form [c] t :=
  let got : Form [c] .variant := of2 Library.object_get (operandAs object (.arg 0)) (.text name .name)
  match t with
  | .variant => got
  -- `null` is of no type.
  | .option t => of1 (Library.variant_as · t) got
  | t => promised "NullFromEngine" (of1 (Library.variant_as · t) got)

/-- `x.name = v`. -/
def writeByName (c : Ty) (name : String) (t : Ty) : Form [c, t] .void :=
  let to (v : Form [c, t] .variant) : Form [c, t] .void := of3 Library.object_set (operandAs object (.arg 0)) (.text name .name) v
  if h : t = .variant then to (h ▸ .arg 1) else to (of1 (Library.variant_of · t) (.arg 1))

/-- The same of a bare `PackedScene`, whose method `f` is. -/
def instantiatedAny (f : HostFunc) : Option Entry :=
  (asDeclared Front.Word.PackedScene Front.Word.instantiate f).map (·.andThen f.result.ty nodeTy fun _ x => arrived f.result.ty nodeTy x)

/-! ## Methods with what the project says -/

/-- The method `m` that the class `c` of the engine declares: `x.m(...)`, where `x` is seen as
a `c`, or `C.m(...)` of a static one. `x` is the first operand. -/
def ofClass (c m : NameId) (f : HostFunc) (around : Around := {}) : Option Entry :=
  let plain := asDeclared c m f
  let node := c = Front.Word.Node
  let r := f.result.ty
  match m with
  | Front.Word.get_node => if !node then plain else
      let t := around.wanted.getD nodeTy
      some (onSelf nodeTy [.builtin .nodePath] t (of2 (Library.node_get · t) (.arg 0) (.arg 1)))
  | Front.Word.get_node_or_null => if !node then plain else
      let t := around.wanted.getD nodeTy
      some (onSelf nodeTy [.builtin .nodePath] (.option t) (of2 (Library.node_find · t) (.arg 0) (.arg 1)))
  | Front.Word.get_parent => if !node then plain else match around.wanted with
      | none => some (onSelf nodeTy [] (.option nodeTy) (of1 (Library.node_parent · nodeTy) (.arg 0)))
      | some t => some (onSelf nodeTy [] t (parentAs t))
  -- Whatever `@owner` says (§6.6.2 point 3).
  | Front.Word.get_owner => if !node then plain else some (onSelf nodeTy [] (owner none).1 (owner none).2)
  | Front.Word.duplicate | Front.Word.duplicate_deep =>
    if node || c = Front.Word.Resource then
      let t := around.wanted.getD (core r)
      plain.map (·.andThen r t fun _ x => delivered (arrived r t x))
    else plain
  | Front.Word.instantiate =>
    if c = Front.Word.PackedScene then (instantiatedAny f).map (·.andThen nodeTy nodeTy fun _ x => delivered x) else plain
  | _ => match f.filter, r, around.wanted with
    -- The class that an argument names (§6.2 point 2).
    | some _, .array b, some t => plain.map (·.andThen r (.array t) fun _ x =>
        if h : r = .array b then of1 (Library.array_filtered · b t) (h ▸ x) else promised "ElementType" (.row makeNone .nil))
    | _, _, _ => plain
where
  /-- The type without the `?` of an object that may be missing. -/
  core : Ty → Ty
    | .option t => t
    | t => t

end Host

end Check.Builtin
