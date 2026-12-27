/-
The kinds of values, and what the primitives of Σ④ give (spec §8.2.2).

A primitive is one that Core-K knows without a line (`Prim`), or one that the
program lists (`PrimDecl`), whose line says what the program expects of the run
time. The meaning of a listed one is found by its name (`Fn.byName`): the scalar
ones are the definitions of lean/Ops, which the run time executes as C. Of a
name that is not here, only the kind of what it gives is known (`hostFn`).
-/
module

public import CoreK.Value
public import Ops.Table

public section

namespace CoreK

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
  /-- An open enum, whose values are numbers. A closed one is a sum. -/
  | enum
  /-- A tuple, record or struct with something in it. -/
  | prod (ts : List TyId)
  /-- A sum, `T?` included: each tag with the types of its payload. -/
  | sum (arms : List (String × List TyId))
  | opt (a : TyId)
  | ticket (a : TyId)
  /-- `Seg[W]`, any number of `W`s. -/
  | seg (w : TyId)
  /-- `Unowned[C]`: a reference to `C`'s object that does not keep it alive. No
  theorem says that the object is there where one is used (`CoreK/Statement.lean`):
  whoever takes one has to look. -/
  | unowned (c : TyId)
  /-- `&A`. -/
  | ref (a : TyId)
  /-- A type parameter, an existential, or a type not taken yet. -/
  | other
  deriving Repr, DecidableEq, Inhabited

def Kind.isBase : Kind → Bool
  | .int | .bool | .fault | .reason | .site | .cls _ | .ctx | .unit => true
  | _ => false

/-- The kinds whose values have a form of their own (`Value.ofKind`) and no parts. -/
def Kind.isLeaf : Kind → Bool
  | .opt _ | .prod _ | .sum _ | .ticket _ | .seg _ | .unowned _ | .ref _ | .other => false
  | _ => true

/-- The value is all there is to it: nothing to release, no object, no part. -/
def Kind.isScalar : Kind → Bool
  | .int | .bool | .float | .enum | .engine _ => true
  | _ => false

/-- `v` has the form of a reference that looks like `r`. -/
def Value.ofRef (v : Value) : Ref → Bool
  | .object => match v with
    | .obj _ => true
    | _ => false
  | .bound => match v with
    | .bound .. => true
    | _ => false
  | .task => match v with
    | .handle _ => true
    | _ => false

/-- `v` has the form of a value of kind `k`, which has no parts. -/
def Value.ofKind (v : Value) : Kind → Bool
  | .cls r => v.ofRef r
  | .int => match v with
    | .int _ => true
    | _ => false
  | .bool => match v with
    | .bool _ => true
    | _ => false
  | .fault => match v with
    | .fault _ => true
    | _ => false
  | .reason => match v with
    | .reason _ => true
    | _ => false
  | .site => match v with
    | .site => true
    | _ => false
  | .ctx => match v with
    | .ctx _ _ => true
    | _ => false
  | .unit => match v with
    | .unit => true
    | _ => false
  | .float => match v with
    | .float _ => true
    | _ => false
  | .text k => match v with
    | .text k' _ => k' == k
    | _ => false
  | .handle => match v with
    | .handle _ => true
    | _ => false
  | .variant => match v with
    | .variant _ => true
    | _ => false
  | .type => match v with
    | .type _ => true
    | _ => false
  | .engine n => match v with
    | .engine n' _ => n' == n
    | _ => false
  | .enum => match v with
    | .int _ => true
    | _ => false
  | .prod _ | .sum _ | .opt _ | .ticket _ | .seg _ | .unowned _ | .ref _ | .other => false

def Value.hasKinds : List Value → List Kind → Bool
  | [], [] => true
  | v :: vs, k :: ks => v.ofKind k && Value.hasKinds vs ks
  | _, _ => false

def Lit.fits : Kind → Lit → Bool
  | .int, .int _ | .bool, .bool _ | .site, .loc _ | .float, .float _ => true
  | .text .string, .str _ | .text .name, .name _ | .text .path, .path _ => true
  | _, _ => false

/-! ## Primitives without a line -/

/-- The zero of a number, `false`: what a family that names no error for an empty
slot gives where one is empty. -/
def Kind.zero : Kind → Option Lit
  | .int => some (.int 0)
  | .bool => some (.bool false)
  | .float => some (.float 0)
  | _ => none

structure PrimSig where
  args : List Kind
  res : Kind

@[expose] def Prim.sig : Prim → PrimSig
  | .addInt | .subInt | .mulInt | .divInt => ⟨[.int, .int], .int⟩
  | .negInt => ⟨[.int], .int⟩
  | .modInt => ⟨[.int, .int], .int⟩
  | .eqInt | .ltInt | .leInt => ⟨[.int, .int], .bool⟩
  | .notBool => ⟨[.bool], .bool⟩
  | .eqBool => ⟨[.bool, .bool], .bool⟩
  | .divisorOk | .depthOk => ⟨[.int], .bool⟩
  | .isRun => ⟨[.ctx], .bool⟩

def Prim.eval : Prim → List Value → Option Value
  | .addInt, [.int a, .int b] => some (.int (a + b))
  | .subInt, [.int a, .int b] => some (.int (a - b))
  | .mulInt, [.int a, .int b] => some (.int (a * b))
  | .negInt, [.int a] => some (.int (-a))
  | .divInt, [.int a, .int b] => some (.int (a / b))
  | .modInt, [.int a, .int b] => some (.int (a % b))
  | .eqInt, [.int a, .int b] => some (.bool (a == b))
  | .ltInt, [.int a, .int b] => some (.bool (a < b))
  | .leInt, [.int a, .int b] => some (.bool (a ≤ b))
  | .notBool, [.bool a] => some (.bool !a)
  | .eqBool, [.bool a, .bool b] => some (.bool (a == b))
  | .divisorOk, [.int b] => some (.bool (b != 0))
  | .depthOk, [.int d] => some (.bool (d < 1024))
  | .isRun, [.ctx c _] => some (.bool (c == .run))
  | _, _ => none

/-- The precondition of `q` holds of its operands `vs`. Outside it `q` still
has a value (`divInt a 0 = 0`), which no run may use. -/
def Prim.holds (q : Prim) (vs : List Value) : Bool :=
  match q.pre with
  | none => true
  | some pr => pr.check.eval (pr.args.map fun k => vs.getD k default) == some (.bool true)

theorem Prim.eval_ok (pr : Prim) (vs : List Value) (h : Value.hasKinds vs pr.sig.args = true) :
    ∃ v, pr.eval vs = some v ∧ v.ofKind pr.sig.res = true := by
  cases pr <;>
  (rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;>
    simp only [Prim.sig, Value.hasKinds, Bool.and_eq_true, Bool.false_eq_true, and_false,
      and_true] at h) <;>
  (first
    | (cases a <;> cases b <;> simp_all [Value.ofKind, Prim.eval, Prim.sig])
    | (cases a <;> simp_all [Value.ofKind, Prim.eval, Prim.sig]))

/-! ## Functions by name -/

/-- What a primitive computes, on values of the kinds `args`. -/
structure Fn where
  args : List Kind
  res : Kind
  run : List Value → Option Value
  leaves : args.all Kind.isLeaf = true
  scalar : res.isScalar = true
  ok : ∀ vs, Value.hasKinds vs args = true → ∃ v, run vs = some v ∧ v.ofKind res = true

def Fn.ofPrim (q : Prim) : Fn where
  args := q.sig.args
  res := q.sig.res
  run := q.eval
  leaves := by cases q <;> rfl
  scalar := by cases q <;> rfl
  ok := q.eval_ok

def Kind.ofOp : Ops.Ty → Kind
  | .int => .int
  | .bool => .bool
  | .float => .float

def Value.toOp : (t : Ops.Ty) → Value → Option t.denote
  | .int, .int v => some v
  | .bool, .bool b => some b
  | .float, .float bits => some (.ofBits bits)
  | _, _ => none

def Value.ofOp : (t : Ops.Ty) → t.denote → Value
  | .int, v => .int v
  | .bool, b => .bool b
  | .float, x => .float x.toBits

def runOp : (as : List Ops.Ty) → (r : Ops.Ty) → Ops.Fn as r → List Value → Option Value
  | [], r, v, [] => some (.ofOp r v)
  | a :: as, r, f, v :: vs => (v.toOp a).bind fun x => runOp as r (f x) vs
  | _, _, _, _ => none

theorem runOp_ok : ∀ (as : List Ops.Ty) (r : Ops.Ty) (f : Ops.Fn as r) (vs : List Value),
    Value.hasKinds vs (as.map Kind.ofOp) = true → ∃ v, runOp as r f vs = some v ∧ v.ofKind (.ofOp r) = true
  | [], r, _, [], _ => ⟨_, rfl, by cases r <;> rfl⟩
  | a :: as, r, f, v :: vs, h => by
    simp only [List.map_cons, Value.hasKinds, Bool.and_eq_true] at h
    obtain ⟨x, hx⟩ : ∃ x, v.toOp a = some x := by
      cases a <;> cases v <;> simp_all [Kind.ofOp, Value.ofKind, Value.toOp]
    simp only [runOp, hx, Option.bind_some]
    exact runOp_ok as r (f x) vs h.2
  | [], _, _, _ :: _, h | _ :: _, _, _, [], h => by simp [Value.hasKinds] at h

/-- A row of lean/Ops/Table.lean. -/
def Fn.ofOps (as : List Ops.Ty) (r : Ops.Ty) (f : Ops.Fn as r) : Fn where
  args := as.map Kind.ofOp
  res := .ofOp r
  run := runOp as r f
  leaves := by simp only [List.all_map, List.all_eq_true]; intro a _; cases a <;> rfl
  scalar := by cases r <;> rfl
  ok := runOp_ok as r f

/-- Whether two references are to one object. -/
def Value.same : Value → Value → Bool
  | v, w => v.unbind == w.unbind

/-- Each value has one of a few forms by its kind, and the function gives one on each. -/
macro "fn_ok" : tactic => `(tactic| (
  intro vs h
  rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> simp only [Value.hasKinds, Bool.and_eq_true, Bool.false_eq_true, and_false, and_true] at h
  first
    | (cases a <;> simp_all [Value.ofKind]; done)
    | (cases a <;> cases b <;> simp_all [Value.ofKind]; done)))

/-- Those on values that no slot of 64 bits holds. -/
def Fn.others : List (String × Fn) := [
  ("text.length",
    { args := [.text .string], res := .int, run := fun | [.text _ s] => some (.int (.ofNat s.length)) | _ => none
      leaves := rfl, scalar := rfl, ok := by fn_ok }),
  -- By the numbers of the characters, as `String` compares in the engine.
  ("text.eq",
    { args := [.text .string, .text .string], res := .bool, run := fun | [.text _ a, .text _ b] => some (.bool (a == b)) | _ => none
      leaves := rfl, scalar := rfl, ok := by fn_ok }),
  ("text.less",
    { args := [.text .string, .text .string], res := .bool, run := fun | [.text _ a, .text _ b] => some (.bool (decide (a < b))) | _ => none
      leaves := rfl, scalar := rfl, ok := by fn_ok }),
  ("object.same",
    { args := [.cls .object, .cls .object], res := .bool, run := fun | [a, b] => some (.bool (a.same b)) | _ => none
      leaves := rfl, scalar := rfl, ok := by fn_ok }),
  ("handle.same",
    { args := [.handle, .handle], res := .bool, run := fun | [a, b] => some (.bool (a == b)) | _ => none
      leaves := rfl, scalar := rfl, ok := by fn_ok }),
  ("variant.isNil",
    { args := [.variant], res := .bool, run := fun | [v] => some (.bool (v == .variant .unit || v == .variant (.obj 0))) | _ => none
      leaves := rfl, scalar := rfl, ok := by fn_ok })]

def Fn.byName (n : String) : Option Fn :=
  match Prim.byName n with
  | some q => some (.ofPrim q)
  | none =>
    ((Ops.prims.find? (·.name == n)).map fun q => .ofOps q.args q.res q.eval) <|>
    ((Ops.checks.find? (·.name == n)).map fun q => .ofOps q.args .bool q.eval) <|>
    (Fn.others.find? (·.1 == n)).map (·.2)

/-- Some value of the kind, if it is a scalar one. -/
def Kind.scalar : Kind → Value
  | .bool => .bool false
  | .float => .float 0
  | .engine t => .engine t []
  | _ => .int 0

instance (k : Kind) : Inhabited { v : Value // k.isScalar = true → v.ofKind k = true } :=
  ⟨k.scalar, by cases k <;> simp [Kind.isScalar, Kind.scalar, Value.ofKind]⟩

/-- What the listed primitive `q`, whose name says nothing to Core-K, gives on
`vs`: always the same on the same values, and of the kind of its result. As
nothing else is known of it, the theorems hold for whatever the host computes. -/
opaque hostFn (k : Kind) (q : PrimDecl) (vs : List Value) : { v : Value // k.isScalar = true → v.ofKind k = true }

def hostVal (k : Kind) (q : PrimDecl) (vs : List Value) : Value := (hostFn k q vs).1

end CoreK
