import Front.Check.Flow
import Front.Check.Literal
import Front.Check.Sample
import Front.Sample

/-
Ways of the flow and the places where they meet (Check/Meet.lean, Check/Local.lean): code that
`Check.Fit` accepts, and what is known of a local behind it. The programs are put together from
steps. Each has its parameters as the locals 0, 1, ... and gives back the local 1.
-/

namespace Problems.Table.Ways
open Check Out Types
open Front.Sample (legal)

local infixr:60 " ≫ " => Step.seq

def cx : Cx :=
  { N := Sample.names, here := here legal { piece := .body ⟨⟨2, 0⟩, .func⟩, decl := ⟨2, 0⟩, self := false }, decl := "f" }

def boolT : View := .builtin .bool
def intT : View := .builtin .int
def strT : View := .builtin .string
def item : View := .cls (.engine Front.Word.RefCounted) []
def object : View := .cls (.engine Front.Word.Object) []

/-- The name of the `i`-th local. -/
def name (i : Nat) : NameId := .ofNat i

def params : List View → (i : Nat) → List (Option Any) → St → St
  | t :: ts, i, v :: vs, s =>
    params ts (i + 1) vs <| s.declare
      { decl := { name := name i, kind := .param, node := 0 }, type := .ok t, constant := .error (.syntax 0), alias := .ok none }
      { empty := .ok false, held := .ok {} } v
  | _, _, _, s => s

def anys : {ts : List Ty} → Vals ts → List (Option Any)
  | _, .nil => []
  | _, .cons v vs => some ⟨_, v⟩ :: anys vs

/-- The state behind `m`. -/
def after (ts : List View) (m : Step) : St := m.run legal (params ts 0 (ts.map fun _ => none) {})

/-- Why the code of `m` does not keep the rules, if it does not. The local 1 is given back. -/
def unfit (ts : List View) (m : Step) : Option String :=
  let t := (ts.getD 1 .void).ty
  (Sample.written (ps := ts.map TyN.ty) (t := t) fun vs w =>
    let s := m.run legal (params ts 0 (anys vs) { code := w })
    match s.flow.vals.getD 1 none with
    | some ⟨_, v⟩ => match v.checked t with
      | some v => (v, s.code)
      | none => (nothing t, (s.code.stop (.code (.gap (.syntax 1) []))))
    -- No way leads here.
    | none => (nothing t, s.code)).2

/-- The node `n` reads the local `x`. -/
def get (n : UInt32) (x : LocalId) (t : View) : Step :=
  .leaf n (α := fun _ => Unit) (pure ⟨t, ()⟩) fun t _ vals => pure ((vals.getD x none).bind fun v => v.2.checked t.ty)

def set (x : LocalId) (n : UInt32) (m : Step) : Step := cx.statement n (.seq m (.assign cx.N x s!"x{x}" n (cx.loc n)))

/-- `if c: yes else: no`, where the local 0 is `c`. -/
def if_ (n : UInt32) (yes no : Step) : Step :=
  let after : Way := ⟨n, .after⟩
  let t : Way := ⟨n, .yes⟩
  let f : Way := ⟨n, .no⟩
  cx.region after (cx.region f (cx.region t (get n 0 boolT ≫ .split n t f) ≫ yes ≫ .leave after) ≫ no ≫ .leave after)

def lit (n : UInt32) (l : Syntax.Literal) : Step := Literal.literal cx n l

/-! ## A local that is assigned on some of the ways -/

-- if c: x = 1
#guard unfit [boolT, intT] (if_ 10 (set 1 11 (lit 11 (.int 1))) .stay) = none
-- if c: x = "a"
#guard unfit [boolT, strT] (if_ 10 (set 1 11 (lit 11 (.string "a"))) .stay) = none
-- if c: x = y elif c: x = "a"
#guard unfit [boolT, strT, strT] (if_ 10 (set 1 11 (get 11 2 strT)) (if_ 20 (set 1 21 (lit 21 (.string "a"))) .stay)) = none
#guard unfit [boolT, item, item] (if_ 10 (set 1 11 (get 11 2 item)) .stay ≫ if_ 20 .stay (set 1 21 (get 21 2 item))) = none

/-! ## A local declared inside -/

def var_ (d : UInt32) (x : LocalId) (n : UInt32) (t : View) (m : Step) : Step :=
  .declare cx.N { name := name x, kind := .var, node := d } s!"x{x}" n (cx.loc n) (pure t) m

-- if c: var y := x; x = y
#guard unfit [boolT, item] (if_ 10 (.scope (var_ 12 2 13 item (get 13 1 item) ≫ set 1 14 (get 14 2 item))) .stay) = none

/-! ## Many ways

The parser takes 256 levels, and a chain of `elif` is one of them. -/

/-- `if c: x = "a" elif c: x = "a" ...`, with one place where all of them meet. -/
def chain (n : Nat) : Step :=
  let after : Way := ⟨10, .after⟩
  let arm (i : Nat) : Step :=
    let k : UInt32 := .ofNat (20 + 3 * i)
    cx.region ⟨k, .no⟩ (cx.region ⟨k, .yes⟩ (get k 0 boolT ≫ .split k ⟨k, .yes⟩ ⟨k, .no⟩) ≫ set 1 (k + 1) (lit (k + 1) (.string "a")) ≫ .leave after)
  cx.region after (.each ((List.range n).map arm) ≫ .leave after)

/-- `if c: if c: ... x = "a"`. -/
def nest : Nat → Step
  | 0 => set 1 11 (lit 11 (.string "a"))
  | n + 1 => if_ (.ofNat (20 + n)) (nest n) .stay

mutual

/-- How many parts the code has. -/
def count : Code → Nat
  | .atom _ => 1
  | .values es | .op _ es _ | .jump _ es | .ret es | .gap _ es => counts es + 1
  | .let_ _ a b | .seq a b => count a + count b + 1
  | .scope _ e | .await e _ | .fail _ e | .replace _ e => count e + 1
  | .case e arms => count e + countArms arms + 1
  | .join defs e => countDefs defs + count e + 1

def counts : List Code → Nat
  | [] => 0
  | e :: es => count e + counts es

def countArms : List (String × List CoreE.EVar × Code) → Nat
  | [] => 0
  | (_, _, e) :: rest => count e + countArms rest

def countDefs : List (CoreE.Label × List CoreE.JParam × Code) → Nat
  | [] => 0
  | (_, _, e) :: rest => count e + countDefs rest

end

def size (m : Step) : Nat :=
  let s := after [boolT, strT] m
  count (Emit.finish s.code.leads (s.code.fold (.values [])))

#guard unfit [boolT, strT] (chain 300) = none
#guard unfit [boolT, strT] (nest 250) = none
#guard size (chain 300) - size (chain 200) = size (chain 200) - size (chain 100)
#guard size (nest 240) - size (nest 160) = size (nest 160) - size (nest 80)

end Problems.Table.Ways
