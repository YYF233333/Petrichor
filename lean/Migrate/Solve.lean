import Migrate.Ends
import Types.Dec.Order
import Types.Dec.Cap
import Std.Data.TreeMap.Lemmas

/-! Computing one round of migration. -/

namespace Migrate
open Types

/-- The choices an array holds, one per slot. -/
def choices (a : Array Choice) : Choices := fun s => a[s]?.getD .undecided

namespace Solve

def obj : Ty → Bool
  | .cls .. | .iface .. | .packedScene _ => true
  | _ => false

def optional : Ty → Bool
  | .option _ => true
  | _ => false

def optSub (H : Hier) (s t : Ty) : Bool :=
  match t with
  | .option u => obj s && sub H [] s u
  | _ => false

/-- The type of GDScript for a function or a signal, whatever its signature. -/
def wide : Ty → Option Ty
  | .func false .. => some (.builtin .bareCallable)
  | .signal .. => some (.builtin .bareSignal)
  | _ => none

/-- The host can hold `s`, a signal if it is one that the host may see. -/
def crosses (H : Hier) : Ty → Bool
  | .signal _ ps => ps.all (has H [] .native)
  | s => has H [] .native s

def accepts (H : Hier) (t s : Ty) : Bool :=
  (if hasFunc s then s == t else keeps H [] s t) ||
  optSub H s t ||
  ((t == Kind.array.bare && Kind.array.holds s || t == Kind.dict.bare && Kind.dict.holds s ||
    wide s == some t) && crosses H s)

def acceptsValue (H : Hier) (t : Ty) : Value → Bool
  | .of s => accepts H t s
  | .null => optional t
  | _ => false

def grows (H : Hier) (s t : Ty) : Bool :=
  sub H [] s t ||
  optSub H s t ||
  (t == Kind.array.bare && Kind.array.holds s) ||
  (t == Kind.dict.bare && Kind.dict.holds s) ||
  match s, t with
  | .option a, .option b => (!obj a || obj b) && grows H a b
  | .array a, .array b | .task a, .task b | .settled a, .settled b => grows H a b
  | .dict a c, .dict b d | .result a c, .result b d => grows H a b && grows H c d
  | .func .., .builtin .bareCallable => true
  | .func a ps qs r u, .func a' ps' qs' r' v =>
    a == a' && r == r' && ps.length == ps'.length && qs.length == qs'.length &&
      (ps.zip ps').attach.all (fun x => grows H x.val.1 x.val.2) &&
      (qs.zip qs').attach.all (fun x => grows H x.val.1 x.val.2) && grows H u v
  | _, _ => false
termination_by sizeOf s
decreasing_by
  all_goals simp
  all_goals first
    | omega
    | (have h : sizeOf x.val.1 < sizeOf _ := List.sizeOf_lt_of_mem (List.of_mem_zip x.property).1; omega)

def allowed (p : Part) : Ty → Bool
  | .iface .. => false
  | .signal .. | .record .. => p != .whole
  | _ => true

theorem smaller_child {c t : Ty} (h : c ∈ t.children) : sizeOf c < sizeOf t := by
  cases t <;> simp [TyN.children] at h ⊢
  case func =>
    rcases h with rfl | m | m | m
    · omega
    · have := List.sizeOf_lt_of_mem m; omega
    · have := List.sizeOf_lt_of_mem m; omega
    · simp [m]; omega
  all_goals first
    | (have := List.sizeOf_lt_of_mem h; omega)
    | (subst c; omega)
    | (rcases h with rfl | rfl <;> omega)

def clean (p : Part) (t : Ty) : Bool :=
  allowed p t && t.children.attach.all (fun c => clean p c.val)
termination_by sizeOf t
decreasing_by exact smaller_child c.property

def fits (H : Hier) (p : Part) (t : Ty) : Bool :=
  t != .variant && clean p t && (p == .whole || has H [] .elem t) &&
    (p != .key || has H [] .key t)

/-- Test only class bases. A common interface is never a migration target. -/
def climb (H : Hier) (p : Part) (b : Ty) : Nat → Ty → Ty
  | 0, a => a
  | n+1, a =>
    if clean p a && sub H [] b a then a else
    match a with
    | .cls c args =>
      match H.cls? c with
      | some e =>
        match e.base with
        | some d => climb H p b n (d.ty.subst (.of e.typeParams args))
        | none => a
      | none => a
    | _ => a

/-- A root without a common nominal upper bound leaves just the bare scene. -/
def nominal (H : Hier) (p : Part) (a b : Ty) : Ty :=
  if !obj b || (a == b && clean p a) then a else
  match a, b with
  | .packedScene x, .packedScene y =>
    let z := nominal H p x y
    if clean p z && sub H [] x z && sub H [] y z then .packedScene z else H.scene
  | .packedScene _, _ => climb H p b (H.height H.scene) H.scene
  | .cls .., _ => climb H p b (H.height a) a
  | _, _ => a

/-- Only the covariant positions of Keeps vary inside these constructors.
When the first arm fails, no result can work. Yielding void makes the
acceptance check fail without looking up the other arm. -/
def covariant (H : Hier) (p : Part) (a b : Ty) : Ty :=
  match a, b with
  | .option x, .option y => .option (covariant H p x y)
  | .task x, .task y => .task (covariant H p x y)
  | .settled x, .settled y => .settled (covariant H p x y)
  | .result x z, .result y w =>
    let m := covariant H p x y
    if clean p m && keeps H [] x m && keeps H [] y m then .result m (covariant H p z w)
    else .void
  | _, _ => nominal H p a b

def liftObject (a b : Ty) : Ty := if obj a && optional b then .option a else a

def candidate (H : Hier) (p : Part) (a b : Ty) : Ty :=
  if Kind.array.holds a || Kind.array.holds b then Kind.array.bare
  else if Kind.dict.holds a || Kind.dict.holds b then Kind.dict.bare
  else match (wide a).or (wide b) with
  | some m => m
  | none => if hasFunc a then a else covariant H p (liftObject a b) (liftObject b a)

/-- A candidate exists for every pair with an upper bound. Check the two
inputs here so the search need not separately recognize incompatible shapes. -/
def pair (H : Hier) (p : Part) (a b : Ty) : Option Ty :=
  if a == b && fits H p a then some a else
  let m := candidate H p a b
  if accepts H m a && accepts H m b && fits H p m then some m else none

/-- No type seen yet, a current least type, or an irreconcilable value.
Keep null separately since null alone cannot decide the slot. -/
def add (H : Hier) (p : Part) (last : Bool) (st : Answer × Bool) (v : Value) : Answer × Bool :=
  match v with
  | .null => (st.1, true)
  | .open_ => if last then (.none, st.2) else st
  | .unknown => (.none, st.2)
  | .of t =>
    let next := match st.1 with
      | .none => Answer.none
      | .wait => (pair H p t t).elim Answer.none Answer.type
      | .type a => (pair H p a t).elim Answer.none Answer.type
    (next, st.2)

def nullable (H : Hier) (p : Part) (t : Ty) : Answer :=
  if optional t then .type t
  else if obj t && fits H p (.option t) then .type (.option t)
  else .none

def say (H : Hier) (p : Part) (last : Bool) (xs : List Value) : Answer :=
  match xs.foldl (add H p last) (.wait, false) with
  | (.type t, true) => nullable H p t
  | (a, _) => a

/-! ## Indexing facts and marking reachable slots -/

abbrev Index (α : Type) := Std.TreeMap Slot (List α)

def bucket {α : Type} (m : Index α) (s : Slot) : List α := m[s]?.getD []

def index {α : Type} (key : α → Slot) (xs : List α) : Index α :=
  xs.foldl (fun m x => m.insert (key x) (x :: bucket m (key x))) ∅

abbrev Graph := Slot → List Slot
abbrev Marks := Std.TreeMap Slot Slot

def neighbors (adj : Index (Slot × Slot)) : Graph :=
  fun s => (bucket adj s).map Prod.snd

/-- Each newly marked slot spends one unit. Skipping an old mark shortens
the stack. A flood finishes before the next seed can claim any slots. -/
def flood (next : Graph) (r : Slot) (fuel : Nat) (seen : Marks) (todo : List Slot) : Marks :=
  match todo with
  | [] => seen
  | s :: tail =>
    if s ∈ seen then flood next r fuel seen tail
    else match fuel with
      | 0 => seen
      | n + 1 => flood next r n (seen.insert s r) (next s ++ tail)
termination_by (fuel, todo.length)

def mark (n : Nat) (next : Graph) (roots : List Slot) : Marks :=
  roots.foldl (fun m r => flood next r n m [r]) ∅

variable {P : Type}

def flows (F : Facts P) : List (Slot × Slot) :=
  F.uses.toList.filterMap fun u => match u.fact with
    | .flow s => some (s, u.slot)
    | _ => none

def seeds (F : Facts P) (k : Kind) : List Slot :=
  (F.uses.toList.filter (fun u => u.fact == .fresh k)).map (·.slot)

abbrev Boxes := Slot → Kind → Bool

def boxes (F : Facts P) : Marks × Marks :=
  let adj := index Prod.fst (flows F)
  (mark F.size (neighbors adj) (seeds F .array), mark F.size (neighbors adj) (seeds F .dict))

def hasBox (m : Marks × Marks) : Boxes :=
  fun s k => match k with
    | .array => m.1.contains s
    | .dict => m.2.contains s

def boxed (B : Boxes) (s : Slot) : Bool := B s .array || B s .dict

def edges (F : Facts P) (B : Boxes) : List (Slot × Slot) :=
  let es := (flows F).filter (fun e => boxed B e.1)
  es ++ es.map Prod.swap

def groups (F : Facts P) (B : Boxes) : Marks :=
  let adj := index Prod.fst (edges F B)
  mark F.size (neighbors adj) (List.range F.size)

def leader (m : Marks) (s : Slot) : Slot := m[s]?.getD s

/-! ## Evidence shared by a group -/

abbrev Evidence := List (Fact Slot)

/-- Collect the shared evidence in one pass. Keep values separate by part
so an escape can rule out a typed container before we consult the hierarchy.
For a held type, remember the first and whether any other disagrees. -/
structure Shared where
  escaped : Bool := false
  held : Option (Ty × Bool) := none
  elems : List Value := []
  keys : List Value := []
  vals : List Value := []

def Shared.items (g : Shared) : Part → List Value
  | .elem => g.elems
  | .key => g.keys
  | .val => g.vals
  | .whole => []

def Shared.beside (g : Shared) : Ty → Shared
  | .array t => {g with elems := .of t :: g.elems}
  | .dict k v => {g with keys := .of k :: g.keys, vals := .of v :: g.vals}
  | _ => g

def hold (h : Option (Ty × Bool)) (t : Ty) : Option (Ty × Bool) :=
  match h with
  | none => some (t,false)
  | some (u,diff) => some (u,diff || t != u)

def mismatch (h : Option (Ty × Bool)) (u : Ty) : Bool :=
  h.any fun x => x.2 || x.1 != u

def record (B : Boxes) (σ : Choices) (g : Shared) : Fact Slot → Shared
  | .escapes => {g with escaped := true}
  | .held t => {g.beside t with held := hold g.held t}
  | .put .elem v => {g with elems := v :: g.elems}
  | .put .key v => {g with keys := v :: g.keys}
  | .put .val v => {g with vals := v :: g.vals}
  | .put .whole (.of t) => g.beside t
  | .flow s =>
    if boxed B s then g else
    match σ s with
    | .typed t => g.beside t
    | _ => g
  | _ => g

def collect (B : Boxes) (σ : Choices) (us : List (Use Slot P)) : Shared :=
  us.foldl (fun g u => record B σ g u.fact) {}

def badSlot (k : Kind) : Choice → Bool
  | .undecided => false
  | .variant => true
  | .typed t => !k.holds t

def unusable (last : Bool) : Answer → Bool
  | .wait => last
  | .none => true
  | .type _ => false

def assemble (last : Bool) (k : Kind) (ans : Part → Answer) : Value :=
  if k.parts.any (fun p => unusable last (ans p)) then .of k.bare
  else match k with
    | .array => match ans .elem with
      | .type t => .of (.array t)
      | _ => .open_
    | .dict => match ans .key, ans .val with
      | .type t, .type u => .of (.dict t u)
      | _, _ => .open_

def box (H : Hier) (σ : Choices) (last : Bool) (slots : List Slot)
    (g : Shared) (k : Kind) : Value :=
  if g.escaped || slots.any (fun s => badSlot k (σ s)) then .of k.bare
  else
    let ans p := say H p last (g.items p)
    let a := if k = .array then ans .elem else .wait
    let d := if k = .dict then ans .key else .wait
    let v := if k = .dict && !unusable last d then ans .val else .wait
    assemble last k (fun p => match p with
      | .elem => a
      | .key => d
      | _ => v)

structure Group where
  value : Kind → Value
  wrong : Ty → Bool
  deriving Inhabited

def group (H : Hier) (B : Boxes) (σ : Choices) (last : Bool) (slots : List Slot)
    (g : Shared) : Group :=
  let val k := if slots.any (fun s => B s k) then box H σ last slots g k else .open_
  let a := val .array
  let d := val .dict
  ⟨(fun k => match k with | .array => a | .dict => d), mismatch g.held⟩

structure Data where
  B : Boxes
  own : Slot → Evidence
  info : Slot → Group
  last : Bool

def data (H : Hier) (F : Facts P) (a : Array Choice) : Data :=
  let last := a.all (· != .undecided)
  let marks := boxes F
  let B := hasBox marks
  let labels := groups F B
  let rep := leader labels
  let slots := index rep (List.range F.size)
  let own := index Use.slot F.uses.toList
  let shared := index (fun u => rep u.slot) F.uses.toList
  let tab := Array.ofFn fun i : Fin F.size =>
    group H B (choices a) last (bucket slots i.val) (collect B (choices a) (bucket shared i.val))
  ⟨B, fun s => (bucket own s).map Use.fact, fun s => tab[rep s]?.getD default, last⟩

/-! ## Decisions at a single slot -/

def direct (B : Boxes) (σ : Choices) : Fact Slot → Option Value
  | .put .whole v => some v
  | .flow s => if !boxed B s || σ s == .variant then some (σ s).value else none
  | _ => none

def inputs (D : Data) (σ : Choices) (s : Slot) (val : Kind → Value) : List Value :=
  ((D.own s).filterMap (direct D.B σ)) ++
    ([Kind.array, .dict].filter (D.B s)).map val

def mayGrow (H : Hier) (c : Choice) (t : Ty) : Bool :=
  match c with
  | .typed u => grows H u t
  | _ => true

def fall (H : Hier) (D : Data) (σ : Choices) (s : Slot) : Choice :=
  let vs := inputs D σ s (fun k => .of k.bare)
  let ok (k : Kind) := !vs.isEmpty && vs.all (acceptsValue H k.bare) && mayGrow H (σ s) k.bare
  if ok .array then .typed Kind.array.bare
  else if ok .dict then .typed Kind.dict.bare
  else .variant

def raiseSlot (H : Hier) (D : Data) (σ : Choices) (s : Slot) : Choice :=
  if σ s = .variant then .variant else
  match say H .whole D.last (inputs D σ s (D.info s).value) with
  | .none => .variant
  | .type t => if mayGrow H (σ s) t then .typed t else fall H D σ s
  | .wait => if σ s = .undecided then .undecided else fall H D σ s

def badPut (H : Hier) (last : Bool) (t : Ty) : Fact Slot → Bool
  | .put p v => p != .whole && (v != .open_ || last) &&
      (partOf t p).any (fun u => !acceptsValue H u v)
  | _ => false

def clash (H : Hier) (D : Data) (σ : Choices) (s : Slot) : Bool :=
  match σ s with
  | .typed t =>
    ((D.B s .array && Kind.array.holds t || D.B s .dict && Kind.dict.holds t) &&
      (D.info s).wrong t) || (D.own s).any (badPut H D.last t)
  | _ => false

def fill (n : Nat) (f : Choices) : Array Choice := Array.ofFn fun i : Fin n => f i.val

def dropSlots (H : Hier) (D : Data) (σ : Choices) (n : Nat) (q : Slot → Bool) : Array Choice :=
  fill n fun s => if q s then fall H D σ s else σ s

end Solve

open Solve in
/-- The choices after a round, or nothing when the run is over. -/
def round {P : Type} (H : Hier) (F : Facts P) (a : Array Choice) : Option (Array Choice) :=
  let D := data H F a
  let σ := choices a
  let b := fill F.size (raiseSlot H D σ)
  if b ≠ a then some b
  else if (List.range F.size).any (clash H D σ) then
    some (dropSlots H D σ F.size (clash H D σ))
  else if D.last then none
  else some (dropSlots H D σ F.size fun s => σ s == .undecided)

end Migrate
