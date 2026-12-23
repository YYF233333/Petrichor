import Types.Dec.Meet

/-! Deciding conversion, comparison and `as`. -/

namespace Types
namespace Conv

def widens (H : Hier) : Ty → Ty → Bool
  | .builtin .int, .builtin .float
  | .builtin .vector2i, .builtin .vector2
  | .builtin .vector3i, .builtin .vector3
  | .builtin .vector4i, .builtin .vector4
  | .builtin .rect2i, .builtin .rect2
  | .builtin .string, .builtin .stringName
  | .builtin .stringName, .builtin .string
  | .builtin .string, .builtin .nodePath
  | .builtin .nodePath, .builtin .string
  | .builtin .bool, .builtin .int
  | .builtin .bool, .builtin .float
  | .builtin .basis, .builtin .transform3D
  | .builtin .transform2D, .builtin .transform3D
  | .builtin .transform3D, .builtin .projection => true
  | .enum_ e _, .builtin .int | .enum_ e _, .builtin .float => H.isPlainEnum e
  | _, _ => false

def toHost (H : Hier) (Δ : Env) (o : Origin) : Ty → Bool
  | .signal _ ps | .option (.signal _ ps) =>
    o.signal == .host && ps.all (has H Δ .native)
  | t => has H Δ .native t

def goesBare (H : Hier) (Δ : Env) (s t : Ty) : Bool :=
  match s, t with
  | .array _, .builtin .bareArray | .dict .., .builtin .bareDict => has H Δ .native s
  | _, _ => false

def atom (H : Hier) (Δ : Env) (o : Origin) (s t : Ty) : Option ConvKind :=
  if s = .void then none
  else if s = t then some .same
  else if keeps H Δ s t then some .upcast
  else if widens H s t then some .widen
  else if t == .variant && toHost H Δ o s then some .toVariant
  else if goesBare H Δ s t then some .toBare
  else match s, t with
    | .func .., .builtin .bareCallable => if has H Δ .native s then some .toBare else none
    | .signal .., .builtin .bareSignal => if toHost H Δ o s then some .toBare else none
    | _, _ => none

/-- For a nullable Variant target, the placement of layers already present
must be independent of the type substituted for a parameter (03:21). -/
def room (H : Hier) (Δ : Env) (n : Nat) (s t : Ty) : Bool :=
  n == 0 || t != .variant || s == .variant || has H Δ .notNil s

/-- Carry the kind up from the payloads to avoid a fresh upcast search at each level. -/
def preserves (k : ConvKind) : Bool := k == .same || k == .upcast

def layers (n m : Nat) (k : ConvKind) : ConvKind :=
  if n == m && preserves k then k else .option

def arms (k l : ConvKind) : ConvKind :=
  if k == .same && l == .same then .same
  else if preserves k && preserves l then .upcast
  else .result

def side (k : ConvKind) : ConvKind := if preserves k then k else .settled

private theorem peel_size (t : Ty) : sizeOf t.peel.2 ≤ sizeOf t := by
  induction t using TyN.peel.induct with
  | case1 t ih => simp only [TyN.peel, TyN.option.sizeOf_spec]; omega
  | case2 t h => rw [TyN.peel]; exact Nat.le_refl _; exact h

end Conv

open Conv in
/-- The rule by which `s` converts to `t`, if one does (`Conv`). -/
def conv (H : Hier) (Δ : Env) (o : Origin) (s t : Ty) : Option ConvKind :=
  match s, t with
  | s, .option b =>
    let n := s.peel.1
    let m := b.peel.1 + 1
    if n ≤ m && room H Δ n s.peel.2 b.peel.2 then
      (conv H Δ o s.peel.2 b.peel.2).map (layers n m)
    else none
  | .result a e, .result b f => do
    let k ← conv H Δ {} a b
    let l ← conv H Δ {} e f
    return arms k l
  -- `Settled[void]` is no more than itself.
  | .settled a, .settled b => if a = b then some .same else (conv H Δ {} a b).map side
  | s, t => atom H Δ o s t
termination_by sizeOf t
decreasing_by
  · have := peel_size b; simp; omega
  all_goals simp <;> omega

namespace Conv

def numbers (H : Hier) (s t : Ty) : Bool :=
  (s.isNumber || t.isNumber) && H.isNumeric s && H.isNumeric t

def originAllows (o : Origin) : Ty → Bool
  | .signal .. => o.signal != .hidden
  | _ => true

def target (Δ : Env) : Ty → Bool
  | .void | .option _ => false
  | .param p => Meet.object Δ (.param p)
  | _ => true

def labels (H : Hier) : Ty → Bool
  | .variant | .builtin _ | .cls _ [] | .option (.cls _ []) => true
  | .enum_ (.engine o n) [] => H.isPlainEnum (.engine o n)
  | _ => false

def view (H : Hier) (Δ : Env) (s t : Ty) : Bool :=
  match t with
  | .builtin _ => s == .variant
  | .enum_ (.engine o n) [] => s == .variant && H.isPlainEnum (.engine o n)
  | .array u => (s == .variant || s == .builtin .bareArray) && labels H u
  | .dict k v =>
    -- A label suffices for storage. Check the extra key condition before the value.
    (s == .variant || s == .builtin .bareDict) &&
      labels H k && has H Δ .key k && labels H v
  | .func false .. => s == .variant || s == .builtin .bareCallable
  | .signal _ ps => (s == .variant || s == .builtin .bareSignal) && ps.all (has H Δ .native)
  | _ => Meet.object Δ t && (s == .variant || (Meet.object Δ s && canMeet H Δ s t))

end Conv

open Conv

/-- Decides `Eqable`. -/
def eqable (H : Hier) (Δ : Env) (o o' : Origin) (s t : Ty) : Bool :=
  let a : Ty := s.peel.2
  let b : Ty := t.peel.2
  (a == b && a != .void) || numbers H a b || (a.isText && b.isText) ||
    (Meet.object Δ a && Meet.object Δ b) ||
    (a == .variant && toHost H Δ o' b) || (b == .variant && toHost H Δ o a) ||
    goesBare H Δ b a || goesBare H Δ a b

/-- Decides `Orderable`. -/
def orderable (H : Hier) (Δ : Env) (s t : Ty) : Bool :=
  (s == t && has H Δ .ord s) || numbers H s t || (s.isText && t.isText)

/-- Decides `Encodes`. -/
def encodes (H : Hier) (Δ : Env) (o : Origin) (t : Ty) : Bool :=
  originAllows o t.peel.2 && has H Δ .data t

/-- The type of `e as t` for `e` of type `s`, if it is legal (`CastsTo`). -/
def castsTo (H : Hier) (Δ : Env) (s t : Ty) : Option Ty :=
  if target Δ t then
    let a := s.peel.2
    if keeps H Δ a t then some (if s.peel.1 = 0 then t else .option t)
    else if view H Δ a t then some (.option t)
    else none
  else none

end Types
