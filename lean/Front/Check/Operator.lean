module

public import Front.Check.Cx
public import Front.Check.Choice
public import Front.Check.Host
public import Front.Check.Legal
public import Front.Check.Infer

public section

/-
Operators and subscripts (§3.5.1, §3.2.1, §3.2.4).

Both operands are worked out before the operator is chosen, and a literal among them waits for
the type of the other one where the rule says so: `xs == []`, `fs + [1]`, `[1] == Some([1.0])`. The items of an
array literal behind `in` and `%` are operands themselves. The language's own operators come
from the table (`Builtin.binary`), those of the engine's values from the view.

`and`, `or`, `not` and a comparison with `None` have two exits, or tell something of a value,
and belong to the part `tests`.
-/

namespace Check.Operator
open Types CoreK Out SyntaxKinds
open Builtin (Side of1 of2 negated)
open Choice (Candidate Builds)

abbrev int : Ty := .builtin .int
abbrev string : Ty := .builtin .string

section
variable (c : Cx) (at_ : Place)

/-! ## What there is for two types -/

/-- What a lookup has to be told of an operand. -/
def side (Δ : Env) (t : Ty) : Judge St Side := do
  match t with
  | .enum_ e _ =>
    let plain ← (.walk (fun v => .ok (v.hier.isPlainEnum e)) : Judge St Bool)
    return { type := t, plain }
  | .cls .. | .iface .. | .packedScene _ => return { type := t, object := true }
  | .param p => return { type := t, object := (Δ.bound? p).any fun b => !b.uppers.isEmpty }
  | _ => return { type := t }

/-- The candidate on operands of the types `ts`, if it takes them as they are. -/
def onTypes (ts : List Ty) (k : Candidate) (t : Ty) : Option (Form ts t) :=
  if h : k.wants = ts then if g : k.gives = t then some (h ▸ g ▸ k.form) else none else none

/-- The opposite of what `k` answers. -/
def opposite (k : Candidate) : Option Candidate :=
  if h : k.gives = bool then some { wants := k.wants, gives := _, form := negated (h ▸ k.form : Form k.wants bool) } else none

/-- The engine's operator on just these types, where a case of an enum is its number. -/
def ofHost (op : BinaryOp) (l r : Side) : Judge St (Option Candidate) := do
  let .builtin a := l.number | return none
  let .builtin b := r.number | return none
  let rows ← Judge.fact (.operators false op.code a)
  let some (_, t) := rows.find? fun (x, _) => x.any (·.ty = .builtin b) | return none
  return (Builtin.Host.binary op a b t.ty).bind fun e => (e.onTwo l.number r.number).map fun f =>
    { wants := [l.type, r.type], gives := _
      form := .on (.cons (l.asNumber (.arg 0)) (.cons (r.asNumber (.arg 1)) .nil)) f }

/-- The layers of `Option` around a type, and what is inside. -/
abbrev peel (t : Ty) := t.peel

/-- Asks for `t` to have the ability `cap`. Without it there is no such operator, which `why` says; of a type
parameter it is said what its constraints lack. -/
def has (why : Issue) (t : Ty) (cap : Cap) : Judge St Unit :=
  if t matches .param _ then cap_2_7_2_1 c.Δ at_ t cap
  else .demand (Front.mayHave c.Δ cap.facet t) why at_

/-- `l op r` on values of just these types, where neither gets layers of `Option` to be like the
other; `none` if there is no such operator. `op` is not one that is the opposite of another. -/
def plain (op : BinaryOp) (l r : Ty) : Judge St (Option Candidate) := do
  let a ← side c.Δ l
  let b ← side c.Δ r
  let why : Issue := .noOperator op l r
  -- Cases of two enums are not to be compared, though both are numbers.
  if a.plain && b.plain && l ≠ r && op matches .equal | .less | .lessEqual | .greater | .greaterEqual then return none
  -- Two values of a type parameter have an order if its constraints say so, whatever else it is.
  let (a, b) := if l = r && l matches .param _ && op matches .less | .lessEqual | .greater | .greaterEqual then
    ({ a with object := false }, { b with object := false }) else (a, b)
  -- Only arrays of one type add up.
  if l ≠ r && op matches .add && l matches .array _ && r matches .array _ then return none
  -- Beside a `Variant` a case of an enum is a value like any other.
  let (a, b) := if l = .variant || r = .variant then ({ a with plain := false }, { b with plain := false }) else (a, b)
  match Builtin.binary op a b with
  | [] => ofHost op a b
  | e :: _ =>
    let ts : List Ty := match e.vars, op, r with
      | 0, _, _ => []
      | _, .in_, .dict k v => [k, v]
      | _, .in_, .array s => [l, s]
      | _, .add, .array t => [t]
      | _, _, _ => [l]
    for ask in e.asks do if let .has i cap := ask then has c at_ why (ts.getD i .void) cap
    return (e.form ts 2).map fun form => { wants := _, gives := _, form }

/-! ## `==`, the one comparison

`x == y`, `x in xs`, and what looks for an item, as `xs.find(x)`, all ask `equal`, or `equalTo` where one of
the two can be `None` (§3.2.4, §3.5.1). -/

/-- As what the engine has for both of them. -/
def equalBare (b : Builtin) (l r : Ty) : Judge St (Option (Form [l, r] bool)) := do
  let bare (t : Ty) : Judge St (Option (How t (.builtin b))) := do
    if e : t = .builtin b then return some (e ▸ .same) else
    has c at_ (.noOperator .equal l r) t .native
    return toBare t (.builtin b)
  let h ← bare l
  let k ← bare r
  let f ← plain c at_ .equal (.builtin b) (.builtin b)
  return do
    let f ← onTypes [.builtin b, .builtin b] (← f) bool
    return .on (.cons ((← h).form (.arg 0)) (.cons ((← k).form (.arg 1)) .nil)) f

/-- The bare type that one of these is, and the other one can be handed over as. -/
def bareBeside : (l r : Ty) → Option Builtin
  | .array _, .builtin .bareArray | .builtin .bareArray, .array _ => some .bareArray
  | .dict .., .builtin .bareDict | .builtin .bareDict, .dict .. => some .bareDict
  | .func false .., .builtin .bareCallable | .builtin .bareCallable, .func false .. => some .bareCallable
  | _, _ => none

/-- A signal and a bare one, by a rule of their own (§4.4.2). -/
def equalSignal : (l r : Ty) → Option (List Ty × Form [l, r] bool)
  | .signal () ps, .builtin .bareSignal => some (ps, of2 (sameRaw ps) (.arg 0) (.arg 1))
  | .builtin .bareSignal, .signal () ps => some (ps, of2 (sameRaw ps) (.arg 1) (.arg 0))
  | _, _ => none

/-- On values that are no optional ones. A container and a function are compared with a bare one as what the
engine has for them. -/
def equalInside (l r : Ty) : Judge St (Option (Form [l, r] bool)) := do
  if let some b := bareBeside l r then return ← equalBare c at_ b l r
  if let some (ps, f) := equalSignal l r then
    .each (ps.map (has c at_ (.noOperator .equal l r) · .native))
    return some f
  return (← plain c at_ .equal l r).bind (onTypes [l, r] · bool)

private theorem peeled (t : Ty) : layers t.peel.1 t.peel.2 = t := by
  cases t <;> try rfl
  exact congrArg TyN.option (peeled _)

private theorem more (t : Ty) (n : Nat) : layers n t = layers (n + t.peel.1) t.peel.2 := by
  induction n with
  | zero => rw [Nat.zero_add, layers, peeled]
  | succ n ih => rw [Nat.succ_add]; exact congrArg TyN.option ih

/-- Align the outer option layers before applying a comparison at the two payload types. -/
def aligned (l r : Ty) (f : Form [l.peel.2, r.peel.2] bool) : Form [l, r] bool :=
  if h : l.peel.2 = l ∧ r.peel.2 = r then
    cast (congrArg (fun ts => Form ts bool) (by rw [h.1, h.2])) f
  else
    let m := max l.peel.1 r.peel.1
    let lift (t : Ty) (h : t.peel.1 ≤ m) (x : Form [l, r] t) : Form [l, r] (layers m t.peel.2) :=
      let e : layers (m - t.peel.1) t = layers m t.peel.2 := by rw [more t, Nat.sub_add_cancel h]
      e ▸ (How.layers (m - t.peel.1)).form x
    let a := lift l (Nat.le_max_left ..) (.arg 0)
    let b := lift r (Nat.le_max_right ..) (.arg 1)
    .on (.cons a (.cons b .nil)) (under f m)

def equal (l r : Ty) (numbers : Bool := false) : Judge St (Option (Form [l, r] bool)) := do
  let a := l.peel.2
  let b := r.peel.2
  if a = .variant || b = .variant then
    if a ≠ .variant then has c at_ (.noOperator .equal a b) a .native
    if b ≠ .variant then has c at_ (.noOperator .equal a b) b .native
    return some (withVariant l r (numbers || l != .variant && r != .variant))
  return (← equalInside c at_ a b).map (aligned l r)

/-- `x == None` for an `x` of the type `t`, if it can be that. -/
def isNone (t : Ty) : Option (Form [t] bool) := Builtin.isNone t

/-- One of the two that are compared: a value of a type, or `None`. -/
inductive Operand where
  | none_
  | of (t : Ty)
  deriving DecidableEq, Inhabited

/-- What it is made as. Nobody reads a `None`, which is only asked for. -/
def Operand.type : Operand → Ty
  | .none_ => .option bool
  | .of t => t

def Operand.said : Operand → Ty
  | .none_ => .option .void
  | .of t => t

/-- `x == y` for the operands `i` and `j`. -/
def equalTo {Γ : List Ty} (x y : Operand) (i j : Nat) : Judge St (Option (Form Γ bool)) := do
  match x, y with
  | .none_, .none_ => return some (.bool true)
  | .of t, .none_ => return alone t i
  | .none_, .of t => return alone t j
  | .of t, .of u =>
    let f ← equal c at_ t u
    return do
      let f ← f
      if a : Γ[i]? = some t then if b : Γ[j]? = some u then some (.on (.cons (.arg i a) (.cons (.arg j b) .nil)) f) else none else none
where
  alone (t : Ty) (i : Nat) : Option (Form Γ bool) := do
    let f ← isNone t
    if a : Γ[i]? = some t then some (.on (.cons (.arg i a) .nil) f) else none

/-- The type of the items of `t`, among which something is looked for by `==`. -/
def itemOf : Ty → Option Ty
  | .array s => some s
  | .builtin .bareArray => some .variant
  | .builtin b => b.elem?.map .builtin
  | _ => none

/-- `l op r` on values of these types; `none` if there is no such operator. `left` is the place of the first. -/
def find (left : Place) (op : BinaryOp) (l r : Ty) : Judge St (Option Candidate) :=
  match op with
  | .equal => same
  | .notEqual => (·.bind opposite) <$> same
  | .in_ => inside
  | .notIn => (·.bind opposite) <$> inside
  | op => plain c at_ op l r
where
  same : Judge St (Option Candidate) := do return (← equal c at_ l r (numbers := true)).map fun f => { wants := _, gives := _, form := f }
  /-- Each item of `r` is compared as `==` does it (§3.2.4). -/
  inside : Judge St (Option Candidate) := do
    match itemOf r with
    | some s => if (← equal c at_ l s).isNone then return none
    | none =>
      -- A text looks for a text, and an object for the name of a property (§3.5.1).
      if r matches .builtin .string | .builtin .stringName || (← side c.Δ r).object then
        if !(l matches .builtin .string | .builtin .stringName) then .refuse (.mismatch l string) left
    plain c at_ .in_ l r

/-! ## The items of an array literal -/

/-- One value among those that a text formats: a number or a value of the engine as it is, and
any other as the text that `str` makes of it (§6.4.2). -/
def formatted {Γ : List Ty} (s : Side) (x : Form Γ s.type) : Form Γ .variant :=
  if h : s.type = .variant then h ▸ x
  else if s.plain then of1 (Library.variant_of s.number) (s.asNumber x)
  else match s.type, x with
    | .builtin .bareArray, x => shown x
    | .builtin .bareDict, x => shown x
    | .builtin b, x => of1 (Library.variant_of (.builtin b)) x
    | _, x => shown x
where
  shown {t : Ty} (x : Form Γ t) : Form Γ .variant := of1 (Library.variant_of string) (of1 (Library.value_text t) x)

/-- `text % [a, b, ...]`, where the text is the first operand, and `ts` are the others. -/
def format (l : Builtin) (ts : List Side) : Option Candidate := do
  let Γ := .builtin l :: ts.map (·.type)
  let text ← Builtin.asText (Γ := Γ ++ [.array .variant]) l (.arg 0 (by simp [Γ]))
  have last : (Γ ++ [(.array .variant : Ty)])[Γ.length]? = some (.array .variant) := by simp
  let rec push : Nat → List Side → Option (Form (Γ ++ [.array .variant]) string)
    | _, [] => some (of2 Library.text_format text (.arg Γ.length last))
    | i, t :: ts =>
      if h : (Γ ++ [(.array .variant : Ty)])[i]? = some t.type then
        (push (i + 1) ts).map (.seq (of2 (Library.array_push .variant) (.arg Γ.length last) (formatted t (.arg i h))))
      else none
  return { wants := Γ, gives := _, form := .keep (.row (Library.array_new .variant) .nil) (← push 1 ts) }

/-- `text % x` for one value `x`, or an array of them. -/
def formatOne (l : Builtin) (r : Side) : Judge St (Option Candidate) :=
  let on (r : Ty) (x : Form [.builtin l, r] (.array .variant)) : Option Candidate :=
    (Builtin.asText (Γ := [.builtin l, r]) l (.arg 0)).map fun t => { wants := _, gives := _, form := of2 Library.text_format t x }
  match r.type with
  | .array .variant => return on _ (.arg 1)
  | .builtin .bareArray => return on _ (of1 Builtin.asArray (.arg 1))
  | .array (.builtin b) =>
    return (Builtin.asText (Γ := [.builtin l, .array (.builtin b)] ++ [.builtin .bareArray]) l (.arg 0)).map fun t =>
      { wants := [.builtin l, .array (.builtin b)], gives := _
        form := .keep (of1 (Library.value_encode_array (.array (.builtin b))) (.arg 1)) (of2 Library.text_format t (of1 Builtin.asArray (.arg 2))) }
  | .array _ => Check.unwritten "calls" at_
  | _ => return format l [r]

/-- What looks for an item in an array that is written there, as `[1, "a"].find(v)`. `x in [1, "a"]` is `has`. -/
inductive Search where
  | has | find | rfind | count | erase
  deriving DecidableEq, Repr, Inhabited

def Search.ofWord (n : NameId) : Option Search :=
  if n = Front.Word.has then some .has else if n = Front.Word.find then some .find else if n = Front.Word.rfind then some .rfind
  else if n = Front.Word.count then some .count else if n = Front.Word.erase then some .erase else none

/-- It can be told where to begin. -/
def Search.begins (s : Search) : Bool := s matches .find | .rfind

/-- What the method `x` does with an array that is written before the dot, item by item (§3.2.4): `[1, "a"].find(v)`.
So the array gets no type. `begins`: it is told where to begin. -/
def search? (x : NameId) (begins : Bool) : Syntax.Expr → Option Search
  | .array .. => (Search.ofWord x).filter fun s => !begins || s.begins
  | _ => none

def Search.gives : Search → Ty
  | .has => bool
  | .find | .rfind | .count => int
  | .erase => .void

section
variable {Γ : List Ty}

def when {t : Ty} (e : Form Γ bool) (a b : Form Γ t) : Form Γ t :=
  .if_ e ((List.append_nil Γ).symm ▸ a) ((List.append_nil Γ).symm ▸ b)

/-- The place of the first of `es` that holds, and -1 without one. `es` stand with their places. -/
def first : List (Int64 × Form Γ bool) → Form Γ int
  | [] => .int (-1)
  | (i, e) :: es => when e (.int i) (first es)

/-- The result, where `es` say of each item whether it is the one. `from_` is where it is told to begin
(§4.5.1). -/
def Search.form (s : Search) (es : List (Form Γ bool)) (from_ : Option (Form Γ int)) : Form Γ s.gives :=
  let n : Int64 := .ofNat es.length
  let all := es.zipIdx.map fun (e, i) => (Int64.ofNat i, e)
  match s with
  | .has => es.foldr (fun e rest => match rest with | .bool false => e | rest => when e (.bool true) rest) (.bool false)
  | .count => es.foldr (fun e rest => of2 (core .addInt) (when e (.int 1) (.int 0)) rest) (.int 0)
  | .erase => .unit
  | .find => match from_ with
    | none => first all
    | some b => when (of2 (core .ltInt) b (.int 0)) (.int (-1)) <|
        first (all.map fun (i, e) => (i, when (of2 (core .leInt) b (.int i)) e (.bool false)))
  | .rfind =>
    match es, from_ with
    | [], _ => .int (-1)
    | _, none => first all.reverse
    | _, some b =>
      let b := when (of2 (core .ltInt) b (.int 0)) (of2 (core .addInt) b (.int n)) b
      let b := when (of2 (core .ltInt) b (.int 0)) (.int (n - 1)) (when (of2 (core .leInt) (.int n) b) (.int (n - 1)) b)
      first (all.reverse.map fun (i, e) => (i, when (of2 (core .leInt) (.int i) b) e (.bool false)))

end

/-! ## The types of the operands -/

/-- One of the values that an expression can come out as: `Some(a if c else b)` is `Some(a) if c else Some(b)` (§3.2.1). -/
structure Arm where
  value : Shape
  /-- How often `Some` stands around it. -/
  somes : Nat := 0

def Arm.isNone (a : Arm) : Bool := a.value matches .none _

/-- It is never `None`, by its type or as a literal. -/
def Arm.isThere (a : Arm) : Bool :=
  match a.value with
  | .none _ => false
  | .val _ t _ => t.ty.layerCount = 0
  | _ => true

def armsOf : Shape → List Arm
  | .some _ s => (armsOf s).map fun a => { a with somes := a.somes + 1 }
  | .cond _ a b => armsOf a ++ armsOf b
  | s => [{ value := s }]

/-- `None` is written in one of its arms. -/
def writesNone (s : Shape) : Bool := (armsOf s).any (·.isNone)

/-- `None` is written in it, and no `Some` around it. Built with more layers than an item wants, its value still tells which one
that item is compared with (`forItem`): in `Some(None)` the layers could not be told apart any more. -/
def deepens (s : Shape) : Bool := writesNone s && (armsOf s).all (·.somes == 0)

/-- It is built for the type of its place: a literal, a choice of such ones, or `None`. `Ok(0)` alone does not say what its
error is. -/
def waits (s : Shape) : Bool := (armsOf s).all fun a => !(a.value matches .val ..)

/-- How far what stands there has a type by itself, which a literal beside it is built for (§3.2.1): not at all, for want of
another one, or as a value. -/
def weight (s : Shape) : Judge St Nat := do
  if !waits s then return 2
  return if (← commonOf c.Δ [s]).isNone then 0 else 1

/-- `s` says what its neighbour `t` is built for. Two literals that both have a type say nothing of each other (§3.2.1). -/
def leads (s t : Shape) : Judge St Bool := do
  if !waits t || (t matches .none _) || (s matches .none _) then return false
  return (← weight c t) < (← weight c s)

/-- A literal takes its inner type from the other operand. A written `None` needs one layer. -/
def levelled (s : Shape) (t : Ty) : Ty :=
  let arms := armsOf s
  let mixed := !arms.all (·.isNone)
  let own (a : Arm) : Nat := if a.isNone && mixed then 1 else t.peel.2.ownLayer
  Ty.atDepth ((arms.map fun a => a.somes + own a).foldl max t.layerCount) t.peel.2

/-- `s`, a `t`, is compared with a `u`. A `None` that is written in it is the outermost one of the type with the layers of both
(§3.5.1), so it cannot get these layers from outside. -/
def raised (Δ : Env) (s : Shape) (t u : Ty) : Ty :=
  if !writesNone s then t
  else if t.peel.2 == .variant && mayBeNullable Δ u.peel.2 then
    Ty.atDepth (max t.layerCount (u.layerCount + 1)) .variant
  else if u.peel.2 == .variant && mayBeNullable Δ t.peel.2 && t.layerCount < u.layerCount then u
  else Ty.atDepth (max t.layerCount u.layerCount) t.peel.2

def isComparison (op : BinaryOp) : Bool :=
  op matches .equal | .notEqual | .less | .lessEqual | .greater | .greaterEqual

/-- What a literal on the left is for, or with `right` one on the right, with a `t` on the other side. -/
def targetOf (op : BinaryOp) (right : Bool) (t : Ty) : Option Ty :=
  if isComparison op then some t
  else if op matches .in_ | .notIn then
    if right then none else match t with
      | .dict k _ => some k
      | .builtin .bareDict => some .variant
      | t => itemOf t
  else if op matches .add then match t with
    | .array _ | .builtin .bareArray => some t
    | .builtin b => if b.elem?.isSome then some t else none
    | _ => none
  else none

/-- The type that `s` has by itself. -/
def own (s : Shape) : Judge St Ty :=
  match s with
  | .val _ t _ => pure t.ty
  | s => together c.where_ s.at_ [s]

/-- What `s` is compared as with a `t`. -/
def beside (s : Shape) (t : Ty) : Judge St Ty := do
  if waits s then return levelled s t else return raised c.Δ s (← own c s) t

/-- The types of both operands. A literal gets that of the other one if that `leads`, or its own. -/
def types (op : BinaryOp) (l r : Shape) : Judge St (Ty × Ty) := do
  let (a, b) ←
    if ← leads c l r then
      let t ← own c l
      pure (t, ← other r true t)
    else if ← leads c r l then
      let t ← own c r
      pure (← other l false t, t)
    else .both (own c l) (own c r)
  return ((targetOf op false b).elim a (raised c.Δ l a), (targetOf op true a).elim b (raised c.Δ r b))
where
  other (s : Shape) (right : Bool) (t : Ty) : Judge St Ty :=
    match targetOf op right t with
    | some t => pure (levelled s t)
    | none => own c s

end

/-! ## The steps -/

/-- `k` with the operands that it wants. The type it gives has no names of signals. -/
def ready (c : Cx) (n : UInt32) (ss : List Shape) (k : Candidate) (view : Option View := none) (peers : List Ty := []) : Judge St ((t : View) × Ready ss t) := do
  let some how ← Choice.buildAll c.where_ ss k.wants peers | .stop (.syntax n)
  let t := view.getD k.gives.unnamed
  if h : k.gives = t.ty then return ⟨t, k, how, h⟩ else .stop (.syntax n)

/-- `k` on the operands as they are. -/
def whole (c : Cx) (n : UInt32) (ss : List Shape) (k : Candidate) (view : Option View := none) (peers : List Ty := []) : Judge St ((t : View) × Use ss t) := do
  let ⟨t, r⟩ ← ready c n ss k view peers
  return ⟨t, .whole r⟩

/-- The types of `es`, each worked out by itself. -/
def eachOwn (c : Cx) : List Shape → Judge St (List Ty)
  | [] => pure []
  | s :: ss => do
    let one : Judge St Ty := do
      let t ← own c s
      if t = .void then .refuse .noValue (c.at_ s.at_) else return t
    let (t, ts) ← .both one (eachOwn c ss)
    return t :: ts

/-- `x` as one of the types that the items want it as, where they are one but for the layers of `Option` that `==` puts around it
by itself (§3.5.1). Each of `pairs` is `x` as it stands beside an item, and that item. With `None` written in `x`, the layers say
which one that is. They change nothing beside an item that is always there, nor beside `None` if no other arm can be missing. -/
def oneOf (x : Shape) (pairs : List (Operand × Shape)) : Option Operand :=
  let ts := (pairs.map (·.1)).eraseDups
  let depth (t : Operand) : Nat := t.type.layerCount
  if ts.length = 1 then ts.head?
  else if ((ts.map fun t => (peel t.type).2).eraseDups).length != 1 then none
  else if deepens x then
    ts.find? fun t => ts.all fun u => depth u ≤ depth t
  else if writesNone x then
    let same (e : Shape) : Bool := if e matches .none _ then (armsOf x).all fun a => a.isNone || a.isThere else (armsOf e).all (·.isThere)
    match ((pairs.filter fun p => !same p.2).map (·.1)).eraseDups with
    | [] => ts.head?
    | [t] => some t
    | _ => none
  else ts.find? fun t => ts.all fun u => depth t ≤ depth u

/-- A conditional built at the greatest requested depth. A layer added
outside an existing value is always Some. An empty one came from a
written None and is empty at the item's requested depth too. -/
private def emptyAt : (t : Ty) → Option Ty → Option (Form [] t)
  | .option t, some (.option u) => some (.row (nativeOption (.option u) t) (.cons (.row makeNone .nil) .nil))
  | .option _, _ => some (.row makeNone .nil)
  | .variant, _ => some Builtin.null
  | _, _ => none

private def forItem (t : Ty) (peer : Option Ty) : (u : Ty) → Option (Form [u] t)
  | .option u => do
    let empty ← emptyAt t peer
    let present : Form [.option u, u] t ←
      if h : TyN.option u = t then pure (.arg 0 (by simp [h]))
      else (forItem t peer u).map fun f => .on (.cons (.arg 1) .nil) f
    return .case (.arg 0) .option (.cons (.on .nil empty) (.cons present .nil))
  | u => if h : u = t then some (.arg 0 (by simp [h])) else none

/-- Looks for `x`, the first operand, among the items in `pairs` behind it, and after them stands where to begin, if
`begins`. -/
def among (c : Cx) (at_ : Place) (s : Search) (needle : Shape) (x : Operand) (pairs : List (Operand × Operand)) (nodes : List UInt32) (begins : Bool) : Judge St Candidate := do
  let Γ := x.type :: pairs.map (·.2.type) ++ (if begins then [int] else [])
  let rec go : Nat → List (Operand × Operand) → Judge St (List (Form Γ bool))
    | _, [] => pure []
    | i, (want, t) :: ts => do
      let at_ := ((nodes[i - 1]?).map c.at_).getD at_
      let peer := if Choice.openEmpty c.Δ needle want.type t.type then some t.type else none
      let f ← if peer.isSome || deepens needle && want.type.layerCount < x.type.layerCount then do
          let some how := if deepens needle then forItem want.type peer x.type else none | Check.unwritten "calls" at_
          let f ← equalTo c at_ (Γ := [want.type, t.type]) want t 0 1
          pure (f.bind fun f => do
            let y ← Builtin.seen Γ i t.type
            return Form.on (.cons (.on (.cons (.arg 0) .nil) how) (.cons y .nil)) f)
        else equalTo c at_ (Γ := Γ) x t 0 i
      match f with
      | some f => return f :: (← go (i + 1) ts)
      | none => .refuse (.noOperator .equal x.said t.said) at_
  let es ← go 1 pairs
  let from_ : Option (Form Γ int) := if h : Γ[pairs.length + 1]? = some int then if begins then some (.arg _ h) else none else none
  return { wants := Γ, gives := _, form := s.form es from_ }

/-- `x` looked for among the items `es` of an array that is written there. Each item is an operand of `==` beside `x`, whatever
the others are (§3.2.4). -/
def search (c : Cx) (at_ : Place) (s : Search) (x : Shape) (es : List Shape) (begins : Bool) : Judge St Candidate := do
  let alone (s : Shape) : Judge St Operand := do
    if s matches .none _ then return .none_
    match ← eachOwn c [s] with
    | [t] => return .of t
    | _ => .stop (.syntax s.at_)
  let sides ← es.mapM fun e => return (e, ← leads c e x, ← leads c x e)
  -- Only what is not built for the other one is asked for a type.
  let (own, items) ← .both
    (if !es.isEmpty && sides.all (·.2.1) then pure .none_ else alone x)
    (go (fun (e, _, led) => if led then pure .none_ else alone e) sides)
  let pairs : List (Operand × Operand) := (sides.zip items).map fun ((e, says, led), item) =>
    let own : Operand := if says then .of (levelled x item.type) else own
    let item : Operand := if led then .of (levelled e own.type) else item
    match own, item with
    | .of t, .of u => (.of (raised c.Δ x t u), .of (raised c.Δ e u t))
    | _, _ => (own, item)
  -- As several types it would have to be built for each of them where it stands (§4.1.1 point 1, §4.3.1).
  let some built := if pairs.isEmpty then some own else oneOf x ((pairs.map (·.1)).zip es) | Check.unwritten "calls" at_
  among c at_ s x built pairs (es.map (·.at_)) begins
where
  go {α : Type} (f : α → Judge St Operand) : List α → Judge St (List Operand)
    | [] => pure []
    | s :: ss => do
      let (x, xs) ← .both (f s) (go f ss)
      return x :: xs

private def searchPeers (k : Candidate) (count : Nat) : List Ty :=
  .void :: List.replicate count (k.wants.headD .void)

/-- `s`, a `t`, is a signal that the engine does not know, beside a `u` that is one of the engine's: no such
one stands for it. -/
def isHidden (s : Shape) (t u : Ty) : Bool :=
  match s, (peel t).2, (peel u).2 with
  | .val _ _ from_, .signal .., .builtin .bareSignal => from_.signal == .hidden
  | _, _, _ => false

/-- What the `i`-th operator of the node `n` is on operands of these shapes, which are those of `l`
and `r`. -/
def binaryOf (c : Cx) (n l r : UInt32) (op : BinaryOp) (i : Nat) : (ss : List Shape) → Judge St ((t : View) × Use ss t) :=
  let at_ : Place := ⟨c.site.piece, .operator n (.ofNat i)⟩
  let refuse {α : Type} (a b : Ty) : Judge St α := .refuse (.noOperator op a b) at_
  fun
      | [x, .array m es] => do
        match op with
        | .in_ | .notIn => do
          let k ← search c at_ .has x es false
          let some k := if op matches .in_ then some k else opposite k | .stop (.syntax n)
          asItems x es k
        | .modulo => do
          let [t] ← eachOwn c [x] | .stop (.syntax n)
          let .builtin b := t | refuse t (.array .void)
          let ts ← eachOwn c es
          let some k := format b (← ts.mapM (side c.Δ)) | refuse t (.array .void)
          asItems x es k
        | _ => two at_ [x, .array m es] x (.array m es)
      | [x, y] => two at_ [x, y] x y
      | _ => .stop (.syntax n)
where
  asItems {m : UInt32} (x : Shape) (es : List Shape) (k : Candidate) : Judge St ((t : View) × Use [x, .array m es] t) := do
    let peers := if op == .modulo then [] else searchPeers k es.length
    let ⟨t, r⟩ ← ready c n (x :: es ++ []) k (peers := peers)
    return ⟨t, .items r⟩
  two (at_ : Place) (ss : List Shape) (x y : Shape) : Judge St ((t : View) × Use ss t) := do
    let whole (k : Option Candidate) (a b : Ty) : Judge St ((t : View) × Use ss t) := do
      let some k := k | .refuse (.noOperator op a b) at_
      let peers := match op with
        | .equal | .notEqual => [b, a]
        | .in_ | .notIn => (itemOf b).toList
        | _ => []
      Operator.whole c n ss k (peers := peers)
    if x matches .none _ || y matches .none _ then
      -- `None` is asked for, and has no type to be compared by.
      let of (s : Shape) : Judge St Operand := if s matches .none _ then pure .none_ else .of <$> own c s
      let (a, b) ← .both (of x) (of y)
      match op, a, b with
      | .equal, _, _ | .notEqual, _, _ => do
        let k : Option Candidate := (← equalTo c at_ (Γ := [a.type, b.type]) a b 0 1).map fun f => { wants := _, gives := _, form := f }
        whole (if op matches .equal then k else k.bind opposite) a.said b.said
      | .in_, .none_, .of t | .notIn, .none_, .of t => do
        let some s := targetOf op false t | .refuse (.noOperator op a.said t) at_
        if (isNone s).isNone then .refuse (.noOperator op a.said t) at_
        whole (← find c at_ (c.at_ l) op s t) a.said t
      | _, _, _ => .refuse (.noOperator op a.said b.said) at_
    else
    let (a, b) ← types c op x y
    if a = .void || b = .void then .refuse .noValue (c.at_ (if a = .void then l else r))
    if isHidden x a b || isHidden y b a then .refuse (.noOperator op a b) at_
    whole (← match op, a with
      | .modulo, .builtin .string => do formatOne at_ .string (← side c.Δ b)
      | .modulo, .builtin .stringName => do formatOne at_ .stringName (← side c.Δ b)
      | _, _ => find c at_ (c.at_ l) op a b) a b

mutual

/-- Whether `s` can fit a parameter type `p` that may contain open variables of its own. -/
def fitsOpenParam (Δ : Env) (s : Shape) (p : Ty) (exact : Bool := false) : Judge St Bool := do
  if exact then
    match s with
    | .val _ t _ => return t.ty == p
    | _ => return false
  if Infer.settled p then return ← Choice.fits Δ s p
  match p with
  | .param _ => return !(s matches .val _ .void _)
  | .array q => match s with
    | .array _ es => fitsOpenParamAll Δ es q
    | .val _ (.array u) _ => fitsOpenParam Δ (.val 0 u {}) q
    | .val _ (.builtin .bareArray) _ => fitsOpenParam Δ (.val 0 .variant {}) q
    | .cond _ a b => return (← fitsOpenParam Δ a (.array q)) && (← fitsOpenParam Δ b (.array q))
    | _ => return false
  | .dict a b => match s with
    | .dict _ ks vs => return (← fitsOpenParamAll Δ ks a) && (← fitsOpenParamAll Δ vs b)
    | .val _ (.dict k v) _ => return (← fitsOpenParam Δ (.val 0 k {}) a) && (← fitsOpenParam Δ (.val 0 v {}) b)
    | .val _ (.builtin .bareDict) _ => return (← fitsOpenParam Δ (.val 0 .variant {}) a) && (← fitsOpenParam Δ (.val 0 .variant {}) b)
    | .cond _ x y => return (← fitsOpenParam Δ x (.dict a b)) && (← fitsOpenParam Δ y (.dict a b))
    | _ => return false
  | .option q => match s with
    | .none _ => return true
    | .some _ inner => fitsOpenParam Δ inner q
    | .val _ (.option u) _ => fitsOpenParam Δ (.val 0 u {}) q
    | .cond _ x y => return (← fitsOpenParam Δ x (.option q)) && (← fitsOpenParam Δ y (.option q))
    | _ => fitsOpenParam Δ s q
  | .result a b => match s with
    | .ok _ inner => fitsOpenParam Δ inner a
    | .err _ inner => fitsOpenParam Δ inner b
    | .val _ (.result u e) _ => return (← fitsOpenParam Δ (.val 0 u {}) a) && (← fitsOpenParam Δ (.val 0 e {}) b)
    | .cond _ x y => return (← fitsOpenParam Δ x (.result a b)) && (← fitsOpenParam Δ y (.result a b))
    | _ => return false
  | _ => match s with
    | .val _ (.builtin _) _ => return false
    | _ => return true
termination_by (sizeOf p, sizeOf s)

def fitsOpenParamAll (Δ : Env) (ss : List Shape) (p : Ty) : Judge St Bool := do
  match ss with
  | [] => return true
  | s :: rest => return (← fitsOpenParam Δ s p) && (← fitsOpenParamAll Δ rest p)
termination_by (sizeOf p, sizeOf ss + 1)

end

/-- Whether an operand shape (settled or carrying an open type) can take `cand` in an operator. -/
def openMatches (c : Cx) (s : Shape) (cand : Ty) (forCall : Bool := false) (exact : Bool := false) : Judge St Bool := do
  if Infer.shapeSettled s then
    if forCall then return ← fitsOpenParam c.Δ s cand exact
    let t? : Option Ty ← match s with
      | .val _ t _ => pure (some t.ty)
      | _ => commonOf c.Δ [s]
    let some t := t? | return false
    if t == cand then return true
    if cand == .builtin .int then
      return (← side c.Δ t).plain
    return false
  match s with
  | .cond _ a b =>
    -- What both arms can become. A number that is written there can become a `float` too.
    if !(← if Infer.shapeSettled a then fitsOpenParam c.Δ a cand exact else openMatches c a cand forCall exact) then return false
    if Infer.shapeSettled b then fitsOpenParam c.Δ b cand exact else openMatches c b cand forCall exact
  | .val m (.param ⟨⟨0xFFFFFFFE, 0xFFFFFFFF⟩, _⟩) _ =>
    let ts ← Judge.look fun s : St => .ok (s.choices m)
    return ts.isEmpty || (← ts.anyM fun t => fitsOpenParam c.Δ (.val m t.unnamed {}) cand exact)
  | .val _ (.param ⟨⟨0xFFFFFFFE, m⟩, j⟩) _ =>
    let (ex, sources) ← Infer.openSources c.where_ m j
    match ex with
    | some t =>
      if forCall then fitsOpenParam c.Δ (.val 0 t.unnamed {}) cand exact
      else if t == cand then return true
      else if cand == .builtin .int then return (← side c.Δ t).plain
      else return false
    | none => sources.allM (fitsOpenParam c.Δ · cand exact)
  | _ => fitsOpenParam c.Δ s cand exact
termination_by structural s

private def allBuiltins : List Builtin := .bareArray :: Front.builtinNames.map (·.2)

private def numericType (c : Cx) (t : Ty) : Judge St Bool := do
  if t matches .builtin .int | .builtin .float then return true
  return (← side c.Δ t).plain

inductive PrelimArg where
  | shape (s : Shape)
  | oneOf (ts : List Ty)

def gotHasOpen : Got → Bool
  | .val t => !Infer.settled t.ty
  | .waits s => !Infer.shapeSettled s
  | .made m => !Infer.settled m.type.ty
  | .no _ => false

def hasPrelim (s : St) (n : UInt32) : Bool :=
  gotHasOpen (s.slot n).got || !(s.choices n).isEmpty

def prelimArg (n : UInt32) : Judge St PrelimArg := do
  match ← Judge.look fun s : St => .ok (s.choices n) with
  | [] => return .shape (← Step.shape n)
  | ts => return .oneOf ts

def prelimMatches (c : Cx) (a : PrelimArg) (cand : Ty) (forCall : Bool := false) (exact : Bool := false) : Judge St Bool :=
  match a with
  | .shape s => openMatches c s cand forCall exact
  | .oneOf ts => ts.anyM fun t => openMatches c (.val 0 t.unnamed {}) cand forCall exact

private def addUnique (t : Ty) (cur : Option (Option Ty)) : Option (Option Ty) :=
  match cur with
  | none => some (some t)
  | some (some prev) => if prev == t then some (some prev) else some none
  | some none => some none

private def unwrapUnique : Option (Option Ty) → Option Ty
  | some (some t) => some t
  | _ => none

private def openBinary (c : Cx) (op : BinaryOp) (x y : PrelimArg) : Judge St (List Ty × Option Ty × Option Ty) := do
  if op matches .equal | .notEqual then
    return ([bool], none, none)
  if op matches .less | .lessEqual | .greater | .greaterEqual then
    let checkSide (known : Shape) (open_ : PrelimArg) : Judge St (List Ty) := do
      let t? ← match known with | .val _ t _ => pure (some t.ty) | _ => commonOf c.Δ [known]
      let some t := t? | return []
      if ← numericType c t then
        if ← prelimMatches c open_ (.builtin .float) (forCall := true) then return [bool] else return []
      if t matches .builtin .string | .builtin .stringName then
        if ← prelimMatches c open_ (.builtin .string) (forCall := true) then return [bool] else return []
      let hasOrd : Bool ← Judge.walk fun v => .ok (Front.mayHave c.Δ .ord t v)
      if hasOrd then
        if ← prelimMatches c open_ t (forCall := true) then return [bool] else return []
      return []
    match x, y with
    | .shape sx, _ => if Infer.shapeSettled sx then return (← checkSide sx y, none, none)
    | _, _ => pure ()
    match y with
    | .shape sy => if Infer.shapeSettled sy then return (← checkSide sy x, none, none)
    | _ => pure ()
    return ([bool], none, none)
  if op matches .in_ | .notIn then
    return ([bool], none, none)
  if op matches .bitAnd | .bitOr | .bitXor | .shiftLeft | .shiftRight then
    if (← prelimMatches c x int) && (← prelimMatches c y int) then return ([int], some int, some int)
    else return ([], none, none)
  if op matches .add then
    if (x matches .shape (.array ..)) || (y matches .shape (.array ..)) then return ([], none, none)
    if let .shape sx := x then
      if Infer.shapeSettled sx then
        if let .val _ (.array t) _ := sx then
          return if ← prelimMatches c y (.array t.ty) (forCall := true) then ([.array t.ty], none, some (.array t.ty)) else ([], none, none)
    if let .shape sy := y then
      if Infer.shapeSettled sy then
        if let .val _ (.array t) _ := sy then
          return if ← prelimMatches c x (.array t.ty) (forCall := true) then ([.array t.ty], some (.array t.ty), none) else ([], none, none)
    let xOpen := match x with | .shape sx => !Infer.shapeSettled sx | .oneOf _ => false
    let yOpen := match y with | .shape sy => !Infer.shapeSettled sy | .oneOf _ => false
    if xOpen && yOpen then
      let anyArr : Ty := .array (.param ⟨⟨0xFFFFFFFE, 0⟩, 0⟩)
      if (← prelimMatches c x anyArr (forCall := true)) && (← prelimMatches c y anyArr (forCall := true)) then
        return ([], none, none)
  let leftBuiltins : List Builtin ← match x with
    | .oneOf ts =>
      let bs ← ts.filterMapM fun t => match t with
        | .builtin b => pure (some b)
        | t => return if (← side c.Δ t).plain then some .int else none
      pure bs.eraseDups
    | .shape sx =>
      if Infer.shapeSettled sx then
        let t? ← match sx with | .val _ t _ => pure (some t.ty) | _ => commonOf c.Δ [sx]
        match t? with
        | some (.builtin b) => pure [b]
        | some t => if (← side c.Δ t).plain then pure [.int] else pure []
        | none => pure []
      else
        allBuiltins.filterM fun b => openMatches c sx (.builtin b)
  let mut results : List Ty := []
  let mut lhsU : Option (Option Ty) := none
  let mut rhsU : Option (Option Ty) := none
  for a in leftBuiltins do
    let mut pairs : List (Ty × Ty) := []
    if op == .modulo && (a == .string || a == .stringName) then
      if !(y matches .shape (.val _ .void _)) then
        if !results.contains string then results := results ++ [string]
        lhsU := addUnique (.builtin a) lhsU
        rhsU := some none
      continue
    if a == .int || a == .float then
      if op matches .add | .subtract | .multiply | .divide | .power then
        pairs := pairs ++ [(.builtin .int, if a == .int then int else .builtin .float), (.builtin .float, .builtin .float)]
      else if op == .modulo && a == .int then
        pairs := pairs ++ [(.builtin .int, int)]
    else if op == .add && (a == .string || a == .stringName) then
      pairs := pairs ++ [(.builtin .string, string), (.builtin .stringName, string)]
    else if op == .add && a == .bareArray then
      pairs := pairs ++ [(.builtin .bareArray, .builtin .bareArray)]
    let hostRows ← Judge.fact (.operators false op.code a)
    for (rhs?, res) in hostRows do
      if let some rhs := rhs? then
        if !pairs.any (·.1 == rhs.ty) then
          pairs := pairs ++ [(rhs.ty, res.ty)]
    for (b, res) in pairs do
      if ← prelimMatches c y b then
        if !results.contains res then results := results ++ [res]
        lhsU := addUnique (.builtin a) lhsU
        rhsU := addUnique b rhsU
  return (results, unwrapUnique lhsU, unwrapUnique rhsU)

private def openUnary (c : Cx) (op : UnaryOp) (x : PrelimArg) : Judge St (List Ty × Option Ty) := do
  if op == .bitNot then
    return if ← prelimMatches c x int then ([int], some int) else ([], none)
  let mut results : List Ty := []
  let mut opU : Option (Option Ty) := none
  for a in allBuiltins do
    if !(← prelimMatches c x (.builtin a)) then continue
    let res? : Option Ty ← match Builtin.unary op { type := .builtin a } with
      | some e => pure (some (e.result []))
      | none =>
        let rows ← Judge.fact (.operators true op.code a)
        pure (rows.head?.map (·.2.ty))
    if let some r := res? then
      if !results.contains r then results := results ++ [r]
      opU := addUnique (.builtin a) opU
  return (results, unwrapUnique opU)

/-- The `i`-th operator of the node `n`, on the values of `l` and `r`. Its result is that of `n`
so far. -/
def binary (c : Cx) (n l r : UInt32) (op : BinaryOp) (i : Nat) : Step :=
  if c.inside.gives.isSome then
    Step.parts n i [l, r] (binaryOf c n l r op i)
  else
    Step.on id fun s =>
      if hasPrelim s l || hasPrelim s r then
        Step.put (do openBinary c op (← prelimArg l) (← prelimArg r)) fun res s =>
          match res with
          | .ok (rs, lHint?, rHint?) =>
            let s := match lHint? with | some t => s.hintOpen l t | none => s
            let s := match rHint? with | some t => s.hintOpen r t | none => s
            match rs with
            | [t] => s.put n { s.slot n with got := .val t.unnamed, choices := [] }
            | _ => s.put n { s.slot n with got := .no (.syntax n), choices := rs }
          | .error e => s.put n { s.slot n with got := .no e, choices := [] }
      else
        Step.parts n i [l, r] (binaryOf c n l r op i)

/-- What the call `n` of the method `s` is on an array that is written there, whose items are operands. The
shapes are those of what is looked for, of the array, and of where to begin. -/
def searchOf (c : Cx) (n : UInt32) (s : Search) : (ss : List Shape) → Judge St ((t : View) × Use ss t)
  | x :: .array _ es :: more => do
    if !(more.length = 0 || s.begins && more.length = 1) then .stop (.syntax n)
    let k ← search c (c.at_ n) s x es !more.isEmpty
    let ⟨t, r⟩ ← ready c n (x :: es ++ more) k (peers := searchPeers k es.length)
    return ⟨t, .items r⟩
  | _ => .stop (.syntax n)

/-- `[...].find(x)` and its kin at `n`: what the nodes `x`, `array` and `from_` give. -/
def searches (c : Cx) (n array x : UInt32) (from_ : List UInt32) (s : Search) : Step :=
  Step.parts n 0 (x :: array :: from_) (searchOf c n s)

/-- What `op` is on an operand of this shape, which is that of `e`. -/
def unaryOf (c : Cx) (n e : UInt32) (op : UnaryOp) (ss : List Shape) : Judge St ((t : View) × Use ss t) := do
      let [x] := ss | .stop (.syntax n)
      let t ← match x with | .val _ t _ => pure t.ty | s => together c.where_ s.at_ [s]
      if t = .void then .refuse .noValue (c.at_ e)
      let found : Option Builtin.Entry ← match Builtin.unary op (← side c.Δ t), t with
        | some e, _ => pure (some e)
        | none, .builtin b =>
          (fun rows : List (Option View × View) => rows.head?.bind fun (_, r) => Builtin.Host.unary op b r.ty) <$>
            Judge.fact (.operators true op.code b)
        | none, _ => pure none
      match found.bind fun e => (e.form [] 1).map fun f => ({ wants := _, gives := _, form := f } : Candidate) with
      | some k => whole c n ss k
      | none => .refuse (.noUnary op t) (c.at_ n)

/-- `op e`. -/
def unary (c : Cx) (n e : UInt32) (op : UnaryOp) : Step :=
  if c.inside.gives.isSome then
    Step.parts n 0 [e] (unaryOf c n e op)
  else
    Step.on id fun s =>
      if hasPrelim s e then
        Step.put (do openUnary c op (← prelimArg e)) fun res s =>
          match res with
          | .ok (rs, hint?) =>
            let s := match hint? with | some t => s.hintOpen e t | none => s
            match rs with
            | [t] => s.put n { s.slot n with got := .val t.unnamed, choices := [] }
            | _ => s.put n { s.slot n with got := .no (.syntax n), choices := rs }
          | .error r => s.put n { s.slot n with got := .no r, choices := [] }
      else
        Step.parts n 0 [e] (unaryOf c n e op)

/-- The item selected by a subscript, whether the expression reads or assigns it. -/
def element (c : Cx) (base : UInt32) (t : View) : Judge St Element := do
  if let some i := Builtin.index t.ty then
    let view := match t with | .array v | .dict _ v => some v | _ => none
    return { key := i.key, read := i.read, view
             update := match i.write with | some put => .inside put | none => .readonly }
  if let .builtin b := t then
    if let some r := (← .fact (.builtin b)).index then
      if let some read := Builtin.Host.item b r.ty then
        let put : Form [.builtin b, int, r.ty] (.builtin b) :=
          Builtin.of3 (Builtin.Host.row (Builtin.Host.named b "with_axis")) (.arg 0) (.arg 1) (.arg 2)
        return { key := int, read, view := some r, update := .replace put }
  .refuse (.notIterable t.ty .subscript) (c.at_ base)

/-- What `base[index]` reads. -/
def subscriptOf (c : Cx) (n base : UInt32) (ss : List Shape) : Judge St ((t : View) × Use ss t) := do
  let [.val _ t _, _] := ss | .stop (.syntax n)
  let e ← element c base t
  whole c n ss { wants := _, gives := _, form := e.read } e.view

/-- `base[index]`, read. -/
def subscript (c : Cx) (n base index : UInt32) : Step :=
  Step.parts n 0 [base, index] (subscriptOf c n base)

/-- `base.x` at `n`, which is `base["x"]`, read. The key is what stands behind the dot. -/
def entry (c : Cx) (n base : UInt32) (x : NameId) : Step :=
  Step.operation n 0 (do return [← Step.shape base, .val n (.builtin (← Literal.nameKey x).1) {}]) fun ss =>
    .moved (c.at_ n) ⟨c.site.piece, .name n⟩ (subscriptOf c n base ss)

end Check.Operator
