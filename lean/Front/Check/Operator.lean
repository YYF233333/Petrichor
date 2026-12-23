import Front.Check.Cx
import Front.Check.Choice
import Front.Check.Host
import Front.Check.Legal

/-
Operators and subscripts (§3.5.1, §3.2.1, §3.2.4).

Both operands are worked out before the operator is chosen, and a literal among them waits for
the type of the other one where the rule says so: `xs == []`, `fs + [1]`. The items of an
array literal behind `in` and `%` are operands themselves. The language's own operators come
from the table (`Builtin.binary`), those of the engine's values from the view.

`and`, `or`, `not` and a comparison with `None` have two exits, or tell something of a value,
and belong to the part `tests`.
-/

namespace Check.Operator
open Types CoreK Out SyntaxKinds
open Builtin (Side of1 of2 negated)
open Choice (Candidate Builds)

abbrev bool : Ty := .builtin .bool
abbrev string : Ty := .builtin .string

section
variable (c : Cx) (at_ : Place)

/-! ## What there is for two types -/

/-- What a lookup has to be told of an operand. -/
def side (Δ : Env) (t : Ty) : Judge St Side := do
  match t with
  | .enum_ e _ =>
    let plain ← (.walk (fun v => .ok (v.hier.isPlainEnum e)) fun m h => by rw [Front.plainEnum_same m e]; exact h : Judge St Bool)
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
def peel : Ty → Nat × Ty
  | .option t => let (n, u) := peel t; (n + 1, u)
  | t => (0, t)

/-- `==` under `n` layers of `Option` on both sides: the same layer is empty in both, or none is
and what is inside is equal. -/
def under {u v : Ty} (f : Form [u, v] bool) : (n : Nat) → Form [layers n u, layers n v] bool
  | 0 => f
  | n + 1 => .case (.arg 0) (fun _ => .option)
      (.cons (.case (.arg 1) (fun _ => .option) (.cons (.bool true) (.cons (.bool false) .nil)))
        (.cons (.case (.arg 1) (fun _ => .option) (.cons (.bool false)
          (.cons (.on (.cons (.arg 2) (.cons (.arg 3) .nil)) (under f n)) .nil))) .nil))

/-- Asks for `t` to have the ability `cap`. -/
def has (t : Ty) (cap : Cap) : Judge St Unit := cap_2_7_2_1 c.Δ at_ t cap

/-- `==` between a function and a `Callable`, or a signal and a `Signal`. The function is compared as the
engine has it, which it keeps its identity as (§6.3.3). -/
def withBare (l r : Ty) : Judge St (Option Candidate) := do
  let callable : Ty := .builtin .bareCallable
  match l, r with
  | .func false .., .builtin .bareCallable => do
    has c at_ l .native
    let raw : Form [l, callable] callable := of1 (Library.func_to_callable · l) (.arg 0)
    return (← asBare).map fun f => { wants := [l, callable], gives := _, form := .on (.cons raw (.cons (.arg 1) .nil)) f }
  | .builtin .bareCallable, .func false .. => do
    has c at_ r .native
    let raw : Form [callable, r] callable := of1 (Library.func_to_callable · r) (.arg 1)
    return (← asBare).map fun f => { wants := [callable, r], gives := _, form := .on (.cons (.arg 0) (.cons raw .nil)) f }
  | .signal () ps, .builtin .bareSignal => do
    .each (ps.map (has c at_ · .native))
    return some { wants := [.signal () ps, _], gives := bool, form := of2 (sameRaw ps) (.arg 0) (.arg 1) }
  | .builtin .bareSignal, .signal () ps => do
    .each (ps.map (has c at_ · .native))
    return some { wants := [_, .signal () ps], gives := bool, form := of2 (sameRaw ps) (.arg 1) (.arg 0) }
  | _, _ => return none
where
  asBare : Judge St (Option (Form [.builtin .bareCallable, .builtin .bareCallable] bool)) := do
    return (← ofHost .equal { type := .builtin .bareCallable } { type := .builtin .bareCallable }).bind (onTypes _ · bool)

/-- `l op r` on values of just these types, where neither gets layers of `Option` to be like the
other; `none` if there is no such operator. `op` is not one that is the opposite of another. -/
def plain (op : BinaryOp) (l r : Ty) : Judge St (Option Candidate) := do
  let a ← side c.Δ l
  let b ← side c.Δ r
  -- Cases of two enums are not to be compared, though both are numbers.
  if a.plain && b.plain && l ≠ r && op matches .equal | .less | .lessEqual | .greater | .greaterEqual then return none
  -- Two values of a type parameter have an order if its constraints say so, whatever else it is.
  let (a, b) := if l = r && l matches .param _ && op matches .less | .lessEqual | .greater | .greaterEqual then
    ({ a with object := false }, { b with object := false }) else (a, b)
  -- Only arrays of one type add up.
  if l ≠ r && op matches .add && l matches .array _ && r matches .array _ then return none
  if op matches .equal then
    if l = .variant && r ≠ .variant then has c at_ r .native
    if r = .variant && l ≠ .variant then has c at_ l .native
  -- Beside a `Variant` a case of an enum is a value like any other.
  let (a, b) := if l = .variant || r = .variant then ({ a with plain := false }, { b with plain := false }) else (a, b)
  match Builtin.binary op a b with
  | [] => match op with
    | .equal => match ← withBare c at_ l r with
      | some k => return some k
      | none => ofHost op a b
    | op => ofHost op a b
  | e :: _ =>
    let ts : List Ty := match e.vars, op, r with
      | 0, _, _ => []
      | _, .in_, .dict k v => [k, v]
      | _, .in_, .array s => [l, s]
      | _, .add, .array t => [t]
      | _, _, _ => [l]
    for ask in e.asks do if let .has i cap := ask then has c at_ (ts.getD i .void) cap
    return (e.form ts 2).map fun form => { wants := _, gives := _, form }

/-- `l == r`. The one with fewer layers of `Option` gets more of them around it. -/
def equal (l r : Ty) : Judge St (Option Candidate) := do
  if l = r then plain c at_ .equal l r else
  let (i, u) := peel l
  let (k, v) := peel r
  -- A container is compared with a bare one as a bare one.
  let (u, v) := match u, v with
    | .array _, .builtin .bareArray | .builtin .bareArray, .array _ => (.builtin .bareArray, .builtin .bareArray)
    | .dict .., .builtin .bareDict | .builtin .bareDict, .dict .. => (.builtin .bareDict, .builtin .bareDict)
    | u, v => (u, v)
  return (← plain c at_ .equal u v).bind fun k' => (onTypes [u, v] k' bool).map fun f =>
    { wants := [layers (max i k) u, layers (max i k) v], gives := _, form := under f _ }

/-- `x == None` for an `x` of the type `t`, if it can be that. -/
def isNone (t : Ty) : Option (Form [t] bool) := Builtin.isNone t

/-- `l op r` on values of these types; `none` if there is no such operator. -/
def find (op : BinaryOp) (l r : Ty) : Judge St (Option Candidate) :=
  match op with
  | .equal => equal c at_ l r
  | .notEqual => (·.bind opposite) <$> equal c at_ l r
  | .in_ => inside l r
  | .notIn => (·.bind opposite) <$> inside l r
  | op => plain c at_ op l r
where
  /-- Each item of `r` is compared as `==` does it (§3.2.4). -/
  inside (l r : Ty) : Judge St (Option Candidate) := do
    match r with
    | .array s => if (← equal c at_ l s).isNone then return none
    | .builtin b => match b.elem? with
      | some e => if (← equal c at_ l (.builtin e)).isNone then return none
      | none => pure ()
    | _ => pure ()
    plain c at_ .in_ l r

/-! ## The items of an array literal -/

/-- One value among those that a text formats: a number or a value of the engine as it is, and
any other as the text that `str` makes of it (§6.4.2). -/
def formatted {Γ : List Ty} (s : Side) (x : Form Γ s.type) : Form Γ .variant :=
  if h : s.type = .variant then h ▸ x
  else if s.plain then of1 (Library.variant_of · s.number) (s.asNumber x)
  else match s.type, x with
    | .builtin .bareArray, x => shown x
    | .builtin .bareDict, x => shown x
    | .builtin b, x => of1 (Library.variant_of · (.builtin b)) x
    | _, x => shown x
where
  shown {t : Ty} (x : Form Γ t) : Form Γ .variant := of1 (Library.variant_of · string) (of1 (Library.value_text · t) x)

/-- `text % [a, b, ...]`, where the text is the first operand, and `ts` are the others. -/
def format (l : Builtin) (ts : List Side) : Option Candidate := do
  let Γ := .builtin l :: ts.map (·.type)
  let text ← Builtin.asText (Γ := Γ ++ [.array .variant]) l (.arg 0 (by simp [Γ]))
  have last : (Γ ++ [(.array .variant : Ty)])[Γ.length]? = some (.array .variant) := by simp
  let rec push : Nat → List Side → Option (Form (Γ ++ [.array .variant]) string)
    | _, [] => some (of2 Library.text_format text (.arg Γ.length last))
    | i, t :: ts =>
      if h : (Γ ++ [(.array .variant : Ty)])[i]? = some t.type then
        (push (i + 1) ts).map (.seq (of2 (Library.array_push · .variant) (.arg Γ.length last) (formatted t (.arg i h))))
      else none
  return { wants := Γ, gives := _, form := .keep (.row (Library.array_new · .variant) .nil) (← push 1 ts) }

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
        form := .keep (of1 (Library.value_encode_array · (.array (.builtin b))) (.arg 1)) (of2 Library.text_format t (of1 Builtin.asArray (.arg 2))) }
  | .array _ => Check.unwritten "calls" at_
  | _ => return format l [r]

/-- The first of `es` that holds. -/
def any {Γ : List Ty} : List (Form Γ bool) → Form Γ bool
  | [] => .bool false
  | [e] => e
  | e :: es => .if_ e (.bool true) ((List.append_nil Γ).symm ▸ any es)

/-- `x == e` for the items `ts` of an array, where `x` is the first operand. An item `None` has the
type of `x`, and is no question of its value. -/
def among (l : Ty) (ts : List (Ty × Bool)) (nodes : List UInt32) : Judge St (Option Candidate) := do
  let Γ := l :: ts.map (·.1)
  let rec go : Nat → List (Ty × Bool) → Judge St (List (Form Γ bool))
    | _, [] => pure []
    | i, (t, none_) :: ts => do
      let f : Option (Form Γ bool) ← if none_ then pure ((isNone l).bind fun f => if h : Γ[0]? = some l then some (.on (.cons (.arg 0 h) .nil) f) else none)
        else do
          let some k ← equal c at_ l t | pure none
          pure <| (onTypes k.wants k bool).bind fun f =>
            if h : k.wants = [l, t] then if a : Γ[0]? = some l then if b : Γ[i]? = some t then
              some (.on (.cons (.arg 0 a) (.cons (.arg i b) .nil)) (h ▸ f)) else none else none else none
      match f with
      | some f => return f :: (← go (i + 1) ts)
      | none => .refuse (.noOperator .equal l (if none_ then .option .void else t)) (((nodes[i - 1]?).map c.at_).getD at_)
  let es ← go 1 ts
  return some { wants := Γ, gives := _, form := any es }

/-! ## The types of the operands -/

/-- A literal that is built for the type on the other side. -/
def isLiteral : Shape → Bool
  | .array .. | .dict .. => true
  | _ => false

def isComparison (op : BinaryOp) : Bool :=
  op matches .equal | .notEqual | .less | .lessEqual | .greater | .greaterEqual

/-- What the literal `s` is for, with a `t` on the other side. -/
def targetOf (op : BinaryOp) (s : Shape) (t : Ty) : Option Ty :=
  if !isLiteral s then none
  else if isComparison op then some t
  else if op matches .add then match t with
    | .array _ | .builtin .bareArray => some t
    | .builtin b => if b.elem?.isSome then some t else none
    | _ => none
  else none

/-- The types of both operands. A literal gets that of the other one, or its own. -/
def types (op : BinaryOp) (l r : Shape) : Judge St (Ty × Ty) := do
  match l, r with
  | .val _ t _, .val _ u _ => return (t.ty, u.ty)
  | .val _ t _, s => return (t.ty, ← other s t.ty)
  | s, .val _ t _ => return (← other s t.ty, t.ty)
  | l, r => .both (own l) (own r)
where
  own (s : Shape) : Judge St Ty := together c.where_ s.at_ [s]
  other (s : Shape) (t : Ty) : Judge St Ty :=
    match targetOf op s t with
    | some t => pure t
    | none => own s

end

/-! ## The steps -/

/-- What an operation becomes on operands of these shapes. -/
structure Ready (ss : List Shape) (t : View) where
  op    : Candidate
  how   : Builds ss op.wants
  gives : op.gives = t.ty

def Ready.run {ss : List Shape} {t : View} (c : Cx) (n : UInt32) (r : Ready ss t) (ps : PartsAll ss) : W (Val t.ty) := do
  return r.gives ▸ (← r.op.form.run c.N (c.loc n) (← r.how.run c.N c.loc ps))

/-- `k` with the operands that it wants. The type it gives has no names of signals. -/
def ready (c : Cx) (n : UInt32) (ss : List Shape) (k : Candidate) (view : Option View := none) : Judge St ((t : View) × Ready ss t) := do
  let some how ← Choice.buildAll c.where_ ss k.wants | .stop (.syntax n)
  let t := view.getD k.gives.unnamed
  if h : k.gives = t.ty then return ⟨t, k, how, h⟩ else .stop (.syntax n)

/-- An operation on the operands as they are, or on the first one and the items of the second. -/
inductive Use : List Shape → View → Type where
  | whole {ss : List Shape} {t : View} (r : Ready ss t) : Use ss t
  | items {x : Shape} {m : UInt32} {es : List Shape} {t : View} (r : Ready (x :: es) t) : Use [x, .array m es] t

def Use.run (c : Cx) (n : UInt32) : {ss : List Shape} → {t : View} → Use ss t → PartsAll ss → W (Val t.ty)
  | _, _, .whole r, ps => r.run c n ps
  | _, _, .items r, .cons p (.cons (.array ps) .nil) => r.run c n (.cons p ps)

/-- The types of the items `es`, each worked out by itself, and which of them are `None`. A
literal among them is for a `t`, if there is one. -/
def itemTypes (c : Cx) (t : Option Ty) (noneToo : Bool) : List Shape → Judge St (List (Ty × Bool))
  | [] => pure []
  | s :: ss => do
    let one : Judge St (Ty × Bool) := do
      match s, t with
      | .val m u _, _ => if u.ty = .void then .refuse .noValue (c.at_ m) else return (u.ty, false)
      | .none _, some t => if noneToo then return (t, true) else (·, false) <$> together c.where_ s.at_ [s]
      | s, some t => if isLiteral s then return (t, false) else (·, false) <$> together c.where_ s.at_ [s]
      | s, none => (·, false) <$> together c.where_ s.at_ [s]
    let (x, xs) ← .both one (itemTypes c t noneToo ss)
    return x :: xs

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
  fun
      | [x, .array m es] => do
        let refuse {α : Type} (a b : Ty) : Judge St α := .refuse (.noOperator op a b) at_
        let own : Judge St Ty := match x with
          | .val _ t _ => if t.ty = .void then .refuse .noValue (c.at_ l) else pure t.ty
          | x => together c.where_ x.at_ [x]
        match op with
        | .in_ | .notIn => do
          let t ← own
          let some k ← among c at_ t (← itemTypes c (some t) true es) (es.map (·.at_)) | refuse t (.array .void)
          let some k := if op matches .in_ then some k else opposite k | refuse t (.array .void)
          let ⟨t, r⟩ ← ready c n (x :: es) k
          return ⟨t, .items r⟩
        | .modulo => do
          let t ← own
          let .builtin b := t | refuse t (.array .void)
          let ts ← itemTypes c none false es
          let sides ← ts.mapM fun (t, _) => side c.Δ t
          let some k := format b sides | refuse t (.array .void)
          let ⟨t, r⟩ ← ready c n (x :: es) k
          return ⟨t, .items r⟩
        | _ => two at_ [x, .array m es] x (.array m es)
      | [x, y] => two at_ [x, y] x y
      | _ => .stop (.syntax n)
where
  two (at_ : Place) (ss : List Shape) (x y : Shape) : Judge St ((t : View) × Use ss t) := do
    if x matches .none _ then Check.unwritten "tests" (c.at_ n)
    if y matches .none _ then Check.unwritten "tests" (c.at_ n)
    let (a, b) ← types c op x y
    if a = .void || b = .void then .refuse .noValue (c.at_ (if a = .void then l else r))
    if isHidden x a b || isHidden y b a then .refuse (.noOperator op a b) at_
    let found ← match op, a with
      | .modulo, .builtin .string => do formatOne at_ .string (← side c.Δ b)
      | .modulo, .builtin .stringName => do formatOne at_ .stringName (← side c.Δ b)
      | _, _ => find c at_ op a b
    match found with
    | some k =>
      let ⟨t, r⟩ ← ready c n ss k
      return ⟨t, .whole r⟩
    | none => .refuse (.noOperator op a b) at_

/-- The `i`-th operator of the node `n`, on the values of `l` and `r`. Its result is that of `n`
so far. -/
def binary (c : Cx) (n l r : UInt32) (op : BinaryOp) (i : Nat) : Step :=
  Step.parts n [l, r] (α := Use) (binaryOf c n l r op i) fun _ _ a ps => a.run c n ps

/-- What `op` is on an operand of this shape, which is that of `e`. -/
def unaryOf (c : Cx) (n e : UInt32) (op : UnaryOp) (ss : List Shape) : Judge St ((t : View) × Ready ss t) := do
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
      | some k => ready c n ss k
      | none => .refuse (.noUnary op t) (c.at_ n)

/-- `op e`. -/
def unary (c : Cx) (n e : UInt32) (op : UnaryOp) : Step :=
  Step.parts n [e] (α := Ready) (unaryOf c n e op) fun _ _ a ps => a.run c n ps

/-- What `base[index]` reads. -/
def subscriptOf (c : Cx) (n base : UInt32) (ss : List Shape) : Judge St ((t : View) × Ready ss t) := do
      let [x, _] := ss | .stop (.syntax n)
      let .val _ t _ := x | .stop (.syntax n)
      let (k, view) : Option Candidate × Option View ← match Builtin.index t.ty with
        | some i => pure (some { wants := _, gives := _, form := i.read }, match t with | .array v | .dict _ v => some v | _ => none)
        | none => match t with
          | .builtin b => do
            let some r := (← .fact (.builtin b)).index | pure (none, none)
            pure ((Builtin.Host.item b r.ty).map fun (f, _) => { wants := _, gives := _, form := f }, none)
          | _ => pure (none, none)
      match k with
      | some k => ready c n ss k view
      | none => .refuse (.notIterable t.ty .subscript) (c.at_ base)

/-- `base[index]`, read. -/
def subscript (c : Cx) (n base index : UInt32) : Step :=
  Step.parts n [base, index] (α := Ready) (subscriptOf c n base) fun _ _ a ps => a.run c n ps

end Check.Operator
