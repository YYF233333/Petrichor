module

public import Front.Check.Program.Contract
public import Front.Check.Common
public import Front.Check.Goal

public section

/-
From what the checker has chosen for the parts of an expression to its code.

An expression can wait for its type (`Check.Shape`): `None`, `Some(1)`, `1 if c else 2.0`. `Parts` has the
code of those parts that have a type already. `built` puts it together, as `Check.Build` says how the whole
becomes a value of the type that its place wants.
-/

namespace Front.Check.Program.Selected
open Types Out _root_.Check

mutual

/-- The code of the parts of an expression of this shape. -/
inductive Parts : Check.Shape → Type where
  | val {n : UInt32} {t : View} {o : Types.Origin} (e : Exp) : Parts (.val n t o)
  | none {n : UInt32} : Parts (.none n)
  | some {n : UInt32} {s : Check.Shape} (p : Parts s) : Parts (.some n s)
  | ok {n : UInt32} {s : Check.Shape} (p : Parts s) : Parts (.ok n s)
  | err {n : UInt32} {s : Check.Shape} (p : Parts s) : Parts (.err n s)
  | array {n : UInt32} {es : List Check.Shape} (ps : PartsAll es) : Parts (.array n es)
  | dict {n : UInt32} {ks vs : List Check.Shape} (ps : PartsAll ks) (qs : PartsAll vs) : Parts (.dict n ks vs)
  /-- `known`: as in `Stm.if_`. -/
  | cond {n : UInt32} {x y : Check.Shape} (c : Exp) (known : Option Bool) (a : Parts x) (b : Parts y) : Parts (.cond n x y)

inductive PartsAll : List Check.Shape → Type where
  | nil : PartsAll []
  | cons {s : Check.Shape} {ss : List Check.Shape} (p : Parts s) (ps : PartsAll ss) : PartsAll (s :: ss)

end

def PartsAll.append : {ss ts : List Check.Shape} → PartsAll ss → PartsAll ts → PartsAll (ss ++ ts)
  | _, _, .nil, qs => qs
  | _, _, .cons p ps, qs => .cons p (ps.append qs)

/-- An expression before its place takes it. -/
abbrev Worked := (s : Check.Shape) × Parts s

/-- Its code, if it does not wait for a type. -/
def Worked.exp? : Worked → Option Exp
  | ⟨_, .val e⟩ => some e
  | _ => none

/-- Several of them, which are parts of one. -/
def allParts : List Worked → (ss : List Check.Shape) × PartsAll ss
  | [] => ⟨[], .nil⟩
  | ⟨s, p⟩ :: xs =>
    let ⟨ss, ps⟩ := allParts xs
    ⟨s :: ss, .cons p ps⟩

mutual

/-- The same parts for the shape in which the check has seen them. None if it has another form, or a value of another
type. -/
def Parts.on : {s : Check.Shape} → Parts s → (t : Check.Shape) → Option (Parts t)
  | _, .val e, .val _ t _ => if e.type = t.ty then Option.some (.val e) else Option.none
  | _, .none, .none _ => Option.some .none
  | _, .some p, .some _ t => return .some (← p.on t)
  | _, .ok p, .ok _ t => return .ok (← p.on t)
  | _, .err p, .err _ t => return .err (← p.on t)
  | _, .array ps, .array _ ts => return .array (← ps.on ts)
  | _, .dict ps qs, .dict _ ks vs => return .dict (← ps.on ks) (← qs.on vs)
  | _, .cond c known a b, .cond _ x y => return .cond c known (← a.on x) (← b.on y)
  | _, _, _ => Option.none

def PartsAll.on : {ss : List Check.Shape} → PartsAll ss → (ts : List Check.Shape) → Option (PartsAll ts)
  | _, .nil, [] => some .nil
  | _, .cons p ps, t :: ts => return .cons (← p.on t) (← ps.on ts)
  | _, _, _ => none

end

def allOn (xs : List Worked) (ss : List Check.Shape) : Option (PartsAll ss) := (allParts xs).2.on ss

/-- `e` behind the value `a`, which is evaluated though nobody wants it (§4.1.1 point 1). -/
def behind (a : Option Exp) (e : Exp) : Exp :=
  match a with
  | none | some (.const ..) | some (.var ..) | some (.self ..) => e
  | some a => .after a e

/-- `yes if c else no`, of which only what can be reached has code: the other one loads nothing (§6.6.3 point 2). -/
def picked (c : Exp) (known : Option Bool) (yes no : Exp) (t : Ty) : Exp :=
  match known with
  | none => .pick c yes no t
  | some true => behind (some c) yes
  | some false => behind (some c) no

/-- The code of a condition, which gives a `bool` in each of its arms. -/
def Parts.condition : {s : Check.Shape} → Parts s → Option Exp
  | _, .val e => if e.type = .builtin .bool then Option.some e else Option.none
  | _, .cond c known a b => return picked c known (← a.condition) (← b.condition) (.builtin .bool)
  | _, _ => Option.none

/-! ## A container that is written out

All its parts are evaluated in the order of the source, and then the container is made and takes them over (§4.1.1 point 1,
§4.3.1 point 1). -/

/-- An array of `n` items. -/
def arrayForm (n : Nat) : {t e : Ty} → ArrayFor t e → Form (List.replicate n e) t
  | _, e, .array => Builtin.newArray e (items e _)
  | _, _, .packed (b := b) (c := c) _ => Builtin.newPacked b c (items _ _)
  | _, _, .bare => Builtin.newBareArray (items _ _)
where
  items (e box : Ty) : List (Form (List.replicate n e ++ [box]) e) :=
    let Γ := List.replicate n e ++ [box]
    (List.finRange n).map fun i => Form.arg (Γ := Γ) i.val (Builtin.still (by rw [List.getElem?_replicate, ite_eq_left i.isLt]))

/-- The types of `n` keys, each with its value behind it. -/
def entryTypes (k v : Ty) : Nat → List Ty
  | 0 => []
  | n + 1 => k :: v :: entryTypes k v n

theorem entryTypes_at (k v : Ty) : (n i : Nat) → i < n →
    (entryTypes k v n)[2 * i]? = some k ∧ (entryTypes k v n)[2 * i + 1]? = some v
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _ => ⟨rfl, rfl⟩
  | n + 1, i + 1, h => by simpa [entryTypes, Nat.mul_add_one] using entryTypes_at k v n i (Nat.lt_of_succ_lt_succ h)

/-- A dictionary of `n` entries. -/
def dictForm (n : Nat) : {t k v : Ty} → DictFor t k v → Form (entryTypes k v n) t
  | _, k, v, .dict => Builtin.newDict k v (entries k v _)
  | _, _, _, .bare => Builtin.newBareDict (entries _ _ _)
where
  entries (k v box : Ty) : List (Form (entryTypes k v n ++ [box]) k × Form (entryTypes k v n ++ [box]) v) :=
    let Γ := entryTypes k v n ++ [box]
    (List.finRange n).map fun i =>
      let there := entryTypes_at k v n i.val i.isLt
      (Form.arg (Γ := Γ) (2 * i.val) (Builtin.still there.1), Form.arg (Γ := Γ) (2 * i.val + 1) (Builtin.still there.2))

section
variable (at_ : UInt32 → Out.Place)

/-- An operation on one value, for the node `n`. -/
def on1 (n : UInt32) {s t : Ty} (f : Form [s] t) (e : Exp) : Exp := .op (at_ n) { form := f } [e]

def converted (n : UInt32) {s t : Ty} : How s t → Exp → Exp
  | .same, e => e
  -- Every conversion consumes its single input once. In particular,
  -- boxing for an untyped array hands the item over to the Variant.
  | h, e => .op (at_ n) { form := h.unary, handsOver := true } [e]

mutual

def built : {s : Check.Shape} → {t : Ty} → Check.Build s t → Parts s → Exp
  | .val n .., _, .val h, .val e => converted at_ n h e
  | .none n, .option t, .none, _ => .op (at_ n) { form := (.row makeNone .nil : Form [] (.option t)) } []
  | .none n, .variant, .nil, _ => .op (at_ n) { form := (Builtin.null : Form [] .variant) } []
  | .some n _, .option t, .some b, .some p => on1 at_ n (.row (makeSome (t := t)) (.cons (.arg 0) .nil)) (built b p)
  | .ok n _, .result a e, .ok b, .ok p => on1 at_ n (.row (makeOk (a := a) (e := e)) (.cons (.arg 0) .nil)) (built b p)
  | .err n _, .result a e, .err b, .err p => on1 at_ n (.row (makeErr (a := a) (e := e)) (.cons (.arg 0) .nil)) (built b p)
  | .array n _, _, .array f bs, .array ps =>
    let es := builtAll bs ps
    .op (at_ n) { form := arrayForm es.length f, handsOver := true } es
  | .dict n _ _, _, .dict f bs cs, .dict ps qs =>
    let entries := (builtAll bs ps).zip (builtAll cs qs)
    .op (at_ n) { form := dictForm entries.length f, handsOver := true } (entries.flatMap fun (k, v) => [k, v])
  | _, _, .lifted b, .some p => built b p
  | s, .option t, .wrap b, p => on1 at_ s.at_ (.row (makeSome (t := t)) (.cons (.arg 0) .nil)) (built b p)
  | s, _, .then_ b h, p => converted at_ s.at_ h (built b p)
  | _, t, .cond a b, .cond c known x y => picked c known (built a x) (built b y) t

def builtAll : {ss : List Check.Shape} → {t : Ty} → Check.BuildAll ss t → PartsAll ss → List Exp
  | _, _, .nil, .nil => []
  | _, _, .cons b bs, .cons p ps => built b p :: builtAll bs ps

end

/-- The operands as an operation wants them. -/
def builds : {ss : List Check.Shape} → {ts : List Ty} → Choice.Builds ss ts → PartsAll ss → List Exp
  | _, _, .nil, .nil => []
  | _, _, .cons b bs, .cons p ps => built at_ b p :: builds bs ps

end

private def takes (f : FuncUse) (ts : List Ty) : Bool :=
  f.sig.req.length ≤ ts.length && ts.zipIdx.all fun (t, i) => f.sig.at i == some t

mutual

/-- Each operation gets operands of the types that it takes, each choice two values of its own type, and what is asked of an
object, an object. -/
def Exp.holds : Exp → Bool
  | .const .. | .var .. | .self .. => true
  | .read _ x _ => Cell.holds x
  | .closure _ h xs => xs.map Exp.type == h.captures.map (·.type) && holdsAll xs
  | .function _ none .. => true
  | .function _ (some on) .. | .signal _ on .. => Recv.holds on
  | .op _ o es => es.map Exp.type == o.wants && holdsAll es
  | .call _ to es => Target.holds (es.map Exp.type) to && holdsAll es
  | .new _ _ es xs _ => holdsAll es && holdsGiven xs
  | .pick c a b t => c.type == .builtin .bool && a.type == t && b.type == t && Exp.holds c && Exp.holds a && Exp.holds b
  | .shown t e => layers (e.type.peel.1 - t.peel.1) t == e.type && Exp.holds e
  | .after a b => Exp.holds a && Exp.holds b
  | .started _ _ _ e | .shared _ _ e => Exp.holds e

def Recv.holds : Recv → Bool
  | .self => true
  -- A type parameter has members only by a class or an interface that it is below.
  | .on e => (Builtin.Host.isObject e.type || e.type matches .param _) && Exp.holds e

def Target.holds (ts : List Ty) : Target → Bool
  | .dispatch on _ f | .chosen on _ f => takes f ts && Recv.holds on
  | .structMethod f (some (.on e)) => takes f ts && (e.type matches .struct_ ..) && Exp.holds e
  | .super _ f | .static _ f | .structMethod f _ => takes f ts

def Cell.holds : Cell → Bool
  | .of on _ => Recv.holds on
  | .static .. | .autoload _ | .singleton _ => true

def Given.holds : Given → Bool
  | .mk _ _ e => Exp.holds e

def holdsAll : List Exp → Bool
  | [] => true
  | e :: es => Exp.holds e && holdsAll es

def holdsGiven : List Given → Bool
  | [] => true
  | x :: xs => Given.holds x && holdsGiven xs

end

end Front.Check.Program.Selected
